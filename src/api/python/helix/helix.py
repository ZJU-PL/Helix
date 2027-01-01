"""High-level Z3-compatible Python API for the Helix SMT solver."""

from collections.abc import Iterator
import copy
import ctypes
from fractions import Fraction
import io
import math
import threading
import weakref

from . import helixcore
from .helixconsts import *
from .helixcore import *
from .helixprinter import *
from .helixtypes import *

HELIX_DEBUG = __debug__


def helix_debug():
    """Return True if runtime API debug assertions are enabled."""
    return HELIX_DEBUG


def _is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def _hx_assert(cond, msg):
    if not cond:
        raise HelixException(msg)


def _check_cint_overflow(n, name):
    _hx_assert(ctypes.c_int(n).value == n, f"{name} is too large")


def enable_trace(tag):
    """Enable a diagnostic trace tag (no-op compatibility shim)."""
    Helix_enable_trace(tag)


def disable_trace(tag):
    """Disable a diagnostic trace tag (no-op compatibility shim)."""
    Helix_disable_trace(tag)


def get_version_string():
    """Return Helix version as 'major.minor.build'."""
    major = ctypes.c_uint(0)
    minor = ctypes.c_uint(0)
    build = ctypes.c_uint(0)
    rev = ctypes.c_uint(0)
    Helix_get_version(
        ctypes.byref(major),
        ctypes.byref(minor),
        ctypes.byref(build),
        ctypes.byref(rev),
    )
    return f"{major.value}.{minor.value}.{build.value}"


def get_version():
    """Return Helix version as a 4-tuple (major, minor, build, revision)."""
    major = ctypes.c_uint(0)
    minor = ctypes.c_uint(0)
    build = ctypes.c_uint(0)
    rev = ctypes.c_uint(0)
    Helix_get_version(
        ctypes.byref(major),
        ctypes.byref(minor),
        ctypes.byref(build),
        ctypes.byref(rev),
    )
    return (major.value, minor.value, build.value, rev.value)


def get_full_version():
    """Return the full Helix version string."""
    return Helix_get_full_version()


def to_symbol(s, ctx=None):
    """Convert a Python int or str into a Helix symbol."""
    c = _get_ctx(ctx)
    if _is_int(s):
        return Helix_mk_int_symbol(c.ref(), s)
    return Helix_mk_string_symbol(c.ref(), str(s))


def _symbol2py(ctx, s):
    if Helix_get_symbol_kind(ctx.ref(), s) == HELIX_INT_SYMBOL:
        return f"k!{Helix_get_symbol_int(ctx.ref(), s)}"
    return Helix_get_symbol_string(ctx.ref(), s)


def _get_args(args):
    try:
        if len(args) == 1 and isinstance(args[0], (tuple, list)):
            return args[0]
        if len(args) == 1 and isinstance(args[0], (set, AstVector)):
            return [a for a in args[0]]
        if len(args) == 1 and isinstance(args[0], Iterator):
            return list(args[0])
        return args
    except TypeError:
        return args


def _get_args_ast_list(args):
    if isinstance(args, (set, AstVector, tuple)):
        return [a for a in args]
    if isinstance(args, Iterator):
        return list(args)
    return args


def _to_param_value(val):
    if isinstance(val, bool):
        return "true" if val else "false"
    return str(val)


def helix_error_handler(c, e):
    """No-op C error handler; helixcore checks error codes and raises HelixException."""
    return


# =========================================================================
# Context & Global Parameters
# =========================================================================


class Context:
    """Manages Helix ASTs, sorts, declarations, solvers, and configuration.

    Thread-safety contract (context-confined, matching Z3):
      - Use one dedicated `Context` per thread; independent contexts and their
        derived objects (`Solver`, `ExprRef`, `ModelRef`, etc.) are thread-safe
        to run concurrently.
      - Do NOT share a single `Context` across threads—in particular, do NOT use
        the implicit global default `main_ctx()` (omitting `ctx=`) from multiple
        threads concurrently; create an explicit `c = Context()` per thread.
      - Move objects across contexts/threads explicitly via `.translate(dst)`
        while neither context is being mutated concurrently.
      - `ctx.interrupt()` / `solver.interrupt()` are thread-safe, and GC
        finalizers (`__del__`) are protected via `Helix_enable_concurrent_dec_ref`.
    """

    def __init__(self, *args, **kws):
        _hx_assert(len(args) % 2 == 0, "Argument list must have an even number of elements.")
        conf = Helix_mk_config()
        try:
            for key, value in kws.items():
                Helix_set_param_value(conf, str(key), _to_param_value(value))
            for i in range(0, len(args), 2):
                Helix_set_param_value(conf, str(args[i]), _to_param_value(args[i + 1]))
            self.ctx = Helix_mk_context_rc(conf)
        finally:
            Helix_del_config(conf)
        self.owner = True
        Helix_enable_concurrent_dec_ref(self.ctx)
        self._eh = Helix_set_error_handler(self.ctx, helix_error_handler)
        Helix_set_ast_print_mode(self.ctx, HELIX_PRINT_SMTLIB2_COMPLIANT)

    def __del__(self):
        if Helix_del_context is not None and getattr(self, "owner", False) and self.ctx is not None:
            Helix_del_context(self.ctx)
        self.ctx = None
        self._eh = None

    def ref(self):
        """Return the underlying C Helix_context handle."""
        return self.ctx

    def interrupt(self):
        """Interrupt any solver running in this context (thread-safe)."""
        if self.ctx is not None:
            Helix_interrupt(self.ctx)

    def param_descrs(self):
        """Return the global parameter descriptor set."""
        return ParamDescrsRef(Helix_get_global_param_descrs(self.ref()), self)

    def set_ast_print_mode(self, mode):
        """Set AST print mode (HELIX_PRINT_SMTLIB2_COMPLIANT or HELIX_PRINT_SMTLIB2_CSE)."""
        Helix_set_ast_print_mode(self.ref(), mode)

    def get_ast_print_mode(self):
        """Return the current AST print mode."""
        return Helix_get_ast_print_mode(self.ref())

    def update_param_value(self, param_id, param_value):
        """Update a configuration parameter on this context."""
        Helix_update_param_value(self.ref(), str(param_id), _to_param_value(param_value))


_main_ctx = None


def main_ctx() -> Context:
    """Return the default global Helix Context."""
    global _main_ctx
    if _main_ctx is None:
        _main_ctx = Context()
    return _main_ctx


def _get_ctx(ctx) -> Context:
    return main_ctx() if ctx is None else ctx


def get_ctx(ctx=None) -> Context:
    """Return `ctx` if not None, otherwise `main_ctx()`."""
    return _get_ctx(ctx)


def set_param(*args, **kws):
    """Set global Helix or pretty-printer parameters."""
    _hx_assert(len(args) % 2 == 0, "Argument list must have an even number of elements.")
    for k, v in kws.items():
        if not set_pp_option(k, v):
            Helix_global_param_set(str(k), _to_param_value(v))
    for i in range(0, len(args), 2):
        k, v = str(args[i]), args[i + 1]
        if not set_pp_option(k, v):
            Helix_global_param_set(k, _to_param_value(v))


def reset_params() -> None:
    """Reset all global Helix parameters."""
    Helix_global_param_reset_all()


def set_option(*args, **kws):
    """Alias for `set_param`."""
    return set_param(*args, **kws)


def get_param(name):
    """Return the value of global parameter `name`."""
    ptr = (ctypes.c_char_p * 1)()
    if Helix_global_param_get(str(name), ptr):
        return helixcore._to_pystr(ptr[0])
    raise HelixException(f"failed to retrieve value for '{name}'")


# =========================================================================
# AST Base Classes
# =========================================================================


class HelixPPObject:
    """Base class for objects supporting Helix pretty printing and HTML repr."""

    def use_pp(self):
        return True

    def _repr_html_(self):
        prev = in_html_mode()
        set_html_mode(True)
        try:
            return repr(self)
        finally:
            set_html_mode(prev)


class AstRef(HelixPPObject):
    """Reference-counted Helix AST node (sorts, declarations, expressions)."""

    def __init__(self, ast, ctx=None):
        self.ast = ast
        self.ctx = _get_ctx(ctx)
        self._ast_handle = self._compute_ast_handle()
        Helix_inc_ref(self.ctx.ref(), self._ast_handle)

    def _compute_ast_handle(self):
        return self.ast

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and getattr(self, "_ast_handle", None) is not None
            and Helix_dec_ref is not None
        ):
            Helix_dec_ref(self.ctx.ref(), self._ast_handle)
            self._ast_handle = None
            self.ast = None

    def __deepcopy__(self, memo=None):
        return _to_ast_ref(self.as_ast(), self.ctx)

    def __copy__(self):
        return _to_ast_ref(self.as_ast(), self.ctx)

    def __str__(self):
        return obj_to_string(self)

    def __repr__(self):
        return obj_to_string(self)

    def __eq__(self, other):
        return self.eq(other)

    def __hash__(self):
        return self.hash()

    def __bool__(self):
        if is_true(self):
            return True
        if is_false(self):
            return False
        if is_eq(self) and self.num_args() == 2:
            return self.arg(0).eq(self.arg(1))
        raise HelixException("Symbolic expressions cannot be cast to concrete Boolean values.")

    def sexpr(self):
        """Return the SMT-LIB2 s-expression string for this AST."""
        return Helix_ast_to_string(self.ctx_ref(), self.as_ast())

    def as_ast(self):
        """Return the underlying C Helix_ast pointer."""
        return self._ast_handle

    def get_id(self):
        """Return the unique integer identifier of this AST node."""
        return int(Helix_get_ast_id(self.ctx_ref(), self.as_ast()))

    def ctx_ref(self):
        """Return the underlying C Helix_context handle."""
        return self.ctx.ref()

    def eq(self, other):
        """Return True iff `self` and `other` are structurally identical ASTs."""
        if not is_ast(other):
            return False
        if self.ctx != other.ctx:
            return False
        return bool(Helix_is_eq_ast(self.ctx_ref(), self.as_ast(), other.as_ast()))

    def translate(self, target):
        """Translate this AST node into `target` Context."""
        _hx_assert(isinstance(target, Context), "argument must be a Helix Context")
        return _to_ast_ref(Helix_translate(self.ctx_ref(), self.as_ast(), target.ref()), target)

    def hash(self):
        """Return the hash code of this AST node."""
        return int(Helix_get_ast_hash(self.ctx_ref(), self.as_ast()))

    def py_value(self):
        """Return a native Python value for concrete literals (subclasses override)."""
        raise HelixException(f"Cannot convert symbolic AST '{self}' to a Python value")


def is_ast(a) -> bool:
    """Return True if `a` is a Helix AST reference."""
    return isinstance(a, AstRef)


def eq(a, b) -> bool:
    """Return True if `a` and `b` are structurally identical Helix ASTs."""
    _hx_assert(is_ast(a) and is_ast(b), "Helix ASTs expected")
    return a.eq(b)


def _ast_kind(ctx, a):
    return Helix_get_ast_kind(ctx.ref(), a.as_ast())


def _to_ast_ref(a, ctx):
    k = Helix_get_ast_kind(ctx.ref(), a)
    if k == HELIX_SORT_AST:
        return _to_sort_ref(Helix_to_sort(ctx.ref(), a), ctx)
    if k == HELIX_FUNC_DECL_AST:
        return FuncDeclRef(Helix_to_func_decl(ctx.ref(), a), ctx)
    return _to_expr_ref(a, ctx)


def _to_ast_array(args):
    sz = len(args)
    arr = (Ast * sz)()
    for i in range(sz):
        arr[i] = args[i].as_ast()
    return arr, sz


def _ctx_from_ast_arg_list(args, ctx=None):
    if ctx is not None:
        return ctx
    for a in args:
        if is_ast(a):
            return a.ctx
    return None


def _py2expr(a, ctx=None):
    if isinstance(a, ExprRef):
        return a
    if isinstance(a, bool):
        return BoolVal(a, ctx)
    if _is_int(a):
        return IntVal(a, ctx)
    if isinstance(a, (float, Fraction)):
        return RealVal(a, ctx)
    raise HelixException(f"Cannot convert Python value of type {type(a).__name__} to Helix expression")


# =========================================================================
# Sorts
# =========================================================================


class SortRef(AstRef):
    """Represents a Helix sort (type)."""

    def _compute_ast_handle(self):
        return Helix_sort_to_ast(self.ctx.ref(), self.ast)

    def get_id(self):
        return int(Helix_get_sort_id(self.ctx_ref(), self.ast))

    def kind(self):
        """Return the Helix_sort_kind of this sort."""
        return Helix_get_sort_kind(self.ctx_ref(), self.ast)

    def subsort(self, other):
        """Return True if `self` is a subsort of `other`."""
        return False

    def cast(self, val):
        """Cast `val` to this sort if possible."""
        _hx_assert(is_expr(val), "Helix expression expected")
        _hx_assert(self.ctx == val.ctx, "Context mismatch")
        _hx_assert(self.eq(val.sort()), f"Sort mismatch: expected {self}, got {val.sort()}")
        return val

    def name(self):
        """Return the name of this sort."""
        return _symbol2py(self.ctx, Helix_get_sort_name(self.ctx_ref(), self.ast))

    def sexpr(self):
        return Helix_sort_to_string(self.ctx_ref(), self.ast)

    def __eq__(self, other):
        if not isinstance(other, SortRef):
            return False
        if self.ctx != other.ctx:
            return False
        return bool(Helix_is_eq_sort(self.ctx_ref(), self.ast, other.ast))

    def __ne__(self, other):
        return not self.__eq__(other)

    def __gt__(self, other):
        if isinstance(other, SortRef):
            return other.subsort(self)
        return False

    def __hash__(self):
        return AstRef.__hash__(self)


def is_sort(s) -> bool:
    """Return True if `s` is a Helix sort."""
    return isinstance(s, SortRef)


def _to_sort_ref(s, ctx):
    ctx_ref = ctx.ref()
    ast_h = Helix_sort_to_ast(ctx_ref, s)
    Helix_inc_ref(ctx_ref, ast_h)
    try:
        k = Helix_get_sort_kind(ctx_ref, s)
        if k == HELIX_BOOL_SORT:
            return BoolSortRef(s, ctx)
        if k in (HELIX_INT_SORT, HELIX_REAL_SORT):
            return ArithSortRef(s, ctx)
        if k == HELIX_BV_SORT:
            return BitVecSortRef(s, ctx)
        if k == HELIX_FINITE_FIELD_SORT:
            return FiniteFieldSortRef(s, ctx)
        if k == HELIX_FLOATING_POINT_SORT:
            return FPSortRef(s, ctx)
        if k == HELIX_ROUNDING_MODE_SORT:
            return FPRMSortRef(s, ctx)
        if k == HELIX_ARRAY_SORT:
            return ArraySortRef(s, ctx)
        if k == HELIX_DATATYPE_SORT:
            return DatatypeSortRef(s, ctx)
        if k == HELIX_TYPE_VAR:
            return TypeVarRef(s, ctx)
        return SortRef(s, ctx)
    finally:
        Helix_dec_ref(ctx_ref, ast_h)


def _sort(ctx, a):
    return _to_sort_ref(Helix_get_sort(ctx.ref(), a), ctx)


def DeclareSort(name, ctx=None):
    """Declare a new uninterpreted sort named `name`."""
    ctx = _get_ctx(ctx)
    return SortRef(Helix_mk_uninterpreted_sort(ctx.ref(), to_symbol(name, ctx)), ctx)


class TypeVarRef(SortRef):
    """Type variable sort for parametric declarations."""

    def subsort(self, other):
        return False

    def cast(self, val):
        _hx_assert(is_expr(val), "Helix expression expected")
        return val


def DeclareTypeVar(name, pos=0, ctx=None):
    """Declare a sort/type variable named `name` at parameter index `pos`."""
    ctx = _get_ctx(ctx)
    return TypeVarRef(Helix_mk_sort_var(ctx.ref(), to_symbol(name, ctx), pos), ctx)


# =========================================================================
# Function Declarations
# =========================================================================


class FuncDeclRef(AstRef):
    """Function declaration (including constants, operators, constructors)."""

    def _compute_ast_handle(self):
        return Helix_func_decl_to_ast(self.ctx.ref(), self.ast)

    def as_func_decl(self):
        """Return the underlying C Helix_func_decl pointer."""
        return self.ast

    def name(self):
        """Return the name of this function declaration."""
        return _symbol2py(self.ctx, Helix_get_decl_name(self.ctx_ref(), self.ast))

    def arity(self):
        """Return the number of arguments of this function declaration."""
        return int(Helix_get_arity(self.ctx_ref(), self.ast))

    def domain(self, i):
        """Return the sort of argument `i`."""
        _hx_assert(0 <= i < self.arity(), "Domain index out of bounds")
        return _to_sort_ref(Helix_get_domain(self.ctx_ref(), self.ast, i), self.ctx)

    def range(self):
        """Return the range (result) sort of this function declaration."""
        return _to_sort_ref(Helix_get_range(self.ctx_ref(), self.ast), self.ctx)

    def kind(self):
        """Return the Helix_decl_kind of this declaration."""
        return Helix_get_decl_kind(self.ctx_ref(), self.ast)

    def params(self):
        """Return the indexed declaration parameters as a Python list."""
        n = int(Helix_get_decl_num_parameters(self.ctx_ref(), self.ast))
        res = []
        for i in range(n):
            pk = Helix_get_decl_parameter_kind(self.ctx_ref(), self.ast, i)
            if pk == HELIX_PARAMETER_INT:
                res.append(int(Helix_get_decl_int_parameter(self.ctx_ref(), self.ast, i)))
            elif pk == HELIX_PARAMETER_DOUBLE:
                res.append(float(Helix_get_decl_double_parameter(self.ctx_ref(), self.ast, i)))
            elif pk == HELIX_PARAMETER_RATIONAL:
                res.append(Helix_get_decl_rational_parameter(self.ctx_ref(), self.ast, i))
            elif pk == HELIX_PARAMETER_SYMBOL:
                res.append(_symbol2py(self.ctx, Helix_get_decl_symbol_parameter(self.ctx_ref(), self.ast, i)))
            elif pk == HELIX_PARAMETER_SORT:
                res.append(_to_sort_ref(Helix_get_decl_sort_parameter(self.ctx_ref(), self.ast, i), self.ctx))
            elif pk == HELIX_PARAMETER_AST:
                res.append(_to_ast_ref(Helix_get_decl_ast_parameter(self.ctx_ref(), self.ast, i), self.ctx))
            elif pk == HELIX_PARAMETER_FUNC_DECL:
                res.append(FuncDeclRef(Helix_get_decl_func_decl_parameter(self.ctx_ref(), self.ast, i), self.ctx))
        return res

    def sexpr(self):
        return Helix_func_decl_to_string(self.ctx_ref(), self.ast)

    def __eq__(self, other):
        if not isinstance(other, FuncDeclRef):
            return False
        if self.ctx != other.ctx:
            return False
        return bool(Helix_is_eq_func_decl(self.ctx_ref(), self.ast, other.ast))

    def __ne__(self, other):
        return not self.__eq__(other)

    def __hash__(self):
        return AstRef.__hash__(self)

    def __call__(self, *args):
        """Apply this function declaration to `*args` (automatically casting arguments)."""
        args = _get_args(args)
        num = len(args)
        _hx_assert(num == self.arity(), f"Incorrect number of arguments to {self.name()}: expected {self.arity()}, got {num}")
        casted = [self.domain(i).cast(args[i]) for i in range(num)]
        _args = (Ast * num)(*[a.as_ast() for a in casted])
        return _to_expr_ref(Helix_mk_app(self.ctx_ref(), self.ast, num, _args), self.ctx)


def is_func_decl(a) -> bool:
    """Return True if `a` is a Helix function declaration."""
    return isinstance(a, FuncDeclRef)


def Function(name, *sig):
    """Declare a new uninterpreted function `name` with signature `(*domain, range)`."""
    sig = _get_args(sig)
    _hx_assert(len(sig) > 0, "At least one sort (range) expected")
    arity = len(sig) - 1
    rng = sig[arity]
    _hx_assert(is_sort(rng), "Helix sort expected")
    dom = (Sort * arity)()
    for i in range(arity):
        _hx_assert(is_sort(sig[i]), "Helix sort expected")
        _hx_assert(sig[i].ctx == rng.ctx, "Context mismatch")
        dom[i] = sig[i].ast
    ctx = rng.ctx
    return FuncDeclRef(Helix_mk_func_decl(ctx.ref(), to_symbol(name, ctx), arity, dom, rng.ast), ctx)


def FreshFunction(*sig, prefix="f"):
    """Declare a fresh uninterpreted function with signature `(*domain, range)`."""
    sig = _get_args(sig)
    _hx_assert(len(sig) > 0, "At least one sort (range) expected")
    arity = len(sig) - 1
    rng = sig[arity]
    _hx_assert(is_sort(rng), "Helix sort expected")
    dom = (Sort * arity)()
    for i in range(arity):
        _hx_assert(is_sort(sig[i]), "Helix sort expected")
        _hx_assert(sig[i].ctx == rng.ctx, "Context mismatch")
        dom[i] = sig[i].ast
    ctx = rng.ctx
    return FuncDeclRef(Helix_mk_fresh_func_decl(ctx.ref(), prefix, arity, dom, rng.ast), ctx)


def RecFunction(name, *sig):
    """Declare a recursive function `name` with signature `(*domain, range)`."""
    sig = _get_args(sig)
    _hx_assert(len(sig) > 0, "At least one sort (range) expected")
    arity = len(sig) - 1
    rng = sig[arity]
    _hx_assert(is_sort(rng), "Helix sort expected")
    dom = (Sort * arity)()
    for i in range(arity):
        _hx_assert(is_sort(sig[i]), "Helix sort expected")
        _hx_assert(sig[i].ctx == rng.ctx, "Context mismatch")
        dom[i] = sig[i].ast
    ctx = rng.ctx
    return FuncDeclRef(Helix_mk_rec_func_decl(ctx.ref(), to_symbol(name, ctx), arity, dom, rng.ast), ctx)


def RecAddDefinition(f, args, body):
    """Associate a recursive body definition with `RecFunction` `f`."""
    _hx_assert(is_func_decl(f), "Helix function declaration expected")
    if is_app(args):
        args = [args]
    else:
        args = list(_get_args(args))
    ctx = f.ctx
    body = f.range().cast(body)
    n = len(args)
    _args = (Ast * n)()
    for i in range(n):
        _hx_assert(is_expr(args[i]), "Helix expression expected for recursive parameter")
        _args[i] = args[i].as_ast()
    Helix_add_rec_def(ctx.ref(), f.ast, n, _args, body.as_ast())


# =========================================================================
# Expressions & Coercion
# =========================================================================


class ExprRef(AstRef):
    """Base class for Helix terms and formulas."""

    def sort(self):
        """Return the sort of this expression."""
        return _sort(self.ctx, self.as_ast())

    def sort_kind(self):
        """Return `self.sort().kind()`."""
        return self.sort().kind()

    def __eq__(self, other):
        if other is None:
            return False
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_eq(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __hash__(self):
        return AstRef.__hash__(self)

    def __ne__(self, other):
        if other is None:
            return True
        a, b = _coerce_exprs(self, other)
        _args, _ = _to_ast_array((a, b))
        return BoolRef(Helix_mk_distinct(self.ctx_ref(), 2, _args), self.ctx)

    def params(self):
        return self.decl().params()

    def decl(self):
        """Return the function declaration of this application."""
        _hx_assert(is_app(self), "Helix application expected")
        return FuncDeclRef(Helix_get_app_decl(self.ctx_ref(), self.as_ast()), self.ctx)

    def kind(self):
        """Return the Helix_decl_kind of this application."""
        _hx_assert(is_app(self), "Helix application expected")
        return self.decl().kind()

    def num_args(self):
        """Return the number of arguments of this application."""
        _hx_assert(is_app(self), "Helix application expected")
        return int(Helix_get_app_num_args(self.ctx_ref(), self.as_ast()))

    def arg(self, idx):
        """Return argument `idx` of this application."""
        _hx_assert(is_app(self), "Helix application expected")
        _hx_assert(0 <= idx < self.num_args(), "Invalid argument index")
        return _to_expr_ref(Helix_get_app_arg(self.ctx_ref(), self.as_ast(), idx), self.ctx)

    def children(self):
        """Return the list of child expressions of this node."""
        if is_app(self):
            return [self.arg(i) for i in range(self.num_args())]
        return []

    def update(self, *args):
        """Return a copy of this application with updated arguments."""
        args = _get_args(args)
        _hx_assert(is_app(self), "Helix application expected")
        _hx_assert(len(args) == self.num_args(), "Number of arguments does not match")
        _args, num = _to_ast_array(args)
        return _to_expr_ref(Helix_update_term(self.ctx_ref(), self.as_ast(), num, _args), self.ctx)

    def serialize(self):
        """Serialize this expression into an SMT-LIB2 string."""
        s = Solver(ctx=self.ctx)
        f = Function("__helix_ser_F", self.sort(), BoolSort(self.ctx))
        s.add(f(self))
        return s.sexpr()


def deserialize(st, ctx=None):
    """Deserialize an expression produced by `ExprRef.serialize()`."""
    ctx = _get_ctx(ctx)
    s = Solver(ctx=ctx)
    s.from_string(st)
    asserts = s.assertions()
    if len(asserts) != 1:
        raise HelixException("single assertion expected")
    fml = asserts[0]
    if not is_app(fml) or fml.num_args() != 1:
        raise HelixException("serialized wrapper application expected")
    return fml.arg(0)


def _to_expr_ref(a, ctx):
    if isinstance(a, Pattern):
        return PatternRef(a, ctx)
    ctx_ref = ctx.ref()
    Helix_inc_ref(ctx_ref, a)
    try:
        k = Helix_get_ast_kind(ctx_ref, a)
        if k == HELIX_QUANTIFIER_AST:
            return QuantifierRef(a, ctx)
        s_ref = _sort(ctx, a)
        sk = s_ref.kind()
        if sk == HELIX_BOOL_SORT:
            return BoolRef(a, ctx)
        if sk == HELIX_INT_SORT:
            if k == HELIX_NUMERAL_AST:
                return IntNumRef(a, ctx)
            return ArithRef(a, ctx)
        if sk == HELIX_REAL_SORT:
            if k == HELIX_NUMERAL_AST:
                return RatNumRef(a, ctx)
            return ArithRef(a, ctx)
        if sk == HELIX_BV_SORT:
            if k == HELIX_NUMERAL_AST:
                return BitVecNumRef(a, ctx)
            return BitVecRef(a, ctx)
        if sk == HELIX_FINITE_FIELD_SORT:
            if k == HELIX_NUMERAL_AST:
                return FiniteFieldNumRef(a, ctx)
            return FiniteFieldRef(a, ctx)
        if sk == HELIX_FLOATING_POINT_SORT:
            if k == HELIX_NUMERAL_AST:
                return FPNumRef(a, ctx)
            return FPRef(a, ctx)
        if sk == HELIX_ROUNDING_MODE_SORT:
            return FPRMRef(a, ctx)
        if sk == HELIX_ARRAY_SORT:
            return ArrayRef(a, ctx)
        if sk == HELIX_DATATYPE_SORT:
            return DatatypeRef(a, ctx)
        return ExprRef(a, ctx)
    finally:
        Helix_dec_ref(ctx_ref, a)


def _coerce_expr_merge(s, a):
    if is_expr(a):
        s1 = a.sort()
        if s is None:
            return s1
        if s1.eq(s):
            return s
        if s.subsort(s1):
            return s1
        if s1.subsort(s):
            return s
        _hx_assert(s1.ctx == s.ctx, "Context mismatch")
        raise HelixException(f"Sort mismatch: {s} vs {s1}")
    return s


def _check_same_sort(a, b, ctx=None):
    if not isinstance(a, ExprRef) or not isinstance(b, ExprRef):
        return False
    if a.ctx != b.ctx:
        raise HelixException("Context mismatch")
    return a.sort().eq(b.sort())


def _coerce_exprs(a, b, ctx=None):
    if not is_expr(a) and not is_expr(b):
        a = _py2expr(a, ctx)
        b = _py2expr(b, ctx)
    if isinstance(a, (float, Fraction)) and isinstance(b, ArithRef):
        a = RealVal(a, b.ctx)
    if isinstance(b, (float, Fraction)) and isinstance(a, ArithRef):
        b = RealVal(b, a.ctx)
    if _check_same_sort(a, b, ctx):
        return (a, b)
    _hx_assert(is_expr(a) or is_expr(b), "At least one argument must be a Helix expression")
    if not is_expr(b):
        return (a, a.sort().cast(b))
    if not is_expr(a):
        return (b.sort().cast(a), b)
    s = _coerce_expr_merge(_coerce_expr_merge(None, a), b)
    return (s.cast(a), s.cast(b))


def _coerce_expr_list(alist, ctx=None):
    has_expr = any(is_expr(a) for a in alist)
    if not has_expr:
        alist = [_py2expr(a, ctx) for a in alist]
    else:
        c = _ctx_from_ast_arg_list(alist, ctx)
        has_arith = any(isinstance(a, ArithRef) for a in alist)
        if has_arith:
            alist = [RealVal(a, c) if isinstance(a, (float, Fraction)) else a for a in alist]
    s = None
    for a in alist:
        s = _coerce_expr_merge(s, a)
    return [s.cast(a) for a in alist]


def is_expr(a) -> bool:
    """Return True if `a` is a Helix expression."""
    return isinstance(a, ExprRef)


def is_app(a) -> bool:
    """Return True if `a` is a Helix function application or numeral constant."""
    if not isinstance(a, ExprRef):
        return False
    return bool(Helix_is_app(a.ctx_ref(), a.as_ast()))


def is_const(a) -> bool:
    """Return True if `a` is a 0-ary constant/variable/numeral expression."""
    return is_app(a) and a.num_args() == 0


def is_var(a) -> bool:
    """Return True if `a` is a de-Bruijn bound variable."""
    return is_expr(a) and _ast_kind(a.ctx, a) == HELIX_VAR_AST


def get_var_index(a) -> int:
    """Return the de-Bruijn index of bound variable `a`."""
    _hx_assert(is_var(a), "Helix bound variable expected")
    return int(Helix_get_index_value(a.ctx_ref(), a.as_ast()))


def is_app_of(a, k) -> bool:
    """Return True if `a` is an application with declaration kind `k`."""
    return is_app(a) and a.kind() == k


def _mk_bin(f, a, b):
    _hx_assert(a.ctx == b.ctx, "Context mismatch")
    args = (Ast * 2)(a.as_ast(), b.as_ast())
    return f(a.ctx_ref(), 2, args)


def If(a, b, c, ctx=None):
    """Create an if-then-else expression (or tactic `Cond` if given Probe/Tactic)."""
    if isinstance(a, Probe) or isinstance(b, Tactic) or isinstance(c, Tactic):
        return Cond(a, b, c, ctx)
    ctx = _get_ctx(_ctx_from_ast_arg_list([a, b, c], ctx))
    a = BoolSort(ctx).cast(a)
    b, c = _coerce_exprs(b, c, ctx)
    _hx_assert(a.ctx == b.ctx, "Context mismatch")
    return _to_expr_ref(Helix_mk_ite(ctx.ref(), a.as_ast(), b.as_ast(), c.as_ast()), ctx)


def Distinct(*args):
    """Create a pairwise-distinctness Boolean formula."""
    args = _get_args(args)
    _hx_assert(len(args) >= 1, "At least one argument expected")
    ctx = _ctx_from_ast_arg_list(args)
    _hx_assert(ctx is not None, "At least one argument must be a Helix expression")
    args = _coerce_expr_list(args, ctx)
    if len(args) == 1:
        return BoolVal(True, ctx)
    _args, sz = _to_ast_array(args)
    return BoolRef(Helix_mk_distinct(ctx.ref(), sz, _args), ctx)


def Const(name, sort):
    """Create a constant of `sort` named `name`."""
    _hx_assert(isinstance(sort, SortRef), "Helix sort expected")
    ctx = sort.ctx
    return _to_expr_ref(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), sort.ast), ctx)


def Consts(names, sort):
    """Create a list of constants of `sort` from space-separated string or iterable `names`."""
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [Const(name, sort) for name in names]


def FreshConst(sort, prefix="c"):
    """Create a fresh constant of `sort`."""
    _hx_assert(is_sort(sort), "Helix sort expected")
    ctx = sort.ctx
    return _to_expr_ref(Helix_mk_fresh_const(ctx.ref(), prefix, sort.ast), ctx)


def Var(idx: int, s: SortRef) -> ExprRef:
    """Create a de-Bruijn bound variable with index `idx` and sort `s`."""
    _hx_assert(is_sort(s), "Helix sort expected")
    return _to_expr_ref(Helix_mk_bound(s.ctx_ref(), idx, s.ast), s.ctx)


def RealVar(idx: int, ctx=None) -> ExprRef:
    """Create a Real de-Bruijn bound variable with index `idx`."""
    return Var(idx, RealSort(ctx))


def RealVarVector(n: int, ctx=None):
    """Create `n` Real de-Bruijn bound variables `Var(0) .. Var(n-1)`."""
    return [RealVar(i, ctx) for i in range(n)]


# =========================================================================
# Booleans
# =========================================================================


class BoolSortRef(SortRef):
    """Boolean sort."""

    def cast(self, val):
        if isinstance(val, bool):
            return BoolVal(val, self.ctx)
        if is_expr(val):
            _hx_assert(self.ctx == val.ctx, "Context mismatch")
            _hx_assert(self.eq(val.sort()), f"Bool sort expected, got {val.sort()}")
            return val
        raise HelixException(f"Cannot cast {type(val).__name__} to Bool")

    def subsort(self, other):
        return isinstance(other, ArithSortRef)

    def is_int(self):
        return False

    def is_bool(self):
        return True


class BoolRef(ExprRef):
    """Boolean expressions."""

    def sort(self):
        return BoolSort(self.ctx)

    def __and__(self, other):
        return And(self, other)

    def __rand__(self, other):
        return And(other, self)

    def __or__(self, other):
        return Or(self, other)

    def __ror__(self, other):
        return Or(other, self)

    def __xor__(self, other):
        return Xor(self, other)

    def __rxor__(self, other):
        return Xor(other, self)

    def __invert__(self):
        return Not(self)

    def __add__(self, other):
        return If(self, 1, 0) + other

    def __radd__(self, other):
        return other + If(self, 1, 0)

    def __mul__(self, other):
        return If(self, other, 0)

    def __rmul__(self, other):
        return If(self, other, 0)

    def py_value(self):
        v = Helix_get_bool_value(self.ctx_ref(), self.as_ast())
        if v == HELIX_L_TRUE:
            return True
        if v == HELIX_L_FALSE:
            return False
        raise HelixException(f"Cannot convert symbolic Bool '{self}' to Python bool")


def is_bool(a) -> bool:
    """Return True if `a` is a Boolean expression (excluding non-Bool lambdas)."""
    return isinstance(a, BoolRef) and not (isinstance(a, QuantifierRef) and a.is_lambda())


def is_true(a) -> bool:
    """Return True if `a` is the concrete Boolean constant True."""
    return is_app_of(a, HELIX_OP_TRUE)


def is_false(a) -> bool:
    """Return True if `a` is the concrete Boolean constant False."""
    return is_app_of(a, HELIX_OP_FALSE)


def is_and(a) -> bool:
    return is_app_of(a, HELIX_OP_AND)


def is_or(a) -> bool:
    return is_app_of(a, HELIX_OP_OR)


def is_implies(a) -> bool:
    return is_app_of(a, HELIX_OP_IMPLIES)


def is_not(a) -> bool:
    return is_app_of(a, HELIX_OP_NOT)


def is_eq(a) -> bool:
    return is_app_of(a, HELIX_OP_EQ) or is_app_of(a, HELIX_OP_IFF)


def is_distinct(a) -> bool:
    return is_app_of(a, HELIX_OP_DISTINCT)


def BoolSort(ctx=None):
    """Return the Boolean sort."""
    ctx = _get_ctx(ctx)
    return BoolSortRef(Helix_mk_bool_sort(ctx.ref()), ctx)


def BoolVal(val, ctx=None):
    """Return a concrete Boolean constant (`True` or `False`)."""
    ctx = _get_ctx(ctx)
    if val:
        return BoolRef(Helix_mk_true(ctx.ref()), ctx)
    return BoolRef(Helix_mk_false(ctx.ref()), ctx)


def Bool(name, ctx=None):
    """Create a Boolean constant named `name`."""
    ctx = _get_ctx(ctx)
    bs = BoolSort(ctx)
    return BoolRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), bs.ast), ctx)


def Bools(names, ctx=None):
    """Create a list of Boolean constants from space-separated string or iterable `names`."""
    ctx = _get_ctx(ctx)
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [Bool(name, ctx) for name in names]


def BoolVector(prefix, sz, ctx=None):
    """Create a list `[Bool(f'{prefix}__{i}') for i in range(sz)]`."""
    ctx = _get_ctx(ctx)
    return [Bool(f"{prefix}__{i}", ctx) for i in range(sz)]


def FreshBool(prefix="b", ctx=None):
    """Create a fresh Boolean constant."""
    ctx = _get_ctx(ctx)
    bs = BoolSort(ctx)
    return BoolRef(Helix_mk_fresh_const(ctx.ref(), prefix, bs.ast), ctx)


def Implies(a, b, ctx=None):
    """Create implication `a => b`."""
    ctx = _get_ctx(_ctx_from_ast_arg_list([a, b], ctx))
    s = BoolSort(ctx)
    a = s.cast(a)
    b = s.cast(b)
    return BoolRef(Helix_mk_implies(ctx.ref(), a.as_ast(), b.as_ast()), ctx)


def Iff(a, b, ctx=None):
    """Create bi-implication `a <=> b`."""
    ctx = _get_ctx(_ctx_from_ast_arg_list([a, b], ctx))
    s = BoolSort(ctx)
    a = s.cast(a)
    b = s.cast(b)
    return BoolRef(Helix_mk_iff(ctx.ref(), a.as_ast(), b.as_ast()), ctx)


def Xor(a, b, ctx=None):
    """Create Boolean exclusive-or `xor(a, b)`."""
    ctx = _get_ctx(_ctx_from_ast_arg_list([a, b], ctx))
    s = BoolSort(ctx)
    a = s.cast(a)
    b = s.cast(b)
    return BoolRef(Helix_mk_xor(ctx.ref(), a.as_ast(), b.as_ast()), ctx)


def Not(a, ctx=None):
    """Create Boolean negation (or Probe negation if `a` is a `Probe`)."""
    if isinstance(a, Probe):
        return Probe(Helix_probe_not(a.ctx.ref(), a.probe), a.ctx)
    ctx = _get_ctx(_ctx_from_ast_arg_list([a], ctx))
    a = BoolSort(ctx).cast(a)
    return BoolRef(Helix_mk_not(ctx.ref(), a.as_ast()), ctx)


def mk_not(a):
    """Create negation, eliminating double negation if `a` is already `Not(x)`."""
    if is_not(a):
        return a.arg(0)
    return Not(a)


def And(*args):
    """Create a conjunction of Boolean expressions (or `Probe`s)."""
    ctx = None
    if len(args) == 2 and isinstance(args[1], Context) and not is_expr(args[1]):
        ctx = args[1]
        args = _get_args((args[0],))
    else:
        args = _get_args(args)
    if len(args) > 0 and isinstance(args[-1], Context):
        ctx = args[-1]
        args = args[:-1]
    if any(isinstance(a, Probe) for a in args):
        c = _get_ctx(ctx if ctx is not None else next(a.ctx for a in args if isinstance(a, Probe)))
        return _probe_and(args, c)
    ctx = _get_ctx(_ctx_from_ast_arg_list(args, ctx))
    if len(args) == 0:
        return BoolVal(True, ctx)
    s = BoolSort(ctx)
    casted = [s.cast(a) for a in args]
    if len(casted) == 1:
        return casted[0]
    _args, sz = _to_ast_array(casted)
    return BoolRef(Helix_mk_and(ctx.ref(), sz, _args), ctx)


def Or(*args):
    """Create a disjunction of Boolean expressions (or `Probe`s)."""
    ctx = None
    if len(args) == 2 and isinstance(args[1], Context) and not is_expr(args[1]):
        ctx = args[1]
        args = _get_args((args[0],))
    else:
        args = _get_args(args)
    if len(args) > 0 and isinstance(args[-1], Context):
        ctx = args[-1]
        args = args[:-1]
    if any(isinstance(a, Probe) for a in args):
        c = _get_ctx(ctx if ctx is not None else next(a.ctx for a in args if isinstance(a, Probe)))
        return _probe_or(args, c)
    ctx = _get_ctx(_ctx_from_ast_arg_list(args, ctx))
    if len(args) == 0:
        return BoolVal(False, ctx)
    s = BoolSort(ctx)
    casted = [s.cast(a) for a in args]
    if len(casted) == 1:
        return casted[0]
    _args, sz = _to_ast_array(casted)
    return BoolRef(Helix_mk_or(ctx.ref(), sz, _args), ctx)


# =========================================================================
# Patterns, Quantifiers & Lambdas
# =========================================================================


class PatternRef(ExprRef):
    """Instantiation pattern (trigger) for quantifiers."""

    def _compute_ast_handle(self):
        return Helix_pattern_to_ast(self.ctx.ref(), self.ast)


def is_pattern(a) -> bool:
    return isinstance(a, PatternRef)


def MultiPattern(*args):
    """Create a multi-term quantifier instantiation pattern."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one term expected in MultiPattern")
    ctx = _ctx_from_ast_arg_list(args)
    _hx_assert(ctx is not None, "Helix expressions expected")
    _args, sz = _to_ast_array(args)
    return PatternRef(Helix_mk_pattern(ctx.ref(), sz, _args), ctx)


def _to_pattern(p):
    if isinstance(p, PatternRef):
        return p
    if isinstance(p, (list, tuple)):
        return MultiPattern(*p)
    _hx_assert(is_expr(p), "Helix expression or pattern expected")
    return MultiPattern(p)


class QuantifierRef(BoolRef):
    """Universal quantifier, existential quantifier, or lambda expression."""

    def sort(self):
        if self.is_lambda():
            return _sort(self.ctx, self.as_ast())
        return BoolSort(self.ctx)

    def is_forall(self) -> bool:
        return bool(Helix_is_quantifier_forall(self.ctx_ref(), self.as_ast()))

    def is_exists(self) -> bool:
        return bool(Helix_is_quantifier_exists(self.ctx_ref(), self.as_ast()))

    def is_lambda(self) -> bool:
        return bool(Helix_is_lambda(self.ctx_ref(), self.as_ast()))

    def domain(self):
        _hx_assert(self.is_lambda(), "Quantifier must be a lambda expression")
        return self.sort().domain()

    def domain_n(self, i):
        _hx_assert(self.is_lambda(), "Quantifier must be a lambda expression")
        return self.sort().domain_n(i)

    def range(self):
        _hx_assert(self.is_lambda(), "Quantifier must be a lambda expression")
        return self.sort().range()

    def __getitem__(self, arg):
        _hx_assert(self.is_lambda(), "Quantifier must be a lambda expression")
        return _array_select(self, arg)

    def num_patterns(self) -> int:
        return int(Helix_get_quantifier_num_patterns(self.ctx_ref(), self.as_ast()))

    def pattern(self, idx):
        _hx_assert(0 <= idx < self.num_patterns(), "Invalid pattern index")
        return PatternRef(Helix_get_quantifier_pattern_ast(self.ctx_ref(), self.as_ast(), idx), self.ctx)

    def body(self):
        return _to_expr_ref(Helix_get_quantifier_body(self.ctx_ref(), self.as_ast()), self.ctx)

    def num_vars(self) -> int:
        return int(Helix_get_quantifier_num_bound(self.ctx_ref(), self.as_ast()))

    def var_name(self, idx) -> str:
        _hx_assert(0 <= idx < self.num_vars(), "Invalid bound variable index")
        return _symbol2py(self.ctx, Helix_get_quantifier_bound_name(self.ctx_ref(), self.as_ast(), idx))

    def var_sort(self, idx):
        _hx_assert(0 <= idx < self.num_vars(), "Invalid bound variable index")
        return _to_sort_ref(Helix_get_quantifier_bound_sort(self.ctx_ref(), self.as_ast(), idx), self.ctx)

    def children(self):
        return [self.body()]


def is_quantifier(a) -> bool:
    return isinstance(a, QuantifierRef)


def is_lambda(a) -> bool:
    return isinstance(a, QuantifierRef) and a.is_lambda()


def _mk_quantifier(is_forall, vs, body, weight=1, patterns=()):
    if is_app(vs):
        vs = [vs]
    else:
        vs = list(_get_args(vs))
    _hx_assert(len(vs) > 0, "Quantifier requires at least one bound variable")
    _hx_assert(all(is_const(v) for v in vs), "Bound variables must be constants")
    ctx = vs[0].ctx
    body = BoolSort(ctx).cast(body)
    num_vars = len(vs)
    _vs = (Ast * num_vars)(*[v.as_ast() for v in vs])
    pats = [_to_pattern(p) for p in patterns]
    num_pats = len(pats)
    _pats = (Pattern * num_pats)(*[p.ast for p in pats])
    if is_forall:
        raw = Helix_mk_forall_const(ctx.ref(), weight, num_vars, _vs, num_pats, _pats, body.as_ast())
    else:
        raw = Helix_mk_exists_const(ctx.ref(), weight, num_vars, _vs, num_pats, _pats, body.as_ast())
    return QuantifierRef(raw, ctx)


def ForAll(vs, body, weight=1, qid="", skid="", patterns=(), no_patterns=()):
    """Create a universally quantified formula `ForAll(vs, body)`."""
    return _mk_quantifier(True, vs, body, weight=weight, patterns=patterns)


def Exists(vs, body, weight=1, qid="", skid="", patterns=(), no_patterns=()):
    """Create an existentially quantified formula `Exists(vs, body)`."""
    return _mk_quantifier(False, vs, body, weight=weight, patterns=patterns)


def Lambda(vs, body):
    """Create a lambda expression `Lambda(vs, body)`."""
    if is_app(vs):
        vs = [vs]
    else:
        vs = list(_get_args(vs))
    _hx_assert(len(vs) > 0, "Lambda requires at least one bound variable")
    ctx = vs[0].ctx
    if not is_expr(body):
        body = _py2expr(body, ctx)
    num_vars = len(vs)
    _vs = (Ast * num_vars)(*[v.as_ast() for v in vs])
    return QuantifierRef(Helix_mk_lambda_const(ctx.ref(), num_vars, _vs, body.as_ast()), ctx)


# =========================================================================
# Arithmetic (Int & Real)
# =========================================================================


class ArithSortRef(SortRef):
    """Integer and Real sorts."""

    def is_real(self) -> bool:
        return self.kind() == HELIX_REAL_SORT

    def is_int(self) -> bool:
        return self.kind() == HELIX_INT_SORT

    def is_bool(self) -> bool:
        return False

    def subsort(self, other) -> bool:
        return self.is_int() and isinstance(other, ArithSortRef) and other.is_real()

    def cast(self, val):
        if is_expr(val):
            _hx_assert(self.ctx == val.ctx, "Context mismatch")
            if self.eq(val.sort()):
                return val
            if self.is_real() and is_int(val):
                return ToReal(val)
            if is_bool(val):
                one = IntVal(1, self.ctx) if self.is_int() else RealVal(1, self.ctx)
                zero = IntVal(0, self.ctx) if self.is_int() else RealVal(0, self.ctx)
                return If(val, one, zero)
            raise HelixException(f"Cannot cast sort {val.sort()} to {self}")
        if isinstance(val, bool):
            n = 1 if val else 0
            return IntVal(n, self.ctx) if self.is_int() else RealVal(n, self.ctx)
        if _is_int(val):
            return IntVal(val, self.ctx) if self.is_int() else RealVal(val, self.ctx)
        if isinstance(val, (float, Fraction, str)):
            if self.is_real():
                return RealVal(val, self.ctx)
            if isinstance(val, str):
                return IntVal(val, self.ctx)
            raise HelixException(f"Cannot cast {type(val).__name__} to Int")
        raise HelixException(f"Cannot cast {type(val).__name__} to {self}")


def is_arith_sort(s) -> bool:
    return isinstance(s, ArithSortRef)


class ArithRef(ExprRef):
    """Integer and Real arithmetic expressions."""

    def sort(self):
        return ArithSortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def is_int(self) -> bool:
        return self.sort().is_int()

    def is_real(self) -> bool:
        return self.sort().is_real()

    def __add__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(_mk_bin(Helix_mk_add, a, b), self.ctx)

    def __radd__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(_mk_bin(Helix_mk_add, b, a), self.ctx)

    def __mul__(self, other):
        if isinstance(other, BoolRef) and is_bool(other):
            return If(other, self, 0)
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(_mk_bin(Helix_mk_mul, a, b), self.ctx)

    def __rmul__(self, other):
        if isinstance(other, BoolRef) and is_bool(other):
            return If(other, self, 0)
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(_mk_bin(Helix_mk_mul, b, a), self.ctx)

    def __sub__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(_mk_bin(Helix_mk_sub, a, b), self.ctx)

    def __rsub__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(_mk_bin(Helix_mk_sub, b, a), self.ctx)

    def __pow__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(Helix_mk_power(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rpow__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(Helix_mk_power(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __truediv__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(Helix_mk_div(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rtruediv__(self, other):
        a, b = _coerce_exprs(self, other)
        return _to_expr_ref(Helix_mk_div(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __floordiv__(self, other):
        return self.__truediv__(other)

    def __rfloordiv__(self, other):
        return self.__rtruediv__(other)

    def __mod__(self, other):
        a, b = _coerce_exprs(self, other)
        _hx_assert(a.is_int(), "Helix integer expression expected for %")
        return ArithRef(Helix_mk_mod(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rmod__(self, other):
        a, b = _coerce_exprs(self, other)
        _hx_assert(a.is_int(), "Helix integer expression expected for %")
        return ArithRef(Helix_mk_mod(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __neg__(self):
        return _to_expr_ref(Helix_mk_unary_minus(self.ctx_ref(), self.as_ast()), self.ctx)

    def __pos__(self):
        return self

    def __le__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_le(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __lt__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_lt(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __gt__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_gt(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __ge__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_ge(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __abs__(self):
        return Abs(self)


class IntNumRef(ArithRef):
    """Concrete integer numeral."""

    def as_long(self) -> int:
        return int(self.as_string())

    def as_string(self) -> str:
        return Helix_get_numeral_string(self.ctx_ref(), self.as_ast())

    def as_binary_string(self) -> str:
        return Helix_get_numeral_binary_string(self.ctx_ref(), self.as_ast())

    def py_value(self) -> int:
        return self.as_long()


class RatNumRef(ArithRef):
    """Concrete rational numeral of sort Real."""

    def numerator(self):
        return IntNumRef(Helix_get_numerator(self.ctx_ref(), self.as_ast()), self.ctx)

    def denominator(self):
        return IntNumRef(Helix_get_denominator(self.ctx_ref(), self.as_ast()), self.ctx)

    def numerator_as_long(self) -> int:
        return self.numerator().as_long()

    def denominator_as_long(self) -> int:
        return self.denominator().as_long()

    def is_int(self) -> bool:
        return False

    def is_real(self) -> bool:
        return True

    def is_int_value(self) -> bool:
        return self.denominator_as_long() == 1

    def as_long(self) -> int:
        _hx_assert(self.is_int_value(), "Rational value is not an integer")
        return self.numerator_as_long()

    def as_decimal(self, prec=10) -> str:
        return Helix_get_numeral_decimal_string(self.ctx_ref(), self.as_ast(), prec)

    def as_string(self) -> str:
        return Helix_get_numeral_string(self.ctx_ref(), self.as_ast())

    def as_fraction(self) -> Fraction:
        return Fraction(self.numerator_as_long(), self.denominator_as_long())

    def py_value(self) -> Fraction:
        return self.as_fraction()


def is_arith(a) -> bool:
    return isinstance(a, ArithRef)


def is_int(a) -> bool:
    return is_arith(a) and a.is_int()


def is_real(a) -> bool:
    return is_arith(a) and a.is_real()


def _is_numeral(ctx, a) -> bool:
    return bool(Helix_is_numeral_ast(ctx.ref(), a))


def is_int_value(a) -> bool:
    return is_arith(a) and a.is_int() and _is_numeral(a.ctx, a.as_ast())


def is_rational_value(a) -> bool:
    return is_arith(a) and a.is_real() and _is_numeral(a.ctx, a.as_ast())


def is_add(a) -> bool:
    return is_app_of(a, HELIX_OP_ADD)


def is_mul(a) -> bool:
    return is_app_of(a, HELIX_OP_MUL)


def is_sub(a) -> bool:
    return is_app_of(a, HELIX_OP_SUB)


def is_div(a) -> bool:
    return is_app_of(a, HELIX_OP_DIV)


def is_idiv(a) -> bool:
    return is_app_of(a, HELIX_OP_IDIV)


def is_mod(a) -> bool:
    return is_app_of(a, HELIX_OP_MOD)


def is_le(a) -> bool:
    return is_app_of(a, HELIX_OP_LE)


def is_lt(a) -> bool:
    return is_app_of(a, HELIX_OP_LT)


def is_ge(a) -> bool:
    return is_app_of(a, HELIX_OP_GE)


def is_gt(a) -> bool:
    return is_app_of(a, HELIX_OP_GT)


def is_is_int(a) -> bool:
    return is_app_of(a, HELIX_OP_IS_INT)


def is_to_real(a) -> bool:
    return is_app_of(a, HELIX_OP_TO_REAL)


def is_to_int(a) -> bool:
    return is_app_of(a, HELIX_OP_TO_INT)


def IntSort(ctx=None):
    """Return the Int sort."""
    ctx = _get_ctx(ctx)
    return ArithSortRef(Helix_mk_int_sort(ctx.ref()), ctx)


def RealSort(ctx=None):
    """Return the Real sort."""
    ctx = _get_ctx(ctx)
    return ArithSortRef(Helix_mk_real_sort(ctx.ref()), ctx)


def IntVal(val, ctx=None):
    """Return a concrete Int numeral from an int or decimal string."""
    ctx = _get_ctx(ctx)
    s = IntSort(ctx)
    return IntNumRef(Helix_mk_numeral(ctx.ref(), str(val), s.ast), ctx)


def RealVal(val, ctx=None):
    """Return a concrete Real numeral from int, float, Fraction, or string."""
    ctx = _get_ctx(ctx)
    if isinstance(val, Fraction):
        s = f"{val.numerator}/{val.denominator}"
    elif isinstance(val, float):
        fr = Fraction(str(val))
        s = f"{fr.numerator}/{fr.denominator}"
    elif isinstance(val, str):
        vs = val.strip()
        if "e" in vs or "E" in vs:
            fr = Fraction(vs)
            s = f"{fr.numerator}/{fr.denominator}"
        else:
            s = vs
    else:
        s = str(val)
    rs = RealSort(ctx)
    return RatNumRef(Helix_mk_numeral(ctx.ref(), s, rs.ast), ctx)


def RatVal(a, b, ctx=None):
    """Return a concrete Real rational numeral `a / b`."""
    ctx = _get_ctx(ctx)
    _hx_assert(b != 0, "Zero denominator")
    rs = RealSort(ctx)
    return RatNumRef(Helix_mk_numeral(ctx.ref(), f"{a}/{b}", rs.ast), ctx)


def Q(a, b, ctx=None):
    """Shorthand for `RatVal(a, b, ctx)`."""
    return RatVal(a, b, ctx)


def Int(name, ctx=None):
    """Create an Int constant named `name`."""
    ctx = _get_ctx(ctx)
    s = IntSort(ctx)
    return ArithRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), s.ast), ctx)


def Ints(names, ctx=None):
    """Create a list of Int constants from space-separated string or iterable `names`."""
    ctx = _get_ctx(ctx)
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [Int(name, ctx) for name in names]


def IntVector(prefix, sz, ctx=None):
    """Create `[Int(f'{prefix}__{i}') for i in range(sz)]`."""
    ctx = _get_ctx(ctx)
    return [Int(f"{prefix}__{i}", ctx) for i in range(sz)]


def FreshInt(prefix="x", ctx=None):
    """Create a fresh Int constant."""
    ctx = _get_ctx(ctx)
    s = IntSort(ctx)
    return ArithRef(Helix_mk_fresh_const(ctx.ref(), prefix, s.ast), ctx)


def Real(name, ctx=None):
    """Create a Real constant named `name`."""
    ctx = _get_ctx(ctx)
    s = RealSort(ctx)
    return ArithRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), s.ast), ctx)


def Reals(names, ctx=None):
    """Create a list of Real constants from space-separated string or iterable `names`."""
    ctx = _get_ctx(ctx)
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [Real(name, ctx) for name in names]


def RealVector(prefix, sz, ctx=None):
    """Create `[Real(f'{prefix}__{i}') for i in range(sz)]`."""
    ctx = _get_ctx(ctx)
    return [Real(f"{prefix}__{i}", ctx) for i in range(sz)]


def FreshReal(prefix="r", ctx=None):
    """Create a fresh Real constant."""
    ctx = _get_ctx(ctx)
    s = RealSort(ctx)
    return ArithRef(Helix_mk_fresh_const(ctx.ref(), prefix, s.ast), ctx)


def ToReal(a):
    """Convert Int expression `a` to Real."""
    if _is_int(a):
        return RealVal(a)
    _hx_assert(is_int(a), "Helix integer expression expected")
    return ArithRef(Helix_mk_int2real(a.ctx_ref(), a.as_ast()), a.ctx)


def ToInt(a):
    """Convert Real expression `a` to Int (floor)."""
    if isinstance(a, (float, Fraction)):
        a = RealVal(a)
    _hx_assert(is_real(a), "Helix real expression expected")
    return ArithRef(Helix_mk_real2int(a.ctx_ref(), a.as_ast()), a.ctx)


def IsInt(a):
    """Return Boolean predicate testing whether Real expression `a` is an integer."""
    if isinstance(a, (float, Fraction)):
        a = RealVal(a)
    _hx_assert(is_real(a), "Helix real expression expected")
    return BoolRef(Helix_mk_is_int(a.ctx_ref(), a.as_ast()), a.ctx)


def Rem(a, b):
    """Integer remainder `rem(a, b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(a.is_int(), "Helix integer expression expected")
    return ArithRef(Helix_mk_rem(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def Divisible(a, k):
    """Return Boolean predicate `((_ divisible k) a)` for positive integer `k`."""
    _hx_assert(is_int(a), "Helix integer expression expected")
    _hx_assert(_is_int(k) and k > 0, "Positive integer divisor expected")
    return BoolRef(Helix_mk_divisible(a.ctx_ref(), a.as_ast(), k), a.ctx)


def Sum(*args):
    """Create the sum of arithmetic or bit-vector expressions."""
    args = _get_args(args)
    if len(args) == 0:
        return 0
    ctx = _ctx_from_ast_arg_list(args)
    if ctx is None:
        total = 0
        for x in args:
            total = total + x
        return total
    args = _coerce_expr_list(args, ctx)
    if is_bv(args[0]):
        acc = args[0]
        for x in args[1:]:
            acc = acc + x
        return acc
    if len(args) == 1:
        return args[0]
    _args, sz = _to_ast_array(args)
    if is_ff(args[0]):
        return FiniteFieldRef(Helix_mk_ff_add(ctx.ref(), sz, _args), ctx)
    return _to_expr_ref(Helix_mk_add(ctx.ref(), sz, _args), ctx)


def Product(*args):
    """Create the product of arithmetic, bit-vector, or finite-field expressions."""
    args = _get_args(args)
    if len(args) == 0:
        return 1
    ctx = _ctx_from_ast_arg_list(args)
    if ctx is None:
        acc = 1
        for x in args:
            acc = acc * x
        return acc
    args = _coerce_expr_list(args, ctx)
    if is_bv(args[0]):
        acc = args[0]
        for x in args[1:]:
            acc = acc * x
        return acc
    if len(args) == 1:
        return args[0]
    _args, sz = _to_ast_array(args)
    if is_ff(args[0]):
        return FiniteFieldRef(Helix_mk_ff_mul(ctx.ref(), sz, _args), ctx)
    return _to_expr_ref(Helix_mk_mul(ctx.ref(), sz, _args), ctx)


def Abs(arg):
    """Create the absolute value of an arithmetic expression."""
    if is_int(arg):
        return ArithRef(Helix_mk_abs(arg.ctx_ref(), arg.as_ast()), arg.ctx)
    return If(arg >= 0, arg, -arg)


# =========================================================================
# Bit-Vectors
# =========================================================================


class BitVecSortRef(SortRef):
    """Bit-vector sort of fixed width `size()`."""

    def size(self) -> int:
        return int(Helix_get_bv_sort_size(self.ctx_ref(), self.ast))

    def subsort(self, other) -> bool:
        return False

    def cast(self, val):
        if is_expr(val):
            _hx_assert(self.ctx == val.ctx, "Context mismatch")
            _hx_assert(self.eq(val.sort()), f"BitVec sort mismatch: expected {self}, got {val.sort()}")
            return val
        if _is_int(val) or isinstance(val, str):
            return BitVecVal(val, self)
        raise HelixException(f"Cannot cast {type(val).__name__} to {self}")


def is_bv_sort(s) -> bool:
    return isinstance(s, BitVecSortRef)


class BitVecRef(ExprRef):
    """Bit-vector expressions."""

    def sort(self):
        return BitVecSortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def size(self) -> int:
        return self.sort().size()

    def __add__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvadd(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __radd__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvadd(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __mul__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvmul(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rmul__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvmul(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __sub__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvsub(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rsub__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvsub(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __or__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvor(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __ror__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvor(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __and__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvand(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rand__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvand(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __xor__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvxor(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rxor__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvxor(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __pos__(self):
        return self

    def __neg__(self):
        return BitVecRef(Helix_mk_bvneg(self.ctx_ref(), self.as_ast()), self.ctx)

    def __invert__(self):
        return BitVecRef(Helix_mk_bvnot(self.ctx_ref(), self.as_ast()), self.ctx)

    def __truediv__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvsdiv(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rtruediv__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvsdiv(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __floordiv__(self, other):
        return self.__truediv__(other)

    def __rfloordiv__(self, other):
        return self.__rtruediv__(other)

    def __mod__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvsmod(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rmod__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvsmod(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __le__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_bvsle(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __lt__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_bvslt(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __gt__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_bvsgt(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __ge__(self, other):
        a, b = _coerce_exprs(self, other)
        return BoolRef(Helix_mk_bvsge(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rshift__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvashr(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rrshift__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvashr(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)

    def __lshift__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvshl(self.ctx_ref(), a.as_ast(), b.as_ast()), self.ctx)

    def __rlshift__(self, other):
        a, b = _coerce_exprs(self, other)
        return BitVecRef(Helix_mk_bvshl(self.ctx_ref(), b.as_ast(), a.as_ast()), self.ctx)


class BitVecNumRef(BitVecRef):
    """Concrete bit-vector numeral."""

    def as_long(self) -> int:
        return int(self.as_string())

    def as_signed_long(self) -> int:
        sz = self.size()
        val = self.as_long()
        half = 1 << (sz - 1)
        if val >= half:
            val -= 1 << sz
        return val

    def as_string(self) -> str:
        return Helix_get_numeral_string(self.ctx_ref(), self.as_ast())

    def as_binary_string(self) -> str:
        return Helix_get_numeral_binary_string(self.ctx_ref(), self.as_ast())

    def py_value(self) -> int:
        return self.as_long()


def is_bv(a) -> bool:
    return isinstance(a, BitVecRef)


def is_bv_value(a) -> bool:
    return is_bv(a) and _is_numeral(a.ctx, a.as_ast())


def BitVecSort(sz, ctx=None):
    """Return a bit-vector sort of width `sz`."""
    ctx = _get_ctx(ctx)
    _hx_assert(_is_int(sz) and sz > 0, "Positive integer bit-vector width expected")
    return BitVecSortRef(Helix_mk_bv_sort(ctx.ref(), sz), ctx)


def BitVecVal(val, bv, ctx=None):
    """Create a concrete bit-vector value of width/sort `bv`."""
    if is_bv_sort(bv):
        ctx = bv.ctx
        s = bv
    else:
        ctx = _get_ctx(ctx)
        s = BitVecSort(bv, ctx)
    if isinstance(val, (list, tuple)):
        n = len(val)
        _hx_assert(n == s.size(), "Bit list length must match bit-vector width")
        bits = (ctypes.c_bool * n)(*[bool(b) for b in val])
        return BitVecNumRef(Helix_mk_bv_numeral(ctx.ref(), n, bits), ctx)
    if isinstance(val, bool):
        val = 1 if val else 0
    return BitVecNumRef(Helix_mk_numeral(ctx.ref(), str(val), s.ast), ctx)


def BitVec(name, bv, ctx=None):
    """Create a bit-vector constant named `name` with width/sort `bv`."""
    if isinstance(bv, BitVecSortRef):
        ctx = bv.ctx
        s = bv
    else:
        ctx = _get_ctx(ctx)
        s = BitVecSort(bv, ctx)
    return BitVecRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), s.ast), ctx)


def BitVecs(names, bv, ctx=None):
    """Create a list of bit-vector constants."""
    if isinstance(bv, BitVecSortRef):
        ctx = bv.ctx
    else:
        ctx = _get_ctx(ctx)
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [BitVec(name, bv, ctx) for name in names]


def BitVecVector(prefix, sz, bv, ctx=None):
    """Create `[BitVec(f'{prefix}__{i}', bv) for i in range(sz)]`."""
    if isinstance(bv, BitVecSortRef):
        ctx = bv.ctx
    else:
        ctx = _get_ctx(ctx)
    return [BitVec(f"{prefix}__{i}", bv, ctx) for i in range(sz)]


def BV2Int(a, is_signed=False):
    """Convert bit-vector `a` to an Int (unsigned by default, or two's-complement signed)."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return ArithRef(Helix_mk_bv2int(a.ctx_ref(), a.as_ast(), bool(is_signed)), a.ctx)


def Int2BV(a, num_bits):
    """Convert Int expression `a` to a bit-vector of width `num_bits`."""
    _hx_assert(is_int(a), "Helix integer expression expected")
    _hx_assert(_is_int(num_bits) and num_bits > 0, "Positive bit width expected")
    return BitVecRef(Helix_mk_int2bv(a.ctx_ref(), num_bits, a.as_ast()), a.ctx)


def Concat(*args):
    """Concatenate two or more bit-vector expressions (MSB first)."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one bit-vector expected")
    _hx_assert(all(is_bv(a) for a in args), "Helix bit-vector expressions expected")
    ctx = args[0].ctx
    res = args[0]
    for a in args[1:]:
        _hx_assert(a.ctx == ctx, "Context mismatch")
        res = BitVecRef(Helix_mk_concat(ctx.ref(), res.as_ast(), a.as_ast()), ctx)
    return res


def Extract(high, low, a):
    """Extract bits `[high:low]` (inclusive, 0 = LSB) from bit-vector `a`."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    _hx_assert(_is_int(high) and _is_int(low) and 0 <= low <= high < a.size(), "Invalid extract bit range")
    return BitVecRef(Helix_mk_extract(a.ctx_ref(), high, low, a.as_ast()), a.ctx)


def ULE(a, b):
    """Unsigned less-than-or-equal `a <=_u b`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BoolRef(Helix_mk_bvule(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def ULT(a, b):
    """Unsigned less-than `a <_u b`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BoolRef(Helix_mk_bvult(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def UGE(a, b):
    """Unsigned greater-than-or-equal `a >=_u b`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BoolRef(Helix_mk_bvuge(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def UGT(a, b):
    """Unsigned greater-than `a >_u b`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BoolRef(Helix_mk_bvugt(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def UDiv(a, b):
    """Unsigned bit-vector division."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvudiv(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def URem(a, b):
    """Unsigned bit-vector remainder."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvurem(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def SRem(a, b):
    """Signed bit-vector remainder."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvsrem(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def SMod(a, b):
    """Signed bit-vector modulus (matches Z3's SMod)."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvsmod(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def LShR(a, b):
    """Logical (unsigned) right shift."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvlshr(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def RotateLeft(a, b):
    """Rotate bit-vector `a` left by `b` bits (Python int or BitVecRef)."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    if _is_int(b):
        _hx_assert(b >= 0, "Non-negative rotation count expected")
        return BitVecRef(Helix_mk_rotate_left(a.ctx_ref(), b, a.as_ast()), a.ctx)
    a, b = _coerce_exprs(a, b)
    sz = a.size()
    if sz == 1:
        return a
    m = URem(b, BitVecVal(sz, sz, a.ctx))
    zero = BitVecVal(0, sz, a.ctx)
    return If(m == zero, a, (a << m) | LShR(a, BitVecVal(sz, sz, a.ctx) - m))


def RotateRight(a, b):
    """Rotate bit-vector `a` right by `b` bits (Python int or BitVecRef)."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    if _is_int(b):
        _hx_assert(b >= 0, "Non-negative rotation count expected")
        return BitVecRef(Helix_mk_rotate_right(a.ctx_ref(), b, a.as_ast()), a.ctx)
    a, b = _coerce_exprs(a, b)
    sz = a.size()
    if sz == 1:
        return a
    m = URem(b, BitVecVal(sz, sz, a.ctx))
    zero = BitVecVal(0, sz, a.ctx)
    return If(m == zero, a, LShR(a, m) | (a << (BitVecVal(sz, sz, a.ctx) - m)))


def SignExt(n, a):
    """Sign-extend bit-vector `a` by `n` bits."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    _hx_assert(_is_int(n) and n >= 0, "Non-negative extension width expected")
    return BitVecRef(Helix_mk_sign_ext(a.ctx_ref(), n, a.as_ast()), a.ctx)


def ZeroExt(n, a):
    """Zero-extend bit-vector `a` by `n` bits."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    _hx_assert(_is_int(n) and n >= 0, "Non-negative extension width expected")
    return BitVecRef(Helix_mk_zero_ext(a.ctx_ref(), n, a.as_ast()), a.ctx)


def RepeatBitVec(n, a):
    """Repeat bit-vector `a` `n` times."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    _hx_assert(_is_int(n) and n > 0, "Positive repeat count expected")
    return BitVecRef(Helix_mk_repeat(a.ctx_ref(), n, a.as_ast()), a.ctx)


def BVComp(a, b):
    """1-bit bit-vector equality comparison `(bvcomp a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvcomp(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def BVRedAnd(a):
    """Bitwise reduction AND returning a 1-bit bit-vector."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    all_ones = BitVecVal((1 << a.size()) - 1, a.size(), a.ctx)
    return BVComp(a, all_ones)


def BVRedOr(a):
    """Bitwise reduction OR returning a 1-bit bit-vector."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    zero = BitVecVal(0, a.size(), a.ctx)
    return ~BVComp(a, zero)


def BvNand(a, b):
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvnand(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def BvNor(a, b):
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvnor(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def BvXnor(a, b):
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return BitVecRef(Helix_mk_bvxnor(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def BVAddNoOverflow(a, b, signed):
    """Predicate that `a + b` does not overflow (signed or unsigned)."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    if not signed:
        return Not(BoolRef(Helix_mk_bvuaddo(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx))
    zero = BitVecVal(0, a.size(), a.ctx)
    return Implies(And(zero < a, zero < b), zero < (a + b))


def BVAddNoUnderflow(a, b):
    """Predicate that signed `a + b` does not underflow."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    zero = BitVecVal(0, a.size(), a.ctx)
    return Implies(And(a < zero, b < zero), (a + b) < zero)


def BVSubNoOverflow(a, b):
    """Predicate that signed `a - b` does not overflow."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    sz = a.size()
    zero = BitVecVal(0, sz, a.ctx)
    min_val = BitVecVal(1 << (sz - 1), sz, a.ctx)
    return If(b == min_val, a < zero, Implies(And(zero < a, zero < (-b)), zero < (a - b)))


def BVSubNoUnderflow(a, b, signed):
    """Predicate that `a - b` does not underflow (signed or unsigned)."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    if not signed:
        return Not(BoolRef(Helix_mk_bvusubo(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx))
    zero = BitVecVal(0, a.size(), a.ctx)
    return Implies(And(a < zero, zero < b), (a - b) < zero)


def BVSDivNoOverflow(a, b):
    """Predicate that signed `a / b` does not overflow."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return Not(BoolRef(Helix_mk_bvsdivo(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx))


def BVSNegNoOverflow(a):
    """Predicate that signed `-a` does not overflow."""
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    return Not(BoolRef(Helix_mk_bvnego(a.ctx_ref(), a.as_ast()), a.ctx))


def BVMulNoOverflow(a, b, signed):
    """Predicate that `a * b` does not overflow (signed or unsigned)."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    if not signed:
        return Not(BoolRef(Helix_mk_bvumulo(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx))
    sz = a.size()
    prod = SignExt(sz, a) * SignExt(sz, b)
    max_s = BitVecVal((1 << (sz - 1)) - 1, 2 * sz, a.ctx)
    return prod <= max_s


def BVMulNoUnderflow(a, b):
    """Predicate that signed `a * b` does not underflow."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_bv(a), "Helix bit-vector expression expected")
    sz = a.size()
    prod = SignExt(sz, a) * SignExt(sz, b)
    min_s = BitVecVal(-(1 << (sz - 1)), 2 * sz, a.ctx)
    return prod >= min_s


# =========================================================================
# Floating-Point Arithmetic (IEEE-754)
# =========================================================================


class FPRMSortRef(SortRef):
    """Floating-point rounding mode sort (`RoundingMode`)."""

    def subsort(self, other) -> bool:
        return False

    def cast(self, val):
        _hx_assert(is_fprm(val), "Helix rounding mode expression expected")
        _hx_assert(self.ctx == val.ctx, "Context mismatch")
        return val


def is_fprm_sort(s) -> bool:
    """Return True if `s` is the floating-point rounding mode sort."""
    return isinstance(s, FPRMSortRef)


class FPRMRef(ExprRef):
    """Floating-point rounding mode expression."""

    def sort(self):
        return FPRMSortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def as_string(self) -> str:
        return Helix_ast_to_string(self.ctx_ref(), self.as_ast())


def is_fprm(a) -> bool:
    """Return True if `a` is a floating-point rounding mode expression."""
    return isinstance(a, FPRMRef)


_FPRM_VALUE_KINDS = frozenset(
    {
        HELIX_OP_FPA_RM_NEAREST_TIES_TO_EVEN,
        HELIX_OP_FPA_RM_NEAREST_TIES_TO_AWAY,
        HELIX_OP_FPA_RM_TOWARD_POSITIVE,
        HELIX_OP_FPA_RM_TOWARD_NEGATIVE,
        HELIX_OP_FPA_RM_TOWARD_ZERO,
    }
)


def is_fprm_value(a) -> bool:
    """Return True if `a` is a concrete floating-point rounding mode constant."""
    return is_fprm(a) and is_app(a) and a.kind() in _FPRM_VALUE_KINDS


def FPRMSort(ctx=None):
    """Return the IEEE-754 `RoundingMode` sort."""
    ctx = _get_ctx(ctx)
    return FPRMSortRef(Helix_mk_fpa_rounding_mode_sort(ctx.ref()), ctx)


RoundingModeSort = FPRMSort


def FPRM(name, ctx=None):
    """Create a rounding mode constant named `name`."""
    ctx = _get_ctx(ctx)
    s = FPRMSort(ctx)
    return FPRMRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), s.ast), ctx)


def RNE(ctx=None):
    """Rounding mode: roundNearestTiesToEven (`RNE`)."""
    ctx = _get_ctx(ctx)
    return FPRMRef(Helix_mk_fpa_rne(ctx.ref()), ctx)


def RNA(ctx=None):
    """Rounding mode: roundNearestTiesToAway (`RNA`)."""
    ctx = _get_ctx(ctx)
    return FPRMRef(Helix_mk_fpa_rna(ctx.ref()), ctx)


def RTP(ctx=None):
    """Rounding mode: roundTowardPositive (`RTP`)."""
    ctx = _get_ctx(ctx)
    return FPRMRef(Helix_mk_fpa_rtp(ctx.ref()), ctx)


def RTN(ctx=None):
    """Rounding mode: roundTowardNegative (`RTN`)."""
    ctx = _get_ctx(ctx)
    return FPRMRef(Helix_mk_fpa_rtn(ctx.ref()), ctx)


def RTZ(ctx=None):
    """Rounding mode: roundTowardZero (`RTZ`)."""
    ctx = _get_ctx(ctx)
    return FPRMRef(Helix_mk_fpa_rtz(ctx.ref()), ctx)


RoundNearestTiesToEven = RNE
RoundNearestTiesToAway = RNA
RoundTowardPositive = RTP
RoundTowardNegative = RTN
RoundTowardZero = RTZ

_FPRM_KIND_TO_CTOR = {
    HELIX_OP_FPA_RM_NEAREST_TIES_TO_EVEN: RNE,
    HELIX_OP_FPA_RM_NEAREST_TIES_TO_AWAY: RNA,
    HELIX_OP_FPA_RM_TOWARD_POSITIVE: RTP,
    HELIX_OP_FPA_RM_TOWARD_NEGATIVE: RTN,
    HELIX_OP_FPA_RM_TOWARD_ZERO: RTZ,
}


def get_default_rounding_mode(ctx=None):
    """Return the default floating-point rounding mode for `ctx` (defaults to `RNE`)."""
    ctx = _get_ctx(ctx)
    stored = getattr(ctx, "_default_rounding_mode", None)
    if stored is None:
        return RNE(ctx)
    if isinstance(stored, int) and stored in _FPRM_KIND_TO_CTOR:
        return _FPRM_KIND_TO_CTOR[stored](ctx)
    return stored


def set_default_rounding_mode(rm, ctx=None):
    """Set the default floating-point rounding mode for `ctx`.

    Accepts either an `FPRMRef` (e.g., `RTZ(ctx)`) or one of the
    `HELIX_OP_FPA_RM_*` constants.
    """
    if isinstance(rm, int) and not isinstance(rm, bool) and rm in _FPRM_KIND_TO_CTOR:
        ctx = _get_ctx(ctx)
        ctx._default_rounding_mode = rm
        return
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    if ctx is None:
        ctx = rm.ctx
    else:
        _hx_assert(ctx == rm.ctx, "Context mismatch")
    if is_fprm_value(rm) and rm.kind() in _FPRM_KIND_TO_CTOR:
        ctx._default_rounding_mode = rm.kind()
    else:
        ctx._default_rounding_mode = rm


class FPSortRef(SortRef):
    """IEEE-754 floating-point sort `(_ FloatingPoint ebits sbits)`."""

    def ebits(self) -> int:
        return int(Helix_fpa_get_ebits(self.ctx_ref(), self.ast))

    def sbits(self) -> int:
        return int(Helix_fpa_get_sbits(self.ctx_ref(), self.ast))

    def subsort(self, other) -> bool:
        return False

    def cast(self, val):
        if is_expr(val):
            _hx_assert(self.ctx == val.ctx, "Context mismatch")
            _hx_assert(self.eq(val.sort()), f"FloatingPoint sort mismatch: expected {self}, got {val.sort()}")
            return val
        if not isinstance(val, bool) and isinstance(val, (int, float, Fraction, str)):
            return FPVal(val, self)
        raise HelixException(f"Cannot cast {type(val).__name__} to {self}")


def is_fp_sort(s) -> bool:
    """Return True if `s` is a floating-point sort."""
    return isinstance(s, FPSortRef)


def FPSort(ebits, sbits, ctx=None):
    """Return a floating-point sort with `ebits` exponent bits and `sbits` significand bits."""
    ctx = _get_ctx(ctx)
    _hx_assert(_is_int(ebits) and ebits >= 2, "Exponent bit-width must be an integer >= 2")
    _hx_assert(_is_int(sbits) and sbits >= 2, "Significand bit-width must be an integer >= 2")
    return FPSortRef(Helix_mk_fpa_sort(ctx.ref(), ebits, sbits), ctx)


def Float16(ctx=None):
    """Return IEEE-754 binary16 (half precision) sort `FPSort(5, 11)`."""
    ctx = _get_ctx(ctx)
    return FPSortRef(Helix_mk_fpa_sort_16(ctx.ref()), ctx)


FloatHalf = Float16


def Float32(ctx=None):
    """Return IEEE-754 binary32 (single precision) sort `FPSort(8, 24)`."""
    ctx = _get_ctx(ctx)
    return FPSortRef(Helix_mk_fpa_sort_32(ctx.ref()), ctx)


FloatSingle = Float32


def Float64(ctx=None):
    """Return IEEE-754 binary64 (double precision) sort `FPSort(11, 53)`."""
    ctx = _get_ctx(ctx)
    return FPSortRef(Helix_mk_fpa_sort_64(ctx.ref()), ctx)


FloatDouble = Float64


def Float128(ctx=None):
    """Return IEEE-754 binary128 (quadruple precision) sort `FPSort(15, 113)`."""
    ctx = _get_ctx(ctx)
    return FPSortRef(Helix_mk_fpa_sort_128(ctx.ref()), ctx)


FloatQuadruple = Float128


def get_default_fp_sort(ctx=None):
    """Return the default floating-point sort for `ctx` (defaults to `Float64`)."""
    ctx = _get_ctx(ctx)
    dims = getattr(ctx, "_default_fp_sort_dims", None)
    if dims is None:
        return FloatDouble(ctx)
    return FPSort(dims[0], dims[1], ctx)


def set_default_fp_sort(ebits, sbits=None, ctx=None):
    """Set the default floating-point sort for `ctx`.

    Supports both `set_default_fp_sort(ebits, sbits, ctx=None)` (Z3 signature)
    and `set_default_fp_sort(fpsort)`.
    """
    if is_fp_sort(ebits) and sbits is None:
        _hx_assert(ctx is None or ctx == ebits.ctx, "Context mismatch")
        ebits.ctx._default_fp_sort_dims = (ebits.ebits(), ebits.sbits())
        return
    ctx = _get_ctx(ctx)
    _hx_assert(_is_int(ebits) and ebits >= 2, "Exponent bit-width must be an integer >= 2")
    _hx_assert(_is_int(sbits) and sbits >= 2, "Significand bit-width must be an integer >= 2")
    ctx._default_fp_sort_dims = (int(ebits), int(sbits))


class FPRef(ExprRef):
    """IEEE-754 floating-point expressions."""

    def sort(self):
        return FPSortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def ebits(self) -> int:
        return self.sort().ebits()

    def sbits(self) -> int:
        return self.sort().sbits()

    def as_string(self) -> str:
        return Helix_ast_to_string(self.ctx_ref(), self.as_ast())

    def __le__(self, other):
        return fpLEQ(self, other)

    def __lt__(self, other):
        return fpLT(self, other)

    def __ge__(self, other):
        return fpGEQ(self, other)

    def __gt__(self, other):
        return fpGT(self, other)

    def __pos__(self):
        return self

    def __neg__(self):
        return fpNeg(self)

    def __abs__(self):
        return fpAbs(self)

    def __add__(self, other):
        a, b = _coerce_exprs(self, other)
        return fpAdd(get_default_rounding_mode(self.ctx), a, b)

    def __radd__(self, other):
        a, b = _coerce_exprs(other, self)
        return fpAdd(get_default_rounding_mode(self.ctx), a, b)

    def __sub__(self, other):
        a, b = _coerce_exprs(self, other)
        return fpSub(get_default_rounding_mode(self.ctx), a, b)

    def __rsub__(self, other):
        a, b = _coerce_exprs(other, self)
        return fpSub(get_default_rounding_mode(self.ctx), a, b)

    def __mul__(self, other):
        a, b = _coerce_exprs(self, other)
        return fpMul(get_default_rounding_mode(self.ctx), a, b)

    def __rmul__(self, other):
        a, b = _coerce_exprs(other, self)
        return fpMul(get_default_rounding_mode(self.ctx), a, b)

    def __truediv__(self, other):
        a, b = _coerce_exprs(self, other)
        return fpDiv(get_default_rounding_mode(self.ctx), a, b)

    def __rtruediv__(self, other):
        a, b = _coerce_exprs(other, self)
        return fpDiv(get_default_rounding_mode(self.ctx), a, b)

    def __mod__(self, other):
        a, b = _coerce_exprs(self, other)
        return fpRem(a, b)

    def __rmod__(self, other):
        a, b = _coerce_exprs(other, self)
        return fpRem(a, b)


class FPNumRef(FPRef):
    """Concrete floating-point numeral."""

    def isNaN(self) -> bool:
        return bool(Helix_fpa_is_numeral_nan(self.ctx_ref(), self.as_ast()))

    def isInf(self) -> bool:
        return bool(Helix_fpa_is_numeral_inf(self.ctx_ref(), self.as_ast()))

    def isZero(self) -> bool:
        return bool(Helix_fpa_is_numeral_zero(self.ctx_ref(), self.as_ast()))

    def isNormal(self) -> bool:
        return bool(Helix_fpa_is_numeral_normal(self.ctx_ref(), self.as_ast()))

    def isSubnormal(self) -> bool:
        return bool(Helix_fpa_is_numeral_subnormal(self.ctx_ref(), self.as_ast()))

    def isPositive(self) -> bool:
        return bool(Helix_fpa_is_numeral_positive(self.ctx_ref(), self.as_ast()))

    def isNegative(self) -> bool:
        return bool(Helix_fpa_is_numeral_negative(self.ctx_ref(), self.as_ast()))

    def sign(self) -> bool:
        s = ctypes.c_int(0)
        if not Helix_fpa_get_numeral_sign(self.ctx_ref(), self.as_ast(), ctypes.byref(s)):
            raise HelixException("error retrieving the sign of a floating-point numeral")
        return s.value != 0

    def sign_as_bv(self):
        return BitVecNumRef(Helix_fpa_get_numeral_sign_bv(self.ctx_ref(), self.as_ast()), self.ctx)

    def significand(self) -> str:
        return Helix_fpa_get_numeral_significand_string(self.ctx_ref(), self.as_ast())

    def significand_string(self) -> str:
        return self.significand()

    def significand_as_long(self) -> int:
        val = ctypes.c_uint64(0)
        if not Helix_fpa_get_numeral_significand_uint64(self.ctx_ref(), self.as_ast(), ctypes.byref(val)):
            raise HelixException("error retrieving the significand of a floating-point numeral")
        return int(val.value)

    def significand_as_bv(self):
        return BitVecNumRef(Helix_fpa_get_numeral_significand_bv(self.ctx_ref(), self.as_ast()), self.ctx)

    def exponent(self, biased=True) -> str:
        return Helix_fpa_get_numeral_exponent_string(self.ctx_ref(), self.as_ast(), bool(biased))

    def exponent_string(self, biased=True) -> str:
        return self.exponent(biased=biased)

    def exponent_as_long(self, biased=True) -> int:
        val = ctypes.c_int64(0)
        if not Helix_fpa_get_numeral_exponent_int64(self.ctx_ref(), self.as_ast(), ctypes.byref(val), bool(biased)):
            raise HelixException("error retrieving the exponent of a floating-point numeral")
        return int(val.value)

    def exponent_as_bv(self, biased=True):
        return BitVecNumRef(Helix_fpa_get_numeral_exponent_bv(self.ctx_ref(), self.as_ast(), bool(biased)), self.ctx)

    def as_ieee_bv(self):
        return BitVecNumRef(Helix_fpa_get_numeral_ieee_bv(self.ctx_ref(), self.as_ast()), self.ctx)

    def as_double(self) -> float:
        return float(Helix_get_numeral_double(self.ctx_ref(), self.as_ast()))

    def as_string(self) -> str:
        return Helix_get_numeral_string(self.ctx_ref(), self.as_ast())

    def py_value(self) -> float:
        return self.as_double()


def is_fp(a) -> bool:
    """Return True if `a` is a floating-point expression."""
    return isinstance(a, FPRef)


def is_fp_value(a) -> bool:
    """Return True if `a` is a concrete floating-point numeral."""
    return is_fp(a) and _is_numeral(a.ctx, a.as_ast())


def FP(name, fpsort, ctx=None):
    """Create a floating-point constant named `name` with sort `fpsort`."""
    _hx_assert(is_fp_sort(fpsort), "FloatingPoint sort expected")
    ctx = fpsort.ctx if ctx is None else ctx
    _hx_assert(ctx == fpsort.ctx, "Context mismatch")
    return FPRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), fpsort.ast), ctx)


def FPs(names, fpsort, ctx=None):
    """Create a list of floating-point constants."""
    _hx_assert(is_fp_sort(fpsort), "FloatingPoint sort expected")
    ctx = fpsort.ctx if ctx is None else ctx
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [FP(name, fpsort, ctx) for name in names]


def FPVector(prefix, sz, fpsort, ctx=None):
    """Create `[FP(f'{prefix}__{i}', fpsort) for i in range(sz)]`."""
    _hx_assert(is_fp_sort(fpsort), "FloatingPoint sort expected")
    ctx = fpsort.ctx if ctx is None else ctx
    return [FP(f"{prefix}__{i}", fpsort, ctx) for i in range(sz)]


def FPVal(sig, exp=None, fpsort=None, ctx=None):
    """Create a concrete floating-point numeral.

    Supports:
      - `FPVal(1.5, Float32())` / `FPVal(-0.0, Float64())`
      - `FPVal(20, Float32())` / `FPVal("1.25", Float32())` / `FPVal(Fraction(1, 3), Float32())`
      - `FPVal(sig, exp, Float32())` representing `sig * 2**exp`
    """
    if is_fp_sort(exp):
        fpsort = exp
        exp = None
    if fpsort is not None:
        _hx_assert(is_fp_sort(fpsort), "FloatingPoint sort expected")
        ctx = fpsort.ctx if ctx is None else ctx
        _hx_assert(ctx == fpsort.ctx, "Context mismatch")
    else:
        ctx = _get_ctx(ctx)
        fpsort = get_default_fp_sort(ctx)

    if exp is not None:
        _hx_assert(_is_int(exp), "Integer binary exponent expected")
        if isinstance(sig, float):
            if math.isnan(sig):
                return fpNaN(fpsort)
            if math.isinf(sig):
                return fpMinusInfinity(fpsort) if sig < 0 else fpPlusInfinity(fpsort)
            if sig == 0.0:
                return fpMinusZero(fpsort) if math.copysign(1.0, sig) < 0 else fpPlusZero(fpsort)
            sig = Fraction(sig)
        if isinstance(sig, Fraction):
            s_str = f"{sig.numerator}/{sig.denominator}p{exp}"
        else:
            s_str = f"{sig}p{exp}"
        return FPNumRef(Helix_mk_numeral(ctx.ref(), s_str, fpsort.ast), ctx)

    if isinstance(sig, float):
        return FPNumRef(Helix_mk_fpa_numeral_double(ctx.ref(), sig, fpsort.ast), ctx)
    if _is_int(sig):
        return FPNumRef(Helix_mk_numeral(ctx.ref(), str(sig), fpsort.ast), ctx)
    if isinstance(sig, Fraction):
        return FPNumRef(Helix_mk_numeral(ctx.ref(), f"{sig.numerator}/{sig.denominator}", fpsort.ast), ctx)
    if isinstance(sig, str):
        return FPNumRef(Helix_mk_numeral(ctx.ref(), sig, fpsort.ast), ctx)
    raise HelixException(f"Cannot convert {type(sig).__name__} to FloatingPoint numeral")


def fpNaN(s):
    """Create canonical quiet NaN of sort `s`."""
    _hx_assert(is_fp_sort(s), "FloatingPoint sort expected")
    return FPNumRef(Helix_mk_fpa_nan(s.ctx_ref(), s.ast), s.ctx)


def fpInfinity(s, negative):
    """Create positive (`negative=False`) or negative (`negative=True`) infinity of sort `s`."""
    _hx_assert(is_fp_sort(s), "FloatingPoint sort expected")
    _hx_assert(isinstance(negative, bool), "expected Boolean flag")
    return FPNumRef(Helix_mk_fpa_inf(s.ctx_ref(), s.ast, negative), s.ctx)


def fpPlusInfinity(s):
    """Create positive infinity `+oo` of sort `s`."""
    return fpInfinity(s, False)


def fpMinusInfinity(s):
    """Create negative infinity `-oo` of sort `s`."""
    return fpInfinity(s, True)


def fpZero(s, negative):
    """Create positive (`negative=False`) or negative (`negative=True`) zero of sort `s`."""
    _hx_assert(is_fp_sort(s), "FloatingPoint sort expected")
    _hx_assert(isinstance(negative, bool), "expected Boolean flag")
    return FPNumRef(Helix_mk_fpa_zero(s.ctx_ref(), s.ast, negative), s.ctx)


def fpPlusZero(s):
    """Create positive zero `+zero` of sort `s`."""
    return fpZero(s, False)


def fpMinusZero(s):
    """Create negative zero `-zero` of sort `s`."""
    return fpZero(s, True)


def fpFP(sgn, exp, sig):
    """Construct floating-point expression `(fp sgn exp sig)` from bit-vectors."""
    _hx_assert(is_bv(sgn) and is_bv(exp) and is_bv(sig), "BitVec expressions expected for fpFP")
    _hx_assert(sgn.ctx == exp.ctx and sgn.ctx == sig.ctx, "Context mismatch")
    return _to_expr_ref(Helix_mk_fpa_fp(sgn.ctx_ref(), sgn.as_ast(), exp.as_ast(), sig.as_ast()), sgn.ctx)


def fpAbs(a):
    """Floating-point absolute value `(fp.abs a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return FPRef(Helix_mk_fpa_abs(a.ctx_ref(), a.as_ast()), a.ctx)


def fpNeg(a):
    """Floating-point negation `(fp.neg a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return FPRef(Helix_mk_fpa_neg(a.ctx_ref(), a.as_ast()), a.ctx)


def fpAdd(rm, a, b):
    """Floating-point addition `(fp.add rm a b)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    a, b = _coerce_exprs(a, b, rm.ctx)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_add(rm.ctx_ref(), rm.as_ast(), a.as_ast(), b.as_ast()), rm.ctx)


def fpSub(rm, a, b):
    """Floating-point subtraction `(fp.sub rm a b)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    a, b = _coerce_exprs(a, b, rm.ctx)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_sub(rm.ctx_ref(), rm.as_ast(), a.as_ast(), b.as_ast()), rm.ctx)


def fpMul(rm, a, b):
    """Floating-point multiplication `(fp.mul rm a b)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    a, b = _coerce_exprs(a, b, rm.ctx)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_mul(rm.ctx_ref(), rm.as_ast(), a.as_ast(), b.as_ast()), rm.ctx)


def fpDiv(rm, a, b):
    """Floating-point division `(fp.div rm a b)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    a, b = _coerce_exprs(a, b, rm.ctx)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_div(rm.ctx_ref(), rm.as_ast(), a.as_ast(), b.as_ast()), rm.ctx)


def fpFMA(rm, a, b, c):
    """Floating-point fused multiply-add `(fp.fma rm a b c)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    a, b, c = _coerce_expr_list([a, b, c], rm.ctx)
    _hx_assert(is_fp(a) and is_fp(b) and is_fp(c), "FloatingPoint expressions expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_fma(rm.ctx_ref(), rm.as_ast(), a.as_ast(), b.as_ast(), c.as_ast()), rm.ctx)


def fpSqrt(rm, a):
    """Floating-point square root `(fp.sqrt rm a)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_sqrt(rm.ctx_ref(), rm.as_ast(), a.as_ast()), rm.ctx)


def fpRem(a, b):
    """Floating-point IEEE remainder `(fp.rem a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return FPRef(Helix_mk_fpa_rem(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpRoundToIntegral(rm, a):
    """Floating-point round to integral `(fp.roundToIntegral rm a)`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    _hx_assert(rm.ctx == a.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_round_to_integral(rm.ctx_ref(), rm.as_ast(), a.as_ast()), rm.ctx)


def fpMin(a, b):
    """Floating-point minimum `(fp.min a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return FPRef(Helix_mk_fpa_min(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpMax(a, b):
    """Floating-point maximum `(fp.max a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return FPRef(Helix_mk_fpa_max(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpLEQ(a, b):
    """IEEE-754 floating-point less-than-or-equal `(fp.leq a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return BoolRef(Helix_mk_fpa_leq(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpLT(a, b):
    """IEEE-754 floating-point less-than `(fp.lt a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return BoolRef(Helix_mk_fpa_lt(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpGEQ(a, b):
    """IEEE-754 floating-point greater-than-or-equal `(fp.geq a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return BoolRef(Helix_mk_fpa_geq(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpGT(a, b):
    """IEEE-754 floating-point greater-than `(fp.gt a b)`."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return BoolRef(Helix_mk_fpa_gt(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpEQ(a, b):
    """IEEE-754 floating-point equality `(fp.eq a b)` (`+0 == -0`, `NaN != NaN`)."""
    a, b = _coerce_exprs(a, b)
    _hx_assert(is_fp(a) and is_fp(b), "FloatingPoint expressions expected")
    return BoolRef(Helix_mk_fpa_eq(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def fpNEQ(a, b):
    """Negation of IEEE-754 floating-point equality `(not (fp.eq a b))`."""
    return Not(fpEQ(a, b))


def fpIsNormal(a):
    """Floating-point classification `(fp.isNormal a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_normal(a.ctx_ref(), a.as_ast()), a.ctx)


def fpIsSubnormal(a):
    """Floating-point classification `(fp.isSubnormal a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_subnormal(a.ctx_ref(), a.as_ast()), a.ctx)


def fpIsZero(a):
    """Floating-point classification `(fp.isZero a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_zero(a.ctx_ref(), a.as_ast()), a.ctx)


def fpIsInf(a):
    """Floating-point classification `(fp.isInfinite a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_infinite(a.ctx_ref(), a.as_ast()), a.ctx)


fpIsInfinite = fpIsInf


def fpIsNaN(a):
    """Floating-point classification `(fp.isNaN a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_nan(a.ctx_ref(), a.as_ast()), a.ctx)


def fpIsNegative(a):
    """Floating-point classification `(fp.isNegative a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_negative(a.ctx_ref(), a.as_ast()), a.ctx)


def fpIsPositive(a):
    """Floating-point classification `(fp.isPositive a)`."""
    _hx_assert(is_fp(a), "FloatingPoint expression expected")
    return BoolRef(Helix_mk_fpa_is_positive(a.ctx_ref(), a.as_ast()), a.ctx)


def fpBVToFP(bv, s, ctx=None):
    """Reinterpret IEEE-754 bit-vector `bv` as floating-point sort `s`."""
    _hx_assert(is_bv(bv), "BitVec expression expected")
    _hx_assert(is_fp_sort(s), "FloatingPoint sort expected")
    ctx = s.ctx if ctx is None else ctx
    _hx_assert(ctx == bv.ctx and ctx == s.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_to_fp_bv(ctx.ref(), bv.as_ast(), s.ast), ctx)


def fpFPToFP(rm, v, sort, ctx=None):
    """Convert floating-point expression `v` to floating-point sort `sort` under rounding mode `rm`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_fp(v), "FloatingPoint expression expected")
    _hx_assert(is_fp_sort(sort), "FloatingPoint sort expected")
    ctx = sort.ctx if ctx is None else ctx
    _hx_assert(ctx == rm.ctx and ctx == v.ctx and ctx == sort.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_to_fp_float(ctx.ref(), rm.as_ast(), v.as_ast(), sort.ast), ctx)


def fpRealToFP(rm, v, sort, ctx=None):
    """Convert Real/Int expression (or Python number) `v` to FP sort `sort` under rounding mode `rm`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_fp_sort(sort), "FloatingPoint sort expected")
    ctx = sort.ctx if ctx is None else ctx
    _hx_assert(ctx == rm.ctx and ctx == sort.ctx, "Context mismatch")
    if not is_expr(v):
        v = RealVal(v, ctx)
    _hx_assert(ctx == v.ctx, "Context mismatch")
    _hx_assert(is_real(v) or is_int(v), "Real or Int expression expected")
    return FPRef(Helix_mk_fpa_to_fp_real(ctx.ref(), rm.as_ast(), v.as_ast(), sort.ast), ctx)


def fpSignedToFP(rm, v, sort, ctx=None):
    """Convert signed bit-vector `v` to floating-point sort `sort` under rounding mode `rm`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_bv(v), "BitVec expression expected")
    _hx_assert(is_fp_sort(sort), "FloatingPoint sort expected")
    ctx = sort.ctx if ctx is None else ctx
    _hx_assert(ctx == rm.ctx and ctx == v.ctx and ctx == sort.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_to_fp_signed(ctx.ref(), rm.as_ast(), v.as_ast(), sort.ast), ctx)


def fpUnsignedToFP(rm, v, sort, ctx=None):
    """Convert unsigned bit-vector `v` to floating-point sort `sort` under rounding mode `rm`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_bv(v), "BitVec expression expected")
    _hx_assert(is_fp_sort(sort), "FloatingPoint sort expected")
    ctx = sort.ctx if ctx is None else ctx
    _hx_assert(ctx == rm.ctx and ctx == v.ctx and ctx == sort.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_to_fp_unsigned(ctx.ref(), rm.as_ast(), v.as_ast(), sort.ast), ctx)


def fpToFP(a1, a2=None, a3=None, ctx=None):
    """Convert to floating-point sort.

    Supported signatures (matching Z3):
      - `fpToFP(bv, fpsort)`: reinterpret IEEE-754 bit-vector as FP
      - `fpToFP(rm, fp_expr, fpsort)`: convert between FP formats
      - `fpToFP(rm, real_expr, fpsort)`: convert Real (or Python int/float/Fraction) to FP
      - `fpToFP(rm, signed_bv, fpsort)`: convert signed BitVec to FP
    """
    if is_bv(a1) and is_fp_sort(a2) and a3 is None:
        return fpBVToFP(a1, a2, ctx=ctx)
    _hx_assert(is_fprm(a1) and is_fp_sort(a3), "Invalid arguments to fpToFP")
    ctx = a1.ctx if ctx is None else ctx
    _hx_assert(ctx == a1.ctx and ctx == a3.ctx, "Context mismatch")
    if not is_expr(a2):
        a2 = RealVal(a2, ctx)
    _hx_assert(ctx == a2.ctx, "Context mismatch")
    if is_fp(a2):
        return FPRef(Helix_mk_fpa_to_fp_float(ctx.ref(), a1.as_ast(), a2.as_ast(), a3.ast), ctx)
    if is_bv(a2):
        return FPRef(Helix_mk_fpa_to_fp_signed(ctx.ref(), a1.as_ast(), a2.as_ast(), a3.ast), ctx)
    if is_real(a2) or is_int(a2):
        return FPRef(Helix_mk_fpa_to_fp_real(ctx.ref(), a1.as_ast(), a2.as_ast(), a3.ast), ctx)
    raise HelixException("Unsupported operand sort for fpToFP")


def fpToFPUnsigned(rm, bv, s, ctx=None):
    """Convert unsigned bit-vector `bv` to floating-point sort `s` under rounding mode `rm`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_bv(bv), "BitVec expression expected")
    _hx_assert(is_fp_sort(s), "FloatingPoint sort expected")
    ctx = s.ctx if ctx is None else ctx
    _hx_assert(ctx == rm.ctx and ctx == bv.ctx and ctx == s.ctx, "Context mismatch")
    return FPRef(Helix_mk_fpa_to_fp_unsigned(ctx.ref(), rm.as_ast(), bv.as_ast(), s.ast), ctx)


def fpToUBV(rm, fp_expr, s):
    """Convert floating-point expression to unsigned bit-vector of width/sort `s`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_fp(fp_expr), "FloatingPoint expression expected")
    _hx_assert(rm.ctx == fp_expr.ctx, "Context mismatch")
    if is_bv_sort(s):
        _hx_assert(s.ctx == rm.ctx, "Context mismatch")
        sz = s.size()
    else:
        _hx_assert(_is_int(s) and s > 0, "BitVecSort or positive bit-width expected")
        sz = s
    return BitVecRef(Helix_mk_fpa_to_ubv(rm.ctx_ref(), rm.as_ast(), fp_expr.as_ast(), sz), rm.ctx)


def fpToSBV(rm, fp_expr, s):
    """Convert floating-point expression to signed bit-vector of width/sort `s`."""
    _hx_assert(is_fprm(rm), "RoundingMode expression expected")
    _hx_assert(is_fp(fp_expr), "FloatingPoint expression expected")
    _hx_assert(rm.ctx == fp_expr.ctx, "Context mismatch")
    if is_bv_sort(s):
        _hx_assert(s.ctx == rm.ctx, "Context mismatch")
        sz = s.size()
    else:
        _hx_assert(_is_int(s) and s > 0, "BitVecSort or positive bit-width expected")
        sz = s
    return BitVecRef(Helix_mk_fpa_to_sbv(rm.ctx_ref(), rm.as_ast(), fp_expr.as_ast(), sz), rm.ctx)


def fpToReal(fp_expr):
    """Convert floating-point expression to Real `(fp.to_real a)`."""
    _hx_assert(is_fp(fp_expr), "FloatingPoint expression expected")
    return ArithRef(Helix_mk_fpa_to_real(fp_expr.ctx_ref(), fp_expr.as_ast()), fp_expr.ctx)


# =========================================================================
# Finite Fields
# =========================================================================


class FiniteFieldSortRef(SortRef):
    """Prime finite-field sort `(_ FiniteField p)`."""

    def size(self) -> int:
        return int(self.size_string())

    def size_string(self) -> str:
        return Helix_get_finite_field_sort_size(self.ctx_ref(), self.ast)

    def subsort(self, other) -> bool:
        return False

    def cast(self, val):
        if is_expr(val):
            _hx_assert(self.ctx == val.ctx, "Context mismatch")
            _hx_assert(
                self.eq(val.sort()),
                f"FiniteField sort mismatch: expected {self}, got {val.sort()}",
            )
            return val
        if _is_int(val) or isinstance(val, str):
            return FiniteFieldVal(val, self)
        raise HelixException(f"Cannot cast {type(val).__name__} to {self}")


def is_ff_sort(s) -> bool:
    """Return True if `s` is a Helix finite-field sort."""
    return isinstance(s, FiniteFieldSortRef)


class FiniteFieldRef(ExprRef):
    """Finite-field expressions over `(_ FiniteField p)`."""

    def sort(self):
        return FiniteFieldSortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def size(self) -> int:
        return self.sort().size()

    def __add__(self, other):
        a, b = _coerce_exprs(self, other)
        _args, sz = _to_ast_array((a, b))
        return FiniteFieldRef(Helix_mk_ff_add(self.ctx_ref(), sz, _args), self.ctx)

    def __radd__(self, other):
        a, b = _coerce_exprs(self, other)
        _args, sz = _to_ast_array((b, a))
        return FiniteFieldRef(Helix_mk_ff_add(self.ctx_ref(), sz, _args), self.ctx)

    def __sub__(self, other):
        a, b = _coerce_exprs(self, other)
        _args, sz = _to_ast_array((a, b))
        return FiniteFieldRef(Helix_mk_ff_sub(self.ctx_ref(), sz, _args), self.ctx)

    def __rsub__(self, other):
        a, b = _coerce_exprs(self, other)
        _args, sz = _to_ast_array((b, a))
        return FiniteFieldRef(Helix_mk_ff_sub(self.ctx_ref(), sz, _args), self.ctx)

    def __mul__(self, other):
        a, b = _coerce_exprs(self, other)
        _args, sz = _to_ast_array((a, b))
        return FiniteFieldRef(Helix_mk_ff_mul(self.ctx_ref(), sz, _args), self.ctx)

    def __rmul__(self, other):
        a, b = _coerce_exprs(self, other)
        _args, sz = _to_ast_array((b, a))
        return FiniteFieldRef(Helix_mk_ff_mul(self.ctx_ref(), sz, _args), self.ctx)

    def __pos__(self):
        return self

    def __neg__(self):
        return FiniteFieldRef(Helix_mk_ff_neg(self.ctx_ref(), self.as_ast()), self.ctx)

    def __pow__(self, exponent):
        if not _is_int(exponent) or exponent < 0:
            raise HelixException("FiniteField exponent must be a non-negative integer")
        if exponent == 0:
            return FiniteFieldVal(1, self.sort())
        if exponent == 1:
            return self
        res = None
        base = self
        e = int(exponent)
        while e > 0:
            if e & 1:
                res = base if res is None else (res * base)
            e >>= 1
            if e > 0:
                base = base * base
        return res


class FiniteFieldNumRef(FiniteFieldRef):
    """Concrete finite-field numeral."""

    def as_long(self) -> int:
        return int(self.as_string())

    def as_string(self) -> str:
        return Helix_get_numeral_string(self.ctx_ref(), self.as_ast())

    def py_value(self) -> int:
        return self.as_long()


def is_ff(a) -> bool:
    """Return True if `a` is a Helix finite-field expression."""
    return isinstance(a, FiniteFieldRef)


def is_ff_value(a) -> bool:
    """Return True if `a` is a concrete finite-field numeral."""
    return is_ff(a) and _is_numeral(a.ctx, a.as_ast())


def FiniteFieldSort(size, ctx=None):
    """Return a prime finite-field sort `(_ FiniteField size)`."""
    ctx = _get_ctx(ctx)
    if _is_int(size):
        _hx_assert(size >= 2, "FiniteField order must be a prime >= 2")
        size_str = str(size)
    elif isinstance(size, str):
        size_str = size
    else:
        raise HelixException("Prime integer or decimal string expected for FiniteFieldSort")
    return FiniteFieldSortRef(Helix_mk_finite_field_sort(ctx.ref(), size_str), ctx)


def FiniteFieldVal(val, ff, ctx=None):
    """Create a concrete finite-field value in sort/order `ff`."""
    if is_ff_sort(ff):
        ctx = ff.ctx
        s = ff
    else:
        ctx = _get_ctx(ctx)
        s = FiniteFieldSort(ff, ctx)
    if isinstance(val, bool):
        val = 1 if val else 0
    return FiniteFieldNumRef(Helix_mk_ff_numeral(ctx.ref(), str(val), s.ast), ctx)


def FiniteField(name, ff, ctx=None):
    """Create a finite-field constant named `name` with sort/order `ff`."""
    if is_ff_sort(ff):
        ctx = ff.ctx
        s = ff
    else:
        ctx = _get_ctx(ctx)
        s = FiniteFieldSort(ff, ctx)
    return FiniteFieldRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), s.ast), ctx)


def FiniteFields(names, ff, ctx=None):
    """Create a list of finite-field constants."""
    if is_ff_sort(ff):
        ctx = ff.ctx
    else:
        ctx = _get_ctx(ctx)
    if isinstance(names, str):
        names = [n for n in names.split(" ") if n]
    return [FiniteField(name, ff, ctx) for name in names]


def FiniteFieldVector(prefix, sz, ff, ctx=None):
    """Create `[FiniteField(f'{prefix}__{i}', ff) for i in range(sz)]`."""
    if is_ff_sort(ff):
        ctx = ff.ctx
    else:
        ctx = _get_ctx(ctx)
    return [FiniteField(f"{prefix}__{i}", ff, ctx) for i in range(sz)]


def FFNeg(a):
    """Create finite-field negation `(ff.neg a)`."""
    _hx_assert(is_ff(a), "Helix finite-field expression expected")
    return FiniteFieldRef(Helix_mk_ff_neg(a.ctx_ref(), a.as_ast()), a.ctx)


def FFAdd(*args):
    """Create finite-field sum `(ff.add a_1 ... a_n)`."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one finite-field argument expected")
    ctx = _ctx_from_ast_arg_list(args)
    _hx_assert(ctx is not None, "At least one Helix finite-field expression expected")
    args = _coerce_expr_list(args, ctx)
    _hx_assert(all(is_ff(a) for a in args), "Helix finite-field expressions expected")
    _args, sz = _to_ast_array(args)
    return FiniteFieldRef(Helix_mk_ff_add(ctx.ref(), sz, _args), ctx)


def FFSub(*args):
    """Create finite-field subtraction `(ff.sub a_1 ... a_n)`."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one finite-field argument expected")
    ctx = _ctx_from_ast_arg_list(args)
    _hx_assert(ctx is not None, "At least one Helix finite-field expression expected")
    args = _coerce_expr_list(args, ctx)
    _hx_assert(all(is_ff(a) for a in args), "Helix finite-field expressions expected")
    _args, sz = _to_ast_array(args)
    return FiniteFieldRef(Helix_mk_ff_sub(ctx.ref(), sz, _args), ctx)


def FFMul(*args):
    """Create finite-field product `(ff.mul a_1 ... a_n)`."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one finite-field argument expected")
    ctx = _ctx_from_ast_arg_list(args)
    _hx_assert(ctx is not None, "At least one Helix finite-field expression expected")
    args = _coerce_expr_list(args, ctx)
    _hx_assert(all(is_ff(a) for a in args), "Helix finite-field expressions expected")
    _args, sz = _to_ast_array(args)
    return FiniteFieldRef(Helix_mk_ff_mul(ctx.ref(), sz, _args), ctx)


def FFBitsum(*args):
    """Create finite-field bit-weighted sum `(ff.bitsum b_0 ... b_{n-1})`."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one finite-field argument expected")
    ctx = _ctx_from_ast_arg_list(args)
    _hx_assert(ctx is not None, "At least one Helix finite-field expression expected")
    args = _coerce_expr_list(args, ctx)
    _hx_assert(all(is_ff(a) for a in args), "Helix finite-field expressions expected")
    _args, sz = _to_ast_array(args)
    return FiniteFieldRef(Helix_mk_ff_bitsum(ctx.ref(), sz, _args), ctx)


# =========================================================================
# Arrays & Sets
# =========================================================================


class ArraySortRef(SortRef):
    """Array sort `(Array domain range)`."""

    def domain(self):
        return _to_sort_ref(Helix_get_array_sort_domain(self.ctx_ref(), self.ast), self.ctx)

    def domain_n(self, i):
        s = self
        for _ in range(i):
            r = s.range()
            _hx_assert(isinstance(r, ArraySortRef), "Array sort does not have that many dimensions")
            s = r
        return s.domain()

    def range(self):
        return _to_sort_ref(Helix_get_array_sort_range(self.ctx_ref(), self.ast), self.ctx)


class ArrayRef(ExprRef):
    """Array expressions."""

    def sort(self):
        return ArraySortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def domain(self):
        return self.sort().domain()

    def domain_n(self, i):
        return self.sort().domain_n(i)

    def range(self):
        return self.sort().range()

    def __getitem__(self, arg):
        return _array_select(self, arg)


def _array_select(ar, arg):
    if isinstance(arg, tuple):
        res = ar
        for idx in arg:
            res = _array_select(res, idx)
        return res
    idx = ar.sort().domain().cast(arg)
    return _to_expr_ref(Helix_mk_select(ar.ctx_ref(), ar.as_ast(), idx.as_ast()), ar.ctx)


def is_array_sort(a) -> bool:
    if isinstance(a, SortRef):
        return a.kind() == HELIX_ARRAY_SORT
    if isinstance(a, ExprRef):
        return a.sort_kind() == HELIX_ARRAY_SORT
    return False


def is_array(a) -> bool:
    return isinstance(a, ArrayRef) or (isinstance(a, QuantifierRef) and a.is_lambda())


def is_const_array(a) -> bool:
    return is_app_of(a, HELIX_OP_CONST_ARRAY)


def is_K(a) -> bool:
    return is_const_array(a)


def is_select(a) -> bool:
    return is_app_of(a, HELIX_OP_SELECT)


def is_store(a) -> bool:
    return is_app_of(a, HELIX_OP_STORE)


def is_as_array(n) -> bool:
    """Return True if `n` is a lambda of the form `Lambda([x0..xk], f(x0..xk))`."""
    if not (isinstance(n, QuantifierRef) and n.is_lambda()):
        return False
    nv = n.num_vars()
    body = n.body()
    if not is_app(body) or body.num_args() != nv:
        return False
    for i in range(nv):
        arg = body.arg(i)
        if not is_var(arg):
            return False
        if arg.sexpr() == n.var_name(i):
            continue
        try:
            if get_var_index(arg) == (nv - 1 - i):
                continue
        except HelixException:
            pass
        return False
    return True


def get_as_array_func(n):
    """Return the underlying FuncDeclRef of an `AsArray` expression."""
    _hx_assert(is_as_array(n), "as-array expression expected")
    return n.body().decl()


def ArraySort(*sig):
    """Create an Array sort `(Array D1 ... Dn R)` (curried for n > 1)."""
    sig = _get_args(sig)
    _hx_assert(len(sig) >= 2, "At least two sorts expected for ArraySort")
    for s in sig:
        _hx_assert(is_sort(s), "Helix sort expected")
        _hx_assert(s.ctx == sig[0].ctx, "Context mismatch")
    ctx = sig[0].ctx
    res = sig[-1]
    for dom in reversed(sig[:-1]):
        res = ArraySortRef(Helix_mk_array_sort(ctx.ref(), dom.ast, res.ast), ctx)
    return res


def Array(name, *sorts):
    """Create an array constant named `name` with the given domain and range sorts."""
    s = ArraySort(*sorts)
    ctx = s.ctx
    return ArrayRef(Helix_mk_const(ctx.ref(), to_symbol(name, ctx), s.ast), ctx)


def Update(a, *args):
    """Create an array store expression `Store(a, idx..., val)`."""
    _hx_assert(is_array_sort(a), "First argument must be a Helix array expression")
    args = _get_args(args)
    _hx_assert(len(args) >= 2, "Array store requires index and value arguments")
    ctx = a.ctx
    if len(args) == 2:
        i = a.sort().domain().cast(args[0])
        v = a.sort().range().cast(args[1])
        return _to_expr_ref(Helix_mk_store(ctx.ref(), a.as_ast(), i.as_ast(), v.as_ast()), ctx)
    # Multi-dimensional curried store: Store(a, i0, Store(a[i0], i1..., v))
    i0 = a.sort().domain().cast(args[0])
    inner = Update(_array_select(a, i0), *args[1:])
    return _to_expr_ref(Helix_mk_store(ctx.ref(), a.as_ast(), i0.as_ast(), inner.as_ast()), ctx)


def Store(a, *args):
    """Create an array store expression `Store(a, idx..., val)`."""
    return Update(a, *args)


def Select(a, *args):
    """Create an array select expression `Select(a, idx...)`."""
    args = _get_args(args)
    _hx_assert(is_array_sort(a), "First argument must be a Helix array expression")
    if len(args) == 1:
        return _array_select(a, args[0])
    return _array_select(a, tuple(args))


def Map(f, *args):
    """Pointwise map of function `f` over arrays `args` (via lambda encoding)."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one array expected")
    _hx_assert(is_func_decl(f), "First argument must be a FuncDeclRef")
    _hx_assert(all(is_array(a) for a in args), "Helix array expressions expected")
    _hx_assert(len(args) == f.arity(), "Number of array arguments must match function arity")
    dom = args[0].domain()
    x = FreshConst(dom, prefix="map_i")
    return Lambda([x], f(*[a[x] for a in args]))


def K(dom, v):
    """Create a constant array mapping every element of `dom` to `v`."""
    _hx_assert(is_sort(dom), "Helix sort expected")
    ctx = dom.ctx
    if not is_expr(v):
        v = _py2expr(v, ctx)
    return ArrayRef(Helix_mk_const_array(ctx.ref(), dom.ast, v.as_ast()), ctx)


def Ext(a, b):
    """Return extensionality witness index for arrays `a` and `b`."""
    _hx_assert(is_array_sort(a) and is_array_sort(b), "Helix array expressions expected")
    return _to_expr_ref(Helix_mk_array_ext(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def AsArray(f):
    """Create an array expression representing function `f`."""
    _hx_assert(isinstance(f, FuncDeclRef), "Helix function declaration expected")
    return _to_expr_ref(Helix_mk_as_array(f.ctx_ref(), f.ast), f.ctx)


def SetSort(s):
    """Return the set sort `(Array s Bool)`."""
    _hx_assert(is_sort(s), "Helix sort expected")
    return ArraySortRef(Helix_mk_set_sort(s.ctx_ref(), s.ast), s.ctx)


def EmptySet(s):
    """Return the empty set over element sort `s`."""
    _hx_assert(is_sort(s), "Helix sort expected")
    return ArrayRef(Helix_mk_empty_set(s.ctx_ref(), s.ast), s.ctx)


def FullSet(s):
    """Return the universal set over element sort `s`."""
    _hx_assert(is_sort(s), "Helix sort expected")
    return ArrayRef(Helix_mk_full_set(s.ctx_ref(), s.ast), s.ctx)


def SetUnion(*args):
    """Return the union of one or more sets."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one set expected")
    ctx = _ctx_from_ast_arg_list(args)
    _args, sz = _to_ast_array(args)
    return _to_expr_ref(Helix_mk_set_union(ctx.ref(), sz, _args), ctx)


def SetIntersect(*args):
    """Return the intersection of one or more sets."""
    args = _get_args(args)
    _hx_assert(len(args) > 0, "At least one set expected")
    ctx = _ctx_from_ast_arg_list(args)
    _args, sz = _to_ast_array(args)
    return _to_expr_ref(Helix_mk_set_intersect(ctx.ref(), sz, _args), ctx)


def SetAdd(s, e):
    """Return set `s` with element `e` inserted."""
    e = s.sort().domain().cast(e)
    return _to_expr_ref(Helix_mk_set_add(s.ctx_ref(), s.as_ast(), e.as_ast()), s.ctx)


def SetDel(s, e):
    """Return set `s` with element `e` removed."""
    e = s.sort().domain().cast(e)
    return _to_expr_ref(Helix_mk_set_del(s.ctx_ref(), s.as_ast(), e.as_ast()), s.ctx)


def SetComplement(s):
    """Return the complement of set `s`."""
    return _to_expr_ref(Helix_mk_set_complement(s.ctx_ref(), s.as_ast()), s.ctx)


def SetDifference(a, b):
    """Return the set difference `a \\ b`."""
    return _to_expr_ref(Helix_mk_set_difference(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


def IsMember(e, s):
    """Return Boolean membership predicate `e in s`."""
    e = s.sort().domain().cast(e)
    return BoolRef(Helix_mk_set_member(s.ctx_ref(), e.as_ast(), s.as_ast()), s.ctx)


def IsSubset(a, b):
    """Return Boolean subset predicate `a subseteq b`."""
    return BoolRef(Helix_mk_set_subset(a.ctx_ref(), a.as_ast(), b.as_ast()), a.ctx)


# =========================================================================
# Algebraic Datatypes
# =========================================================================


def _valid_accessor(acc):
    return (
        isinstance(acc, tuple)
        and len(acc) == 2
        and isinstance(acc[0], str)
        and (isinstance(acc[1], Datatype) or is_sort(acc[1]))
    )


class Datatype:
    """Builder for declaring algebraic datatypes (including mutually recursive ones)."""

    def __init__(self, name, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.name = name
        self.constructors = []

    def __deepcopy__(self, memo=None):
        r = Datatype(self.name, self.ctx)
        r.constructors = list(self.constructors)
        return r

    def declare_core(self, name, rec_name, *args):
        _hx_assert(isinstance(name, str) and name != "", "Non-empty constructor name expected")
        _hx_assert(isinstance(rec_name, str), "Recognizer name string expected")
        _hx_assert(all(_valid_accessor(a) for a in args), "Each accessor must be a (name, Sort|Datatype) pair")
        self.constructors.append((name, rec_name, args))

    def declare(self, name, *args):
        """Declare a constructor named `name` with accessor pairs `(field_name, sort)`."""
        return self.declare_core(name, "is-" + name, *args)

    def __repr__(self):
        return f"Datatype({self.name}, {self.constructors})"

    def create(self):
        """Finalize and register this datatype, returning a `DatatypeSortRef`."""
        return CreateDatatypes(self)[0]


class ScopedConstructor:
    """RAII helper for C Helix_constructor handles."""

    def __init__(self, c, ctx):
        self.c = c
        self.ctx = ctx

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.c is not None
            and Helix_del_constructor is not None
        ):
            Helix_del_constructor(self.ctx.ref(), self.c)
            self.c = None


class ScopedConstructorList:
    """RAII helper for C Helix_constructor_list handles."""

    def __init__(self, c, ctx):
        self.c = c
        self.ctx = ctx

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.c is not None
            and Helix_del_constructor_list is not None
        ):
            Helix_del_constructor_list(self.ctx.ref(), self.c)
            self.c = None


class DatatypeSortRef(SortRef):
    """Algebraic datatype sort."""

    def num_constructors(self) -> int:
        return int(Helix_get_datatype_sort_num_constructors(self.ctx_ref(), self.ast))

    def constructor(self, idx):
        _hx_assert(0 <= idx < self.num_constructors(), "Invalid constructor index")
        return FuncDeclRef(Helix_get_datatype_sort_constructor(self.ctx_ref(), self.ast, idx), self.ctx)

    def recognizer(self, idx):
        _hx_assert(0 <= idx < self.num_constructors(), "Invalid recognizer index")
        return FuncDeclRef(Helix_get_datatype_sort_recognizer(self.ctx_ref(), self.ast, idx), self.ctx)

    def accessor(self, i, j):
        _hx_assert(0 <= i < self.num_constructors(), "Invalid constructor index")
        _hx_assert(0 <= j < self.constructor(i).arity(), "Invalid accessor index")
        return FuncDeclRef(
            Helix_get_datatype_sort_constructor_accessor(self.ctx_ref(), self.ast, i, j),
            self.ctx,
        )


def is_datatype_sort(s) -> bool:
    return isinstance(s, DatatypeSortRef)


class DatatypeRef(ExprRef):
    """Algebraic datatype expression."""

    def sort(self):
        return DatatypeSortRef(Helix_get_sort(self.ctx_ref(), self.as_ast()), self.ctx)

    def update_field(self, field_accessor, new_value):
        """Return a new datatype expression with `field_accessor` updated to `new_value`."""
        _hx_assert(is_func_decl(field_accessor), "Helix function declaration expected")
        new_value = field_accessor.range().cast(new_value)
        return _to_expr_ref(
            Helix_datatype_update_field(self.ctx_ref(), field_accessor.ast, self.as_ast(), new_value.as_ast()),
            self.ctx,
        )


def _attach_datatype_attrs(dref):
    num_cs = dref.num_constructors()
    for j in range(num_cs):
        cref = dref.constructor(j)
        cname = cref.name()
        carity = cref.arity()
        setattr(dref, cname, cref() if carity == 0 else cref)
        setattr(dref, "is_" + cname, dref.recognizer(j))
        for k in range(carity):
            aref = dref.accessor(j, k)
            setattr(dref, aref.name(), aref)


def CreateDatatypes(*ds):
    """Create one or more (optionally mutually recursive) algebraic datatypes."""
    ds = list(_get_args(ds))
    _hx_assert(len(ds) > 0, "At least one Datatype must be specified")
    _hx_assert(all(isinstance(d, Datatype) for d in ds), "Datatype builders expected")
    ctx = ds[0].ctx
    _hx_assert(all(d.ctx == ctx for d in ds), "Context mismatch")
    _hx_assert(all(len(d.constructors) > 0 for d in ds), "Non-empty Datatypes expected")

    num = len(ds)
    names = (Symbol * num)()
    out = (Sort * num)()
    clists = (ConstructorList * num)()
    scoped = []
    for i, d in enumerate(ds):
        names[i] = to_symbol(d.name, ctx)
        num_cs = len(d.constructors)
        cs = (Constructor * num_cs)()
        for j, (cname_s, rname_s, fs) in enumerate(d.constructors):
            cname = to_symbol(cname_s, ctx)
            rname = to_symbol(rname_s, ctx)
            num_fs = len(fs)
            fnames = (Symbol * num_fs)()
            sorts = (Sort * num_fs)()
            refs = (ctypes.c_uint * num_fs)()
            for k, (fname, ftype) in enumerate(fs):
                fnames[k] = to_symbol(fname, ctx)
                if isinstance(ftype, Datatype):
                    _hx_assert(ds.count(ftype) == 1, "Referenced datatype must appear once in CreateDatatypes")
                    sorts[k] = None
                    refs[k] = ds.index(ftype)
                else:
                    _hx_assert(is_sort(ftype), "Helix sort expected")
                    sorts[k] = ftype.ast
                    refs[k] = 0
            cs[j] = Helix_mk_constructor(ctx.ref(), cname, rname, num_fs, fnames, sorts, refs)
            scoped.append(ScopedConstructor(cs[j], ctx))
        clists[i] = Helix_mk_constructor_list(ctx.ref(), num_cs, cs)
        scoped.append(ScopedConstructorList(clists[i], ctx))

    Helix_mk_datatypes(ctx.ref(), num, names, out, clists)
    result = []
    for i in range(num):
        dref = DatatypeSortRef(out[i], ctx)
        _attach_datatype_attrs(dref)
        result.append(dref)
    return tuple(result)


def TupleSort(name, sorts, ctx=None):
    """Create a named tuple sort, returning `(sort, mk_tuple, [proj_0, ...])`."""
    dt = Datatype(name, ctx)
    projects = [(f"project{i}", s) for i, s in enumerate(sorts)]
    dt.declare(name, *projects)
    dref = dt.create()
    return dref, dref.constructor(0), [dref.accessor(0, i) for i in range(len(sorts))]


def DisjointSum(name, sorts, ctx=None):
    """Create a tagged union sort, returning `(sort, [(inject_i, extract_i), ...])`."""
    dt = Datatype(name, ctx)
    for i, s in enumerate(sorts):
        dt.declare(f"inject{i}", (f"project{i}", s))
    dref = dt.create()
    return dref, [(dref.constructor(i), dref.accessor(i, 0)) for i in range(len(sorts))]


def EnumSort(name, values, ctx=None):
    """Create an enumeration sort, returning `(sort, [const_0, ...])`."""
    _hx_assert(isinstance(name, str), "Enumeration name string expected")
    _hx_assert(len(values) > 0 and all(isinstance(v, str) for v in values), "Non-empty list of strings expected")
    ctx = _get_ctx(ctx)
    num = len(values)
    _val_names = (Symbol * num)(*[to_symbol(v, ctx) for v in values])
    _consts = (FuncDecl * num)()
    s = DatatypeSortRef(
        Helix_mk_enumeration_sort(ctx.ref(), to_symbol(name, ctx), num, _val_names, _consts, None),
        ctx,
    )
    const_decls = [FuncDeclRef(_consts[i], ctx) for i in range(num)]
    consts = [d() for d in const_decls]
    _attach_datatype_attrs(s)
    return s, consts


# =========================================================================
# Parameters & Parameter Descriptors
# =========================================================================


class ParamsRef:
    """Typed parameter bag for configuring solvers, tactics, and simplifiers."""

    def __init__(self, ctx=None, params=None):
        self.ctx = _get_ctx(ctx)
        self.params = Helix_mk_params(self.ctx.ref()) if params is None else params
        Helix_params_inc_ref(self.ctx.ref(), self.params)

    def __deepcopy__(self, memo=None):
        return ParamsRef(self.ctx, self.params)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.params is not None
            and Helix_params_dec_ref is not None
        ):
            Helix_params_dec_ref(self.ctx.ref(), self.params)
            self.params = None

    def set(self, name, val):
        """Set parameter `name` to bool, int, float, or str `val`."""
        sym = to_symbol(name, self.ctx)
        if isinstance(val, bool):
            Helix_params_set_bool(self.ctx.ref(), self.params, sym, val)
        elif _is_int(val):
            _hx_assert(val >= 0, "Unsigned integer expected for parameter value")
            Helix_params_set_uint(self.ctx.ref(), self.params, sym, val)
        elif isinstance(val, float):
            Helix_params_set_double(self.ctx.ref(), self.params, sym, val)
        elif isinstance(val, str):
            Helix_params_set_string(self.ctx.ref(), self.params, sym, val)
        else:
            Helix_params_set_symbol(self.ctx.ref(), self.params, sym, to_symbol(str(val), self.ctx))

    def validate(self, descrs):
        """Validate this parameter bag against a `ParamDescrsRef`."""
        _hx_assert(isinstance(descrs, ParamDescrsRef), "ParamDescrsRef expected")
        Helix_params_validate(self.ctx.ref(), self.params, descrs.descr)

    def __repr__(self):
        return Helix_params_to_string(self.ctx.ref(), self.params)


def args2params(arguments, keywords, ctx=None):
    """Build a `ParamsRef` from positional `(k, v)` pairs and keyword arguments."""
    ctx = _get_ctx(ctx)
    _hx_assert(len(arguments) % 2 == 0, "Positional parameter arguments must be key/value pairs")
    p = ParamsRef(ctx)
    for i in range(0, len(arguments), 2):
        p.set(str(arguments[i]), arguments[i + 1])
    for k, v in keywords.items():
        p.set(str(k), v)
    return p


class ParamDescrsRef:
    """Describes valid parameter names, types, and documentation."""

    def __init__(self, descr, ctx):
        self.ctx = ctx
        self.descr = descr
        Helix_param_descrs_inc_ref(self.ctx.ref(), self.descr)

    def __deepcopy__(self, memo=None):
        return ParamDescrsRef(self.descr, self.ctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.descr is not None
            and Helix_param_descrs_dec_ref is not None
        ):
            Helix_param_descrs_dec_ref(self.ctx.ref(), self.descr)
            self.descr = None

    def size(self) -> int:
        return int(Helix_param_descrs_size(self.ctx.ref(), self.descr))

    def __len__(self) -> int:
        return self.size()

    def get_name(self, i) -> str:
        if i < 0:
            i += len(self)
        if i < 0 or i >= len(self):
            raise IndexError("parameter descriptor index out of range")
        return _symbol2py(self.ctx, Helix_param_descrs_get_name(self.ctx.ref(), self.descr, i))

    def get_kind(self, name):
        return Helix_param_descrs_get_kind(self.ctx.ref(), self.descr, to_symbol(name, self.ctx))

    def get_documentation(self, name) -> str:
        return Helix_param_descrs_get_documentation(self.ctx.ref(), self.descr, to_symbol(name, self.ctx))

    def __getitem__(self, idx):
        return self.get_name(idx)

    def __repr__(self):
        return Helix_param_descrs_to_string(self.ctx.ref(), self.descr)


# =========================================================================
# AST Containers: AstVector & AstMap
# =========================================================================


class AstVector(HelixPPObject):
    """Reference-counted vector of Helix ASTs."""

    def __init__(self, v=None, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.vector = Helix_mk_ast_vector(self.ctx.ref()) if v is None else v
        Helix_ast_vector_inc_ref(self.ctx.ref(), self.vector)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.vector is not None
            and Helix_ast_vector_dec_ref is not None
        ):
            Helix_ast_vector_dec_ref(self.ctx.ref(), self.vector)
            self.vector = None

    def __len__(self) -> int:
        return int(Helix_ast_vector_size(self.ctx.ref(), self.vector))

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self[j] for j in range(*i.indices(len(self)))]
        if i < 0:
            i += len(self)
        if i < 0 or i >= len(self):
            raise IndexError("AstVector index out of range")
        return _to_ast_ref(Helix_ast_vector_get(self.ctx.ref(), self.vector, i), self.ctx)

    def __setitem__(self, i, v):
        if i < 0:
            i += len(self)
        if i < 0 or i >= len(self):
            raise IndexError("AstVector index out of range")
        _hx_assert(is_ast(v), "Helix AST expected")
        Helix_ast_vector_set(self.ctx.ref(), self.vector, i, v.as_ast())

    def push(self, v):
        """Append AST `v` to the end of this vector."""
        if not is_ast(v):
            v = _py2expr(v, self.ctx)
        Helix_ast_vector_push(self.ctx.ref(), self.vector, v.as_ast())

    def resize(self, sz):
        """Resize this vector to length `sz`."""
        Helix_ast_vector_resize(self.ctx.ref(), self.vector, sz)

    def __contains__(self, item) -> bool:
        if not is_ast(item):
            return False
        for x in self:
            if x.eq(item):
                return True
        return False

    def translate(self, other_ctx):
        """Translate all elements of this vector into `other_ctx`."""
        _hx_assert(isinstance(other_ctx, Context), "Helix Context expected")
        return AstVector(
            Helix_ast_vector_translate(self.ctx.ref(), self.vector, other_ctx.ref()),
            other_ctx,
        )

    def __copy__(self):
        return self.translate(self.ctx)

    def __deepcopy__(self, memo=None):
        return self.translate(self.ctx)

    def __repr__(self):
        return obj_to_string(self)

    def sexpr(self):
        return Helix_ast_vector_to_string(self.ctx.ref(), self.vector)


class AstMap(HelixPPObject):
    """Reference-counted map from Helix ASTs to Helix ASTs."""

    def __init__(self, m=None, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.map = Helix_mk_ast_map(self.ctx.ref()) if m is None else m
        Helix_ast_map_inc_ref(self.ctx.ref(), self.map)

    def __deepcopy__(self, memo=None):
        res = AstMap(ctx=self.ctx)
        for k in self.keys():
            res[k] = self[k]
        return res

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.map is not None
            and Helix_ast_map_dec_ref is not None
        ):
            Helix_ast_map_dec_ref(self.ctx.ref(), self.map)
            self.map = None

    def __len__(self) -> int:
        return int(Helix_ast_map_size(self.ctx.ref(), self.map))

    def __contains__(self, key) -> bool:
        if not is_ast(key):
            return False
        return bool(Helix_ast_map_contains(self.ctx.ref(), self.map, key.as_ast()))

    def __getitem__(self, key):
        _hx_assert(is_ast(key), "Helix AST key expected")
        if key not in self:
            raise KeyError(key)
        return _to_ast_ref(Helix_ast_map_find(self.ctx.ref(), self.map, key.as_ast()), self.ctx)

    def __setitem__(self, key, val):
        _hx_assert(is_ast(key), "Helix AST key expected")
        if not is_ast(val):
            val = _py2expr(val, self.ctx)
        Helix_ast_map_insert(self.ctx.ref(), self.map, key.as_ast(), val.as_ast())

    def erase(self, key):
        _hx_assert(is_ast(key), "Helix AST key expected")
        Helix_ast_map_erase(self.ctx.ref(), self.map, key.as_ast())

    def reset(self):
        Helix_ast_map_reset(self.ctx.ref(), self.map)

    def keys(self):
        return AstVector(Helix_ast_map_keys(self.ctx.ref(), self.map), self.ctx)

    def __iter__(self):
        return iter(self.keys())

    def items(self):
        return [(k, self[k]) for k in self.keys()]

    def values(self):
        return [self[k] for k in self.keys()]

    def __repr__(self):
        return Helix_ast_map_to_string(self.ctx.ref(), self.map)


# =========================================================================
# Models, Function Interpretations & Quantifier Elimination
# =========================================================================


class FuncEntry(HelixPPObject):
    """One `(args -> value)` entry in a `FuncInterp`."""

    def __init__(self, entry, ctx):
        self.entry = entry
        self.ctx = ctx
        Helix_func_entry_inc_ref(self.ctx.ref(), self.entry)

    def __deepcopy__(self, memo=None):
        return FuncEntry(self.entry, self.ctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.entry is not None
            and Helix_func_entry_dec_ref is not None
        ):
            Helix_func_entry_dec_ref(self.ctx.ref(), self.entry)
            self.entry = None

    def num_args(self) -> int:
        return int(Helix_func_entry_get_num_args(self.ctx.ref(), self.entry))

    def arg_value(self, idx):
        _hx_assert(0 <= idx < self.num_args(), "Invalid argument index")
        return _to_expr_ref(Helix_func_entry_get_arg(self.ctx.ref(), self.entry, idx), self.ctx)

    def value(self):
        return _to_expr_ref(Helix_func_entry_get_value(self.ctx.ref(), self.entry), self.ctx)

    def as_list(self):
        return [self.arg_value(i) for i in range(self.num_args())] + [self.value()]

    def __repr__(self):
        return obj_to_string(self)


class FuncInterp(HelixPPObject):
    """Interpretation of a function symbol in a model."""

    def __init__(self, f, ctx):
        self.f = f
        self.ctx = ctx
        Helix_func_interp_inc_ref(self.ctx.ref(), self.f)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.f is not None
            and Helix_func_interp_dec_ref is not None
        ):
            Helix_func_interp_dec_ref(self.ctx.ref(), self.f)
            self.f = None

    def else_value(self):
        r = Helix_func_interp_get_else(self.ctx.ref(), self.f)
        if not r or r.value is None:
            return None
        return _to_expr_ref(r, self.ctx)

    def num_entries(self) -> int:
        return int(Helix_func_interp_get_num_entries(self.ctx.ref(), self.f))

    def arity(self) -> int:
        if self.num_entries() > 0:
            return self.entry(0).num_args()
        return 0

    def entry(self, idx):
        _hx_assert(0 <= idx < self.num_entries(), "Invalid entry index")
        return FuncEntry(Helix_func_interp_get_entry(self.ctx.ref(), self.f, idx), self.ctx)

    def add_entry(self, args, value):
        v = AstVector(ctx=self.ctx)
        for a in _get_args_ast_list(args):
            v.push(a)
        if not is_expr(value):
            value = _py2expr(value, self.ctx)
        Helix_func_interp_add_entry(self.ctx.ref(), self.f, v.vector, value.as_ast())

    def set_else(self, value):
        if not is_expr(value):
            value = _py2expr(value, self.ctx)
        Helix_func_interp_set_else(self.ctx.ref(), self.f, value.as_ast())

    def as_list(self):
        res = [self.entry(i).as_list() for i in range(self.num_entries())]
        ev = self.else_value()
        if ev is not None:
            res.append(ev)
        return res

    def __repr__(self):
        return obj_to_string(self)


class ModelRef(HelixPPObject):
    """Satisfying model returned by `Solver.model()`."""

    def __init__(self, m, ctx):
        _hx_assert(ctx is not None, "Context expected")
        self.model = m
        self.ctx = ctx
        Helix_model_inc_ref(self.ctx.ref(), self.model)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.model is not None
            and Helix_model_dec_ref is not None
        ):
            Helix_model_dec_ref(self.ctx.ref(), self.model)
            self.model = None

    def __repr__(self):
        return obj_to_string(self)

    def sexpr(self):
        """Return the SMT-LIB2 textual representation of this model."""
        return Helix_model_to_string(self.ctx.ref(), self.model)

    def eval(self, t, model_completion=False):
        """Evaluate expression `t` in this model."""
        if not is_expr(t):
            t = _py2expr(t, self.ctx)
        out = (Ast * 1)()
        if Helix_model_eval(self.ctx.ref(), self.model, t.as_ast(), bool(model_completion), out):
            return _to_expr_ref(out[0], self.ctx)
        if not model_completion:
            return t
        raise HelixException("failed to evaluate expression in the model")

    def evaluate(self, t, model_completion=False):
        """Alias for `eval`."""
        return self.eval(t, model_completion=model_completion)

    def __len__(self) -> int:
        nc = int(Helix_model_get_num_consts(self.ctx.ref(), self.model))
        nf = int(Helix_model_get_num_funcs(self.ctx.ref(), self.model))
        return nc + nf

    def has_interp(self, decl) -> bool:
        if is_const(decl):
            decl = decl.decl()
        _hx_assert(isinstance(decl, FuncDeclRef), "Helix declaration expected")
        return bool(Helix_model_has_interp(self.ctx.ref(), self.model, decl.ast))

    def get_interp(self, decl):
        """Return the interpretation for a constant or function declaration."""
        if is_const(decl):
            decl = decl.decl()
        _hx_assert(isinstance(decl, FuncDeclRef), "Helix declaration or constant expected")
        try:
            if decl.arity() == 0:
                raw = Helix_model_get_const_interp(self.ctx.ref(), self.model, decl.ast)
                if not raw or raw.value is None:
                    return None
                return _to_expr_ref(raw, self.ctx)
            raw = Helix_model_get_func_interp(self.ctx.ref(), self.model, decl.ast)
            if not raw or raw.value is None:
                return None
            return FuncInterp(raw, self.ctx)
        except HelixException:
            return None

    def num_sorts(self) -> int:
        return int(Helix_model_get_num_sorts(self.ctx.ref(), self.model))

    def get_sort(self, idx):
        if idx < 0:
            idx += self.num_sorts()
        if idx < 0 or idx >= self.num_sorts():
            raise IndexError("Model sort index out of range")
        return _to_sort_ref(Helix_model_get_sort(self.ctx.ref(), self.model, idx), self.ctx)

    def sorts(self):
        return [self.get_sort(i) for i in range(self.num_sorts())]

    def get_universe(self, s):
        _hx_assert(isinstance(s, SortRef), "Helix sort expected")
        try:
            return AstVector(Helix_model_get_sort_universe(self.ctx.ref(), self.model, s.ast), self.ctx)
        except HelixException:
            return None

    def __getitem__(self, idx):
        if _is_int(idx):
            n = len(self)
            if idx < 0:
                idx += n
            if idx < 0 or idx >= n:
                raise IndexError("Model index out of range")
            nc = int(Helix_model_get_num_consts(self.ctx.ref(), self.model))
            if idx < nc:
                return FuncDeclRef(Helix_model_get_const_decl(self.ctx.ref(), self.model, idx), self.ctx)
            return FuncDeclRef(Helix_model_get_func_decl(self.ctx.ref(), self.model, idx - nc), self.ctx)
        if isinstance(idx, FuncDeclRef):
            return self.get_interp(idx)
        if is_const(idx):
            return self.get_interp(idx.decl())
        if isinstance(idx, SortRef):
            return self.get_universe(idx)
        raise HelixException("Integer, declaration, constant, or sort expected; use model.eval() for expressions")

    def decls(self):
        """Return all constant and function declarations in this model."""
        nc = int(Helix_model_get_num_consts(self.ctx.ref(), self.model))
        nf = int(Helix_model_get_num_funcs(self.ctx.ref(), self.model))
        res = [FuncDeclRef(Helix_model_get_const_decl(self.ctx.ref(), self.model, i), self.ctx) for i in range(nc)]
        res.extend(FuncDeclRef(Helix_model_get_func_decl(self.ctx.ref(), self.model, i), self.ctx) for i in range(nf))
        return res

    def __iter__(self):
        return iter(self.decls())

    def update_value(self, x, value):
        """Add or update the interpretation of constant or function `x` in this model."""
        if is_expr(x):
            x = x.decl()
        _hx_assert(is_func_decl(x), "Function declaration or constant expected")
        if x.arity() != 0 and isinstance(value, FuncInterp):
            ev = value.else_value()
            fi = FuncInterp(
                Helix_model_add_func_interp(self.ctx.ref(), self.model, x.ast, ev.as_ast()),
                self.ctx,
            )
            for i in range(value.num_entries()):
                e = value.entry(i)
                v = AstVector(ctx=self.ctx)
                for j in range(e.num_args()):
                    v.push(e.arg_value(j))
                eval_v = e.value()
                Helix_func_interp_add_entry(self.ctx.ref(), fi.f, v.vector, eval_v.as_ast())
            return
        _hx_assert(x.arity() == 0, "Expecting 0-ary constant or FuncInterp for non-0-ary function")
        val_expr = x.range().cast(value)
        Helix_model_add_const_interp(self.ctx.ref(), self.model, x.ast, val_expr.as_ast())

    def add_func_interp(self, f, default_value):
        """Add a function interpretation with `default_value` and return its `FuncInterp`."""
        _hx_assert(is_func_decl(f), "Function declaration expected")
        dv = f.range().cast(default_value)
        return FuncInterp(Helix_model_add_func_interp(self.ctx.ref(), self.model, f.ast, dv.as_ast()), self.ctx)

    def translate(self, target):
        _hx_assert(isinstance(target, Context), "Helix Context expected")
        return ModelRef(Helix_model_translate(self.ctx.ref(), self.model, target.ref()), target)

    def project(self, vars, fml):
        """Model-based projection eliminating `vars` from `fml`."""
        vs = list(_get_args_ast_list(vars))
        _vs = (Ast * len(vs))(*[v.as_ast() for v in vs])
        return _to_expr_ref(
            Helix_qe_model_project(self.ctx.ref(), self.model, len(vs), _vs, fml.as_ast()),
            self.ctx,
        )

    def project_skolem(self, vars, fml):
        """Model-based projection with Skolem witness map `(projected, AstMap)`."""
        vs = list(_get_args_ast_list(vars))
        _vs = (Ast * len(vs))(*[v.as_ast() for v in vs])
        defs = AstMap(ctx=self.ctx)
        res = Helix_qe_model_project_skolem(self.ctx.ref(), self.model, len(vs), _vs, fml.as_ast(), defs.map)
        return _to_expr_ref(res, self.ctx), defs

    def project_with_witness(self, vars, fml):
        """Model-based projection returning `(projected, witness_AstMap)`."""
        vs = list(_get_args_ast_list(vars))
        _vs = (Ast * len(vs))(*[v.as_ast() for v in vs])
        defs = AstMap(ctx=self.ctx)
        res = Helix_qe_model_project_with_witness(self.ctx.ref(), self.model, len(vs), _vs, fml.as_ast(), defs.map)
        return _to_expr_ref(res, self.ctx), defs

    def extrapolate(self, fml):
        """Extract a model-true implicant cube of `fml` under this model (Z3 `model_extrapolate`)."""
        e = BoolSort(self.ctx).cast(fml)
        return _to_expr_ref(Helix_model_extrapolate(self.ctx.ref(), self.model, e.as_ast()), self.ctx)

    def __copy__(self):
        return self.translate(self.ctx)

    def __deepcopy__(self, memo=None):
        return self.translate(self.ctx)


def Model(ctx=None, eval=None):
    """Construct a standalone empty `ModelRef` (optionally initialized from `eval` dict)."""
    ctx = _get_ctx(ctx)
    mdl = ModelRef(Helix_mk_model(ctx.ref()), ctx)
    if eval:
        for k, v in eval.items():
            mdl.update_value(k, v)
    return mdl


def model_extrapolate(m, fml):
    """Extract a model-true implicant cube of `fml` under model `m` (Z3 `Z3_model_extrapolate`)."""
    _hx_assert(isinstance(m, ModelRef), "ModelRef expected")
    return m.extrapolate(fml)


def qe_lite(vars, body):
    """Best-effort lightweight quantifier elimination on `(vars, body)`.

    If `vars` is an `AstVector`, it is updated in place to contain remaining uneliminated
    variables; if `vars` is a Python sequence, returns `(eliminated_formula, remaining_vars)`.
    """
    if isinstance(vars, AstVector):
        return _to_expr_ref(Helix_qe_lite(vars.ctx.ref(), vars.vector, body.as_ast()), vars.ctx)
    ctx = body.ctx
    vec = AstVector(ctx=ctx)
    for v in _get_args_ast_list(vars):
        vec.push(v)
    res = _to_expr_ref(Helix_qe_lite(ctx.ref(), vec.vector, body.as_ast()), ctx)
    return res, list(vec)


# =========================================================================
# Statistics
# =========================================================================


class Statistics:
    """Solver statistics returned by `Solver.statistics()`."""

    def __init__(self, stats, ctx):
        self.stats = stats
        self.ctx = ctx
        Helix_stats_inc_ref(self.ctx.ref(), self.stats)

    def __deepcopy__(self, memo=None):
        return Statistics(self.stats, self.ctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.stats is not None
            and Helix_stats_dec_ref is not None
        ):
            Helix_stats_dec_ref(self.ctx.ref(), self.stats)
            self.stats = None

    def __len__(self) -> int:
        return int(Helix_stats_size(self.ctx.ref(), self.stats))

    def __getitem__(self, idx):
        if _is_int(idx):
            n = len(self)
            if idx < 0:
                idx += n
            if idx < 0 or idx >= n:
                raise IndexError("Statistics index out of range")
            k = Helix_stats_get_key(self.ctx.ref(), self.stats, idx)
            if Helix_stats_is_uint(self.ctx.ref(), self.stats, idx):
                v = int(Helix_stats_get_uint_value(self.ctx.ref(), self.stats, idx))
            else:
                v = float(Helix_stats_get_double_value(self.ctx.ref(), self.stats, idx))
            return (k, v)
        return self.get_key_value(str(idx))

    def keys(self):
        return [Helix_stats_get_key(self.ctx.ref(), self.stats, i) for i in range(len(self))]

    def __iter__(self):
        return (self[i] for i in range(len(self)))

    def items(self):
        return [self[i] for i in range(len(self))]

    def get_key_value(self, key):
        for i in range(len(self)):
            if Helix_stats_get_key(self.ctx.ref(), self.stats, i) == key:
                if Helix_stats_is_uint(self.ctx.ref(), self.stats, i):
                    return int(Helix_stats_get_uint_value(self.ctx.ref(), self.stats, i))
                return float(Helix_stats_get_double_value(self.ctx.ref(), self.stats, i))
        raise KeyError(key)

    def __getattr__(self, name):
        try:
            return self.get_key_value(name)
        except KeyError:
            alt = name.replace("_", " ")
            try:
                return self.get_key_value(alt)
            except KeyError:
                raise AttributeError(name) from None

    def __repr__(self):
        return Helix_stats_to_string(self.ctx.ref(), self.stats)


# =========================================================================
# Solver & CheckSatResult
# =========================================================================


class CheckSatResult:
    """Result of `Solver.check()`: `sat`, `unsat`, or `unknown`."""

    def __init__(self, r):
        self.r = r

    def __deepcopy__(self, memo=None):
        return CheckSatResult(self.r)

    def __eq__(self, other):
        return isinstance(other, CheckSatResult) and self.r == other.r

    def __ne__(self, other):
        return not self.__eq__(other)

    def __hash__(self):
        return hash(self.r)

    def __repr__(self):
        name = "sat" if self.r == HELIX_L_TRUE else ("unsat" if self.r == HELIX_L_FALSE else "unknown")
        if in_html_mode():
            return f"<b>{name}</b>"
        return name

    def _repr_html_(self):
        prev = in_html_mode()
        set_html_mode(True)
        try:
            return repr(self)
        finally:
            set_html_mode(prev)


sat = CheckSatResult(HELIX_L_TRUE)
unsat = CheckSatResult(HELIX_L_FALSE)
unknown = CheckSatResult(HELIX_L_UNDEF)


class Solver(HelixPPObject):
    """Incremental SMT solver supporting push/pop, cores, proofs, models, and Craig interpolation."""

    def __init__(self, solver=None, ctx=None, logFile=None):
        _hx_assert(solver is None or ctx is not None, "ctx must be provided when wrapping an existing solver handle")
        self.ctx = _get_ctx(ctx)
        self.backtrack_level = 4000000000
        self.cube_vs = None
        self.solver = Helix_mk_solver(self.ctx.ref()) if solver is None else solver
        Helix_solver_inc_ref(self.ctx.ref(), self.solver)
        if logFile is not None:
            self.set("smtlib2_log", logFile)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.solver is not None
            and Helix_solver_dec_ref is not None
        ):
            Helix_solver_dec_ref(self.ctx.ref(), self.solver)
            self.solver = None

    def __enter__(self):
        self.push()
        return self

    def __exit__(self, *exc_info):
        self.pop()

    def set(self, *args, **keys):
        """Set solver options (e.g. `s.set(timeout=5000, produce_proofs=True)`)."""
        p = args2params(args, keys, self.ctx)
        Helix_solver_set_params(self.ctx.ref(), self.solver, p.params)

    def push(self):
        """Create a backtracking scope."""
        Helix_solver_push(self.ctx.ref(), self.solver)

    def pop(self, num=1):
        """Pop `num` backtracking scopes."""
        Helix_solver_pop(self.ctx.ref(), self.solver, num)

    def num_scopes(self) -> int:
        """Return the current scope nesting depth."""
        return int(Helix_solver_get_num_scopes(self.ctx.ref(), self.solver))

    def reset(self):
        """Reset solver state, assertions, and scopes."""
        Helix_solver_reset(self.ctx.ref(), self.solver)

    def reset_assertions(self):
        """Clear all assertions while keeping declarations and options."""
        Helix_solver_reset_assertions(self.ctx.ref(), self.solver)

    def assert_exprs(self, *args):
        """Assert one or more Boolean formulas (or Goals/AstVectors) into the solver."""
        args = _get_args(args)
        bs = BoolSort(self.ctx)
        for arg in args:
            if isinstance(arg, (Goal, AstVector)):
                for f in arg:
                    Helix_solver_assert(self.ctx.ref(), self.solver, f.as_ast())
            else:
                a = bs.cast(arg)
                Helix_solver_assert(self.ctx.ref(), self.solver, a.as_ast())

    def add(self, *args):
        """Assert constraints into the solver."""
        self.assert_exprs(*args)

    def __iadd__(self, fml):
        self.add(fml)
        return self

    def append(self, *args):
        """Assert constraints into the solver."""
        self.assert_exprs(*args)

    def insert(self, *args):
        """Assert constraints into the solver."""
        self.assert_exprs(*args)

    def assert_and_track(self, a, p):
        """Assert constraint `a` tracked by Boolean constant (or name string) `p`."""
        if isinstance(p, str):
            p = Bool(p, self.ctx)
        a = BoolSort(self.ctx).cast(a)
        _hx_assert(isinstance(p, BoolRef) and is_const(p), "Tracking literal must be a Boolean constant or string")
        Helix_solver_assert_and_track(self.ctx.ref(), self.solver, a.as_ast(), p.as_ast())

    def check(self, *assumptions):
        """Check satisfiability under optional assumptions, returning `sat`, `unsat`, or `unknown`."""
        assumptions = _get_args(assumptions)
        if len(assumptions) == 0:
            r = Helix_solver_check(self.ctx.ref(), self.solver)
            return CheckSatResult(r)
        bs = BoolSort(self.ctx)
        casted = [bs.cast(a) for a in assumptions]
        num = len(casted)
        _assumps = (Ast * num)(*[a.as_ast() for a in casted])
        r = Helix_solver_check_assumptions(self.ctx.ref(), self.solver, num, _assumps)
        return CheckSatResult(r)

    def model(self):
        """Return a `ModelRef` for the last satisfiable `check()`."""
        raw = Helix_solver_get_model(self.ctx.ref(), self.solver)
        if not raw or raw.value is None:
            raise HelixException("model is not available")
        return ModelRef(raw, self.ctx)

    def proof(self):
        """Return the proof AST for the last unsat `check()`."""
        return _to_expr_ref(Helix_solver_get_proof(self.ctx.ref(), self.solver), self.ctx)

    def proof_string(self) -> str:
        """Return the formatted proof string (Resolute/Alethe/LRAT) for the last unsat `check()`."""
        return Helix_solver_get_proof_string(self.ctx.ref(), self.solver)

    def unsat_core(self):
        """Return an `AstVector` of tracked literals / assumptions in the unsat core."""
        return AstVector(Helix_solver_get_unsat_core(self.ctx.ref(), self.solver), self.ctx)

    def unsat_assumptions(self):
        """Return an `AstVector` of failed assumptions from the last `check(*assumptions)`."""
        return AstVector(Helix_solver_get_unsat_assumptions(self.ctx.ref(), self.solver), self.ctx)

    def block_model(self, mode="values"):
        """Assert a formula blocking the current model (`mode`: `'values'` or `'literals'`)."""
        m = mode.lower() if isinstance(mode, str) else mode
        if m in ("literals", 0):
            code = 0
        elif m in ("values", 1):
            code = 1
        else:
            raise HelixException(f"invalid block_model mode: {mode!r} (expected 'literals' or 'values')")
        Helix_solver_block_model(self.ctx.ref(), self.solver, code)

    def block_model_values(self, terms):
        """Assert a formula blocking the current model's concrete values on `terms`."""
        ts = list(_get_args_ast_list(terms))
        _hx_assert(len(ts) > 0, "block_model_values requires at least one term")
        arr = (Ast * len(ts))(*[t.as_ast() for t in ts])
        Helix_solver_block_model_values(self.ctx.ref(), self.solver, len(ts), arr)

    def model_core_string(self, mode="simple") -> str:
        """Return an SMT-LIB 2 model restricted to a minimal model core (`'simple'` or `'non-implied'`)."""
        m = mode.lower() if isinstance(mode, str) else mode
        if m in ("none", 0):
            code = 0
        elif m in ("simple", 1):
            code = 1
        elif m in ("non-implied", "non_implied", 2):
            code = 2
        else:
            raise HelixException(f"invalid model_core_string mode: {mode!r}")
        return Helix_solver_get_model_core_string(self.ctx.ref(), self.solver, code)

    def timeout_core(self, *assumptions):
        """Compute a model-guided hitting-set timeout core.

        Returns `(CheckSatResult, AstVector)` where the core is non-empty when the
        status is `unsat` or `unknown` (due to timeout).
        """
        if len(assumptions) == 1 and isinstance(assumptions[0], (list, tuple, AstVector)):
            assumptions = list(assumptions[0])
        bs = BoolSort(self.ctx)
        casted = [bs.cast(a) for a in assumptions]
        num = len(casted)
        arr = (Ast * num)(*[a.as_ast() for a in casted]) if num > 0 else None
        out_core = AstVectorObj()
        r = Helix_solver_get_timeout_core(self.ctx.ref(), self.solver, num, arr, ctypes.byref(out_core))
        core_vec = AstVector(out_core, self.ctx) if out_core else AstVector(ctx=self.ctx)
        return CheckSatResult(r), core_vec

    def register_on_clause(self, user_eh):
        """Register a callback `user_eh(proof_hint, deps, literals)` invoked on each learned clause."""
        if user_eh is None:
            self._on_clause_cb = None
            Helix_solver_register_on_clause(self.ctx.ref(), self.solver, None, None)
            return

        def _trampoline(_ctx, _hint, n, deps_ptr, lits_vec):
            deps = [deps_ptr[i] for i in range(n)] if (n > 0 and deps_ptr) else []
            lits = AstVector(lits_vec, self.ctx) if lits_vec else []
            # Copy elements out before C releases `lits_vec` on callback return.
            user_eh(None, deps, [lits[i] for i in range(len(lits))])

        self._on_clause_cb = ON_CLAUSE_CB(_trampoline)
        Helix_solver_register_on_clause(self.ctx.ref(), self.solver, None, self._on_clause_cb)

    def interpolants(self, partitions, start_of_subtree=None):
        """Compute sequence or tree Craig interpolants after an `unsat` check.

        `partitions` is a sequence of tracked Boolean labels or partition formulas
        (len >= 2). For sequence interpolation, omit `start_of_subtree` (defaults
        to all zeros); for tree interpolation, pass an integer list of the same length.
        Returns an `AstVector` of `len(partitions) - 1` interpolant formulas.
        """
        parts = list(_get_args_ast_list(partitions))
        n = len(parts)
        _hx_assert(n >= 2, "At least two partitions required for interpolation")
        bs = BoolSort(self.ctx)
        casted = [bs.cast(p) for p in parts]
        _parts = (Ast * n)(*[p.as_ast() for p in casted])
        if start_of_subtree is None:
            starts = [0] * n
        else:
            starts = list(start_of_subtree)
            _hx_assert(len(starts) == n, "start_of_subtree length must match partitions length")
        _starts = (ctypes.c_int * n)(*starts)
        return AstVector(Helix_solver_get_interpolants(self.ctx.ref(), self.solver, n, _parts, _starts), self.ctx)

    def import_model_converter(self, other):
        """Import model converter from `other` into this solver."""
        _hx_assert(isinstance(other, Solver), "Solver expected")
        Helix_solver_import_model_converter(self.ctx.ref(), other.solver, self.solver)

    def interrupt(self):
        """Interrupt a running `check()` on this solver (thread-safe)."""
        if self.solver is not None:
            Helix_solver_interrupt(self.ctx.ref(), self.solver)

    def consequences(self, assumptions, variables):
        """Compute implied consequences of `assumptions` over `variables`."""
        if not isinstance(assumptions, AstVector):
            av = AstVector(ctx=self.ctx)
            for a in assumptions:
                av.push(a)
            assumptions = av
        if not isinstance(variables, AstVector):
            vv = AstVector(ctx=self.ctx)
            for v in variables:
                vv.push(v)
            variables = vv
        out = AstVector(ctx=self.ctx)
        r = Helix_solver_get_consequences(self.ctx.ref(), self.solver, assumptions.vector, variables.vector, out.vector)
        return CheckSatResult(r), list(out)

    def from_file(self, filename):
        """Load SMT-LIB2 commands/assertions from `filename` into this solver."""
        Helix_solver_from_file(self.ctx.ref(), self.solver, str(filename))

    def from_string(self, s):
        """Load SMT-LIB2 commands/assertions from string `s` into this solver."""
        Helix_solver_from_string(self.ctx.ref(), self.solver, str(s))

    def cube(self, vars=None):
        """Yield cubes partitioning the solver's search space."""
        self.cube_vs = AstVector(ctx=self.ctx)
        if vars is not None:
            for v in vars:
                self.cube_vs.push(v)
        while True:
            lvl = self.backtrack_level
            self.backtrack_level = 4000000000
            r = AstVector(Helix_solver_cube(self.ctx.ref(), self.solver, self.cube_vs.vector, lvl), self.ctx)
            if len(r) == 1 and is_false(r[0]):
                return
            yield r
            if len(r) == 0:
                return

    def cube_vars(self):
        return self.cube_vs

    def congruence_root(self, t):
        t = _py2expr(t, self.ctx)
        return _to_expr_ref(Helix_solver_congruence_root(self.ctx.ref(), self.solver, t.as_ast()), self.ctx)

    def congruence_next(self, t):
        t = _py2expr(t, self.ctx)
        return _to_expr_ref(Helix_solver_congruence_next(self.ctx.ref(), self.solver, t.as_ast()), self.ctx)

    def congruence_explain(self, a, b):
        a = _py2expr(a, self.ctx)
        b = _py2expr(b, self.ctx)
        return _to_expr_ref(Helix_solver_congruence_explain(self.ctx.ref(), self.solver, a.as_ast(), b.as_ast()), self.ctx)

    def solve_for(self, ts):
        vs = AstVector(ctx=self.ctx)
        terms = AstVector(ctx=self.ctx)
        guards = AstVector(ctx=self.ctx)
        for t in ts:
            vs.push(_py2expr(t, self.ctx))
        Helix_solver_solve_for(self.ctx.ref(), self.solver, vs.vector, terms.vector, guards.vector)
        return [(vs[i], terms[i], guards[i]) for i in range(len(vs))]

    def assertions(self):
        """Return an `AstVector` of all currently asserted formulas."""
        return AstVector(Helix_solver_get_assertions(self.ctx.ref(), self.solver), self.ctx)

    def units(self):
        return AstVector(Helix_solver_get_units(self.ctx.ref(), self.solver), self.ctx)

    def non_units(self):
        return AstVector(Helix_solver_get_non_units(self.ctx.ref(), self.solver), self.ctx)

    def trail(self):
        return AstVector(Helix_solver_get_trail(self.ctx.ref(), self.solver), self.ctx)

    def trail_levels(self):
        tr = self.trail()
        n = len(tr)
        levels = (ctypes.c_uint * n)()
        Helix_solver_get_levels(self.ctx.ref(), self.solver, tr.vector, n, levels)
        return tr, [int(levels[i]) for i in range(n)]

    def set_initial_value(self, var, value):
        value = var.sort().cast(value)
        Helix_solver_set_initial_value(self.ctx.ref(), self.solver, var.as_ast(), value.as_ast())

    def prefer(self, formula):
        """Add a soft Boolean polarity/decision preference hint for subsequent `check()` calls."""
        e = BoolSort(self.ctx).cast(formula)
        Helix_solver_prefer(self.ctx.ref(), self.solver, e.as_ast())

    def reset_preferences(self):
        """Clear all `prefer()` hints registered on this solver."""
        Helix_solver_reset_preferences(self.ctx.ref(), self.solver)

    def statistics(self):
        return Statistics(Helix_solver_get_statistics(self.ctx.ref(), self.solver), self.ctx)

    def reason_unknown(self) -> str:
        return Helix_solver_get_reason_unknown(self.ctx.ref(), self.solver)

    def param_descrs(self):
        return ParamDescrsRef(Helix_solver_get_param_descrs(self.ctx.ref(), self.solver), self.ctx)

    def help(self):
        print(self.param_descrs())

    def translate(self, target):
        _hx_assert(isinstance(target, Context), "Helix Context expected")
        return Solver(Helix_solver_translate(self.ctx.ref(), self.solver, target.ref()), target)

    def __copy__(self):
        return self.translate(self.ctx)

    def __deepcopy__(self, memo=None):
        return self.translate(self.ctx)

    def __repr__(self):
        return obj_to_string(self)

    def sexpr(self) -> str:
        return Helix_solver_to_string(self.ctx.ref(), self.solver)

    def dimacs(self, include_names=True) -> str:
        return Helix_solver_to_dimacs_string(self.ctx.ref(), self.solver, bool(include_names))

    def to_smt2(self) -> str:
        s = self.sexpr()
        if "(check-sat)" not in s:
            if s and not s.endswith("\n"):
                s += "\n"
            s += "(check-sat)\n"
        return s

    def solutions(self, t):
        """Yield distinct satisfying values of `t` (expression or list of expressions)."""
        s = Solver(ctx=self.ctx)
        s.add(self.assertions())
        if is_expr(t):
            while s.check() == sat:
                m = s.model()
                res = m.eval(t, model_completion=True)
                yield res
                s.add(t != res)
        else:
            ts = list(_get_args((t,)))
            while s.check() == sat:
                m = s.model()
                res = [m.eval(x, model_completion=True) for x in ts]
                yield res
                s.add(Or([x != v for x, v in zip(ts, res)]))

    def abduct(self, goal, name="A", grammar=None):
        """Synthesize an abduct `C` such that `assertions /\\ C` is SAT and `assertions /\\ C => goal`.

        Returns `(status, abduct_expr_or_None)`.
        """
        bs = BoolSort(self.ctx)
        g_expr = bs.cast(goal)
        gram_ref = None
        if grammar is not None:
            _hx_assert(isinstance(grammar, SyGuSGrammar), "SyGuSGrammar expected")
            _hx_assert(grammar.ctx == self.ctx, "Context mismatch")
            gram_ref = grammar.grammar
        out = Ast()
        r = Helix_solver_get_abduct(
            self.ctx.ref(), self.solver, str(name), g_expr.as_ast(), gram_ref, ctypes.byref(out)
        )
        ab = _to_expr_ref(out, self.ctx) if (r == HELIX_L_TRUE and out.value) else None
        return CheckSatResult(r), ab

    def abduct_next(self):
        """Enumerate the next abduct for the most recent `abduct()` query.

        Returns `(status, abduct_expr_or_None)`.
        """
        out = Ast()
        r = Helix_solver_get_abduct_next(self.ctx.ref(), self.solver, ctypes.byref(out))
        ab = _to_expr_ref(out, self.ctx) if (r == HELIX_L_TRUE and out.value) else None
        return CheckSatResult(r), ab


def SolverFor(logic, ctx=None, logFile=None):
    """Create a `Solver` specialized for SMT-LIB2 `logic` (e.g. 'QF_LIA', 'QF_BV')."""
    ctx = _get_ctx(ctx)
    return Solver(Helix_mk_solver_for_logic(ctx.ref(), to_symbol(logic, ctx)), ctx, logFile)


def SimpleSolver(ctx=None, logFile=None):
    """Create a general-purpose solver without heavy preprocessing."""
    ctx = _get_ctx(ctx)
    return Solver(Helix_mk_simple_solver(ctx.ref()), ctx, logFile)


# =========================================================================
# Goals, ApplyResult, Tactics & Probes
# =========================================================================


class Goal(HelixPPObject):
    """A set of formulas that can be simplified and transformed by Tactics."""

    def __init__(self, models=True, unsat_cores=False, proofs=False, ctx=None, goal=None):
        self.ctx = _get_ctx(ctx)
        if goal is None:
            self.goal = Helix_mk_goal(self.ctx.ref(), bool(models), bool(unsat_cores), bool(proofs))
        else:
            self.goal = goal
        Helix_goal_inc_ref(self.ctx.ref(), self.goal)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.goal is not None
            and Helix_goal_dec_ref is not None
        ):
            Helix_goal_dec_ref(self.ctx.ref(), self.goal)
            self.goal = None

    def depth(self) -> int:
        return int(Helix_goal_depth(self.ctx.ref(), self.goal))

    def inconsistent(self) -> bool:
        return bool(Helix_goal_inconsistent(self.ctx.ref(), self.goal))

    def prec(self):
        return Helix_goal_precision(self.ctx.ref(), self.goal)

    def precision(self):
        return self.prec()

    def size(self) -> int:
        return int(Helix_goal_size(self.ctx.ref(), self.goal))

    def __len__(self) -> int:
        return self.size()

    def num_exprs(self) -> int:
        return int(Helix_goal_num_exprs(self.ctx.ref(), self.goal))

    def is_decided_sat(self) -> bool:
        return bool(Helix_goal_is_decided_sat(self.ctx.ref(), self.goal))

    def is_decided_unsat(self) -> bool:
        return bool(Helix_goal_is_decided_unsat(self.ctx.ref(), self.goal))

    def reset(self):
        Helix_goal_reset(self.ctx.ref(), self.goal)

    def get(self, i):
        if i < 0:
            i += len(self)
        if i < 0 or i >= len(self):
            raise IndexError("Goal index out of range")
        return _to_expr_ref(Helix_goal_formula(self.ctx.ref(), self.goal, i), self.ctx)

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self.get(j) for j in range(*i.indices(len(self)))]
        return self.get(i)

    def assert_exprs(self, *args):
        args = _get_args(args)
        bs = BoolSort(self.ctx)
        for a in args:
            if isinstance(a, (Goal, AstVector)):
                for f in a:
                    Helix_goal_assert(self.ctx.ref(), self.goal, f.as_ast())
            else:
                a_expr = bs.cast(a)
                Helix_goal_assert(self.ctx.ref(), self.goal, a_expr.as_ast())

    def add(self, *args):
        self.assert_exprs(*args)

    def append(self, *args):
        self.assert_exprs(*args)

    def insert(self, *args):
        self.assert_exprs(*args)

    def convert_model(self, model=None):
        """Convert a model for this transformed goal back to the original variables."""
        if model is None:
            return ModelRef(Helix_goal_convert_model(self.ctx.ref(), self.goal, None), self.ctx)
        _hx_assert(isinstance(model, ModelRef), "ModelRef expected")
        return ModelRef(Helix_goal_convert_model(self.ctx.ref(), self.goal, model.model), self.ctx)

    def translate(self, target):
        _hx_assert(isinstance(target, Context), "Helix Context expected")
        return Goal(ctx=target, goal=Helix_goal_translate(self.ctx.ref(), self.goal, target.ref()))

    def __copy__(self):
        return self.translate(self.ctx)

    def __deepcopy__(self, memo=None):
        return self.translate(self.ctx)

    def simplify(self, *arguments, **keywords):
        ng = Goal(ctx=self.ctx)
        for i in range(len(self)):
            ng.add(simplify(self[i], *arguments, **keywords))
        return ng

    def as_expr(self):
        sz = len(self)
        if sz == 0:
            return BoolVal(True, self.ctx)
        if sz == 1:
            return self[0]
        return And([self[i] for i in range(sz)])

    def __repr__(self):
        return obj_to_string(self)

    def sexpr(self) -> str:
        return Helix_goal_to_string(self.ctx.ref(), self.goal)

    def dimacs(self, include_names=True) -> str:
        return Helix_goal_to_dimacs_string(self.ctx.ref(), self.goal, bool(include_names))


class ApplyResult(HelixPPObject):
    """Collection of subgoals returned by applying a `Tactic` to a `Goal`."""

    def __init__(self, result, ctx):
        self.result = result
        self.ctx = ctx
        Helix_apply_result_inc_ref(self.ctx.ref(), self.result)

    def __deepcopy__(self, memo=None):
        return ApplyResult(self.result, self.ctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.result is not None
            and Helix_apply_result_dec_ref is not None
        ):
            Helix_apply_result_dec_ref(self.ctx.ref(), self.result)
            self.result = None

    def __len__(self) -> int:
        return int(Helix_apply_result_get_num_subgoals(self.ctx.ref(), self.result))

    def __getitem__(self, idx):
        if idx < 0:
            idx += len(self)
        if idx < 0 or idx >= len(self):
            raise IndexError("ApplyResult subgoal index out of range")
        return Goal(ctx=self.ctx, goal=Helix_apply_result_get_subgoal(self.ctx.ref(), self.result, idx))

    def __repr__(self):
        return obj_to_string(self)

    def sexpr(self) -> str:
        return Helix_apply_result_to_string(self.ctx.ref(), self.result)

    def as_expr(self):
        sz = len(self)
        if sz == 0:
            return BoolVal(False, self.ctx)
        if sz == 1:
            return self[0].as_expr()
        return Or([self[i].as_expr() for i in range(sz)])


class Tactic:
    """End-to-end solving tactic (composable via `OrElse`, `ParOr`, `TryFor`, `Cond`, `When`, `With`)."""

    def __init__(self, tactic, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.tactic = None
        if isinstance(tactic, TacticObj):
            self.tactic = tactic
        else:
            _hx_assert(isinstance(tactic, str), "Tactic name expected")
            self.tactic = Helix_mk_tactic(self.ctx.ref(), tactic)
        Helix_tactic_inc_ref(self.ctx.ref(), self.tactic)

    def __deepcopy__(self, memo=None):
        return Tactic(self.tactic, self.ctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.tactic is not None
            and Helix_tactic_dec_ref is not None
        ):
            Helix_tactic_dec_ref(self.ctx.ref(), self.tactic)
            self.tactic = None

    def solver(self, logFile=None):
        return Solver(Helix_mk_solver_from_tactic(self.ctx.ref(), self.tactic), self.ctx, logFile)

    def apply(self, goal, *arguments, **keywords):
        _hx_assert(isinstance(goal, (Goal, BoolRef)), "Goal or Boolean expression expected")
        goal = _to_goal(goal)
        if arguments or keywords:
            p = args2params(arguments, keywords, self.ctx)
            return ApplyResult(Helix_tactic_apply_ex(self.ctx.ref(), self.tactic, goal.goal, p.params), self.ctx)
        return ApplyResult(Helix_tactic_apply(self.ctx.ref(), self.tactic, goal.goal), self.ctx)

    def __call__(self, goal, *arguments, **keywords):
        return self.apply(goal, *arguments, **keywords)

    def help(self):
        print(Helix_tactic_get_help(self.ctx.ref(), self.tactic))

    def param_descrs(self):
        return ParamDescrsRef(Helix_tactic_get_param_descrs(self.ctx.ref(), self.tactic), self.ctx)


def _to_goal(a):
    if isinstance(a, BoolRef):
        g = Goal(ctx=a.ctx)
        g.add(a)
        return g
    return a


def _to_tactic(t, ctx=None):
    return t if isinstance(t, Tactic) else Tactic(t, ctx)


def _or_else(t1, t2, ctx=None):
    t1 = _to_tactic(t1, ctx)
    t2 = _to_tactic(t2, t1.ctx)
    _hx_assert(t1.ctx == t2.ctx, "Context mismatch")
    return Tactic(Helix_tactic_or_else(t1.ctx.ref(), t1.tactic, t2.tactic), t1.ctx)


def OrElse(*ts, **ks):
    """Fallback tactic composition `t1 | t2 | ...`."""
    _hx_assert(len(ts) >= 2, "At least two tactics expected")
    ctx = ks.get("ctx", None)
    r = _to_tactic(ts[0], ctx)
    for t in ts[1:]:
        r = _or_else(r, t, r.ctx)
    return r


def ParOr(*ts, **ks):
    """Parallel fallback tactic composition."""
    _hx_assert(len(ts) >= 2, "At least two tactics expected")
    ctx = ks.get("ctx", None)
    if ctx is None:
        for t in ts:
            if isinstance(t, Tactic):
                ctx = t.ctx
                break
    ctx = _get_ctx(ctx)
    ts_list = [_to_tactic(t, ctx) for t in ts]
    arr = (TacticObj * len(ts_list))(*[t.tactic for t in ts_list])
    return Tactic(Helix_tactic_par_or(ctx.ref(), len(ts_list), arr), ctx)


def With(t, *args, **keys):
    ctx = keys.pop("ctx", None)
    t = _to_tactic(t, ctx)
    p = args2params(args, keys, t.ctx)
    return Tactic(Helix_tactic_using_params(t.ctx.ref(), t.tactic, p.params), t.ctx)


def WithParams(t, p):
    t = _to_tactic(t, p.ctx)
    return Tactic(Helix_tactic_using_params(t.ctx.ref(), t.tactic, p.params), t.ctx)


def TryFor(t, ms, ctx=None):
    t = _to_tactic(t, ctx)
    return Tactic(Helix_tactic_try_for(t.ctx.ref(), t.tactic, ms), t.ctx)


def tactics(ctx=None):
    """Return a list of all available tactic names."""
    ctx = _get_ctx(ctx)
    return [Helix_get_tactic_name(ctx.ref(), i) for i in range(Helix_get_num_tactics(ctx.ref()))]


def tactic_description(name, ctx=None) -> str:
    ctx = _get_ctx(ctx)
    return Helix_tactic_get_descr(ctx.ref(), str(name))


def describe_tactics(ctx=None):
    for t in tactics(ctx):
        print(f"{t} : {tactic_description(t, ctx)}")


class Probe:
    """Goal inspection probe (composable with `<`, `<=`, `>`, `>=`, `==`, `And`, `Or`, `Not`)."""

    def __init__(self, probe, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.probe = None
        if isinstance(probe, ProbeObj):
            self.probe = probe
        elif isinstance(probe, bool):
            self.probe = Helix_probe_const(self.ctx.ref(), 1.0 if probe else 0.0)
        elif isinstance(probe, (int, float)):
            self.probe = Helix_probe_const(self.ctx.ref(), float(probe))
        else:
            _hx_assert(isinstance(probe, str), "Probe name expected")
            self.probe = Helix_mk_probe(self.ctx.ref(), probe)
        Helix_probe_inc_ref(self.ctx.ref(), self.probe)

    def __deepcopy__(self, memo=None):
        return Probe(self.probe, self.ctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.probe is not None
            and Helix_probe_dec_ref is not None
        ):
            Helix_probe_dec_ref(self.ctx.ref(), self.probe)
            self.probe = None

    def __lt__(self, other):
        p2 = _to_probe(other, self.ctx)
        return Probe(Helix_probe_lt(self.ctx.ref(), self.probe, p2.probe), self.ctx)

    def __gt__(self, other):
        p2 = _to_probe(other, self.ctx)
        return Probe(Helix_probe_gt(self.ctx.ref(), self.probe, p2.probe), self.ctx)

    def __le__(self, other):
        p2 = _to_probe(other, self.ctx)
        return Probe(Helix_probe_le(self.ctx.ref(), self.probe, p2.probe), self.ctx)

    def __ge__(self, other):
        p2 = _to_probe(other, self.ctx)
        return Probe(Helix_probe_ge(self.ctx.ref(), self.probe, p2.probe), self.ctx)

    def __eq__(self, other):
        p2 = _to_probe(other, self.ctx)
        return Probe(Helix_probe_eq(self.ctx.ref(), self.probe, p2.probe), self.ctx)

    def __ne__(self, other):
        return Not(self == other)

    def __call__(self, goal) -> float:
        _hx_assert(isinstance(goal, (Goal, BoolRef)), "Goal or Boolean expression expected")
        goal = _to_goal(goal)
        return float(Helix_probe_apply(self.ctx.ref(), self.probe, goal.goal))


def _to_probe(p, ctx=None):
    return p if isinstance(p, Probe) else Probe(p, ctx)


def is_probe(p) -> bool:
    return isinstance(p, Probe)


def probes(ctx=None):
    ctx = _get_ctx(ctx)
    return [Helix_get_probe_name(ctx.ref(), i) for i in range(Helix_get_num_probes(ctx.ref()))]


def probe_description(name, ctx=None) -> str:
    ctx = _get_ctx(ctx)
    return Helix_probe_get_descr(ctx.ref(), str(name))


def describe_probes(ctx=None):
    for p in probes(ctx):
        print(f"{p} : {probe_description(p, ctx)}")


def _probe_nary(fn, args, ctx):
    _hx_assert(len(args) > 0, "At least one probe expected")
    r = _to_probe(args[0], ctx)
    for a in args[1:]:
        pa = _to_probe(a, ctx)
        r = Probe(fn(ctx.ref(), r.probe, pa.probe), ctx)
    return r


def _probe_and(args, ctx):
    return _probe_nary(Helix_probe_and, args, ctx)


def _probe_or(args, ctx):
    return _probe_nary(Helix_probe_or, args, ctx)


def FailIf(p, ctx=None):
    p = _to_probe(p, ctx)
    return Tactic(Helix_tactic_fail_if(p.ctx.ref(), p.probe), p.ctx)


def FailIfNotDecided(ctx=None):
    ctx = _get_ctx(ctx)
    return Tactic(Helix_tactic_fail_if_not_decided(ctx.ref()), ctx)


def When(p, t, ctx=None):
    p = _to_probe(p, ctx)
    t = _to_tactic(t, p.ctx)
    return Tactic(Helix_tactic_when(t.ctx.ref(), p.probe, t.tactic), t.ctx)


def Cond(p, t1, t2, ctx=None):
    p = _to_probe(p, ctx)
    t1 = _to_tactic(t1, p.ctx)
    t2 = _to_tactic(t2, p.ctx)
    return Tactic(Helix_tactic_cond(t1.ctx.ref(), p.probe, t1.tactic, t2.tactic), t1.ctx)


# =========================================================================
# Simplification, Substitution, Pseudo-Boolean, Utilities & Parsing
# =========================================================================


def simplify(a, *arguments, **keywords):
    """Simplify expression `a` with optional parameters."""
    _hx_assert(is_expr(a), "Helix expression expected")
    if arguments or keywords:
        p = args2params(arguments, keywords, a.ctx)
        return _to_expr_ref(Helix_simplify_ex(a.ctx_ref(), a.as_ast(), p.params), a.ctx)
    return _to_expr_ref(Helix_simplify(a.ctx_ref(), a.as_ast()), a.ctx)


def simplify_param_descrs(ctx=None):
    ctx = _get_ctx(ctx)
    return ParamDescrsRef(Helix_simplify_get_param_descrs(ctx.ref()), ctx)


def qelim(f, ctx=None):
    """Eliminate linear real arithmetic quantifiers in `f` using `Tactic('qe')`."""
    _hx_assert(is_expr(f), "Helix expression expected")
    c = f.ctx if ctx is None else _get_ctx(ctx)
    g = Goal(ctx=c)
    g.add(f)
    res = Tactic("qe", ctx=c)(g)
    return res.as_expr()


def help_simplify(ctx=None):
    print(simplify_param_descrs(ctx))


def substitute(t, *m):
    """Simultaneously substitute pairs `(from_expr, to_expr)` in `t`."""
    if len(m) == 1 and isinstance(m[0], (list, tuple)) and (len(m[0]) == 0 or isinstance(m[0][0], tuple)):
        m = m[0]
    _hx_assert(is_expr(t), "Helix expression expected")
    pairs = []
    for p in m:
        _hx_assert(isinstance(p, tuple) and len(p) == 2 and is_expr(p[0]), "Substitution pairs (from, to) expected")
        f_e = p[0]
        t_e = f_e.sort().cast(p[1])
        pairs.append((f_e, t_e))
    num = len(pairs)
    _from = (Ast * num)(*[p[0].as_ast() for p in pairs])
    _to = (Ast * num)(*[p[1].as_ast() for p in pairs])
    return _to_expr_ref(Helix_substitute(t.ctx_ref(), t.as_ast(), num, _from, _to), t.ctx)


def substitute_vars(t, *m):
    """Substitute de-Bruijn variables `Var(0), Var(1), ...` in `t` with `m`."""
    m = _get_args(m)
    _hx_assert(is_expr(t), "Helix expression expected")
    _hx_assert(all(is_expr(x) for x in m), "Helix expressions expected")
    num = len(m)
    _to = (Ast * num)(*[x.as_ast() for x in m])
    return _to_expr_ref(Helix_substitute_vars(t.ctx_ref(), t.as_ast(), num, _to), t.ctx)


def substitute_funs(t, *m):
    """Substitute function applications using pairs `(func_decl, body_with_Vars)`."""
    if len(m) == 1 and isinstance(m[0], (list, tuple)) and (len(m[0]) == 0 or isinstance(m[0][0], tuple)):
        m = m[0]
    _hx_assert(is_expr(t), "Helix expression expected")
    num = len(m)
    _from = (FuncDecl * num)()
    _to = (Ast * num)()
    for i, p in enumerate(m):
        _hx_assert(isinstance(p, tuple) and len(p) == 2 and is_func_decl(p[0]) and is_expr(p[1]), "(FuncDecl, Expr) pairs expected")
        _from[i] = p[0].as_func_decl()
        _to[i] = p[1].as_ast()
    return _to_expr_ref(Helix_substitute_funs(t.ctx_ref(), t.as_ast(), num, _from, _to), t.ctx)


def _pb_linear_sum(args, coeffs, ctx):
    bs = BoolSort(ctx)
    terms = []
    for a, c in zip(args, coeffs):
        if c == 0:
            continue
        ba = bs.cast(a)
        terms.append(If(ba, IntVal(c, ctx), IntVal(0, ctx)))
    if not terms:
        return IntVal(0, ctx)
    if len(terms) == 1:
        return terms[0]
    return Sum(terms)


def _fits_c_int(v):
    return -(1 << 31) <= v < (1 << 31)


def AtMost(*args):
    """Pseudo-Boolean at-most-k constraint `AtMost(b1, ..., bn, k)`."""
    args = _get_args(args)
    _hx_assert(len(args) >= 2, "AtMost expects at least one Boolean and integer k")
    k = args[-1]
    _hx_assert(_is_int(k), "Integer bound k expected")
    lits = args[:-1]
    ctx = _get_ctx(_ctx_from_ast_arg_list(lits))
    if k < 0:
        return BoolVal(False, ctx)
    if k <= 0xFFFFFFFF:
        lits = _coerce_expr_list(lits, ctx)
        _args, sz = _to_ast_array(lits)
        return BoolRef(Helix_mk_atmost(ctx.ref(), sz, _args, int(k)), ctx)
    return _pb_linear_sum(lits, [1] * len(lits), ctx) <= IntVal(k, ctx)


def AtLeast(*args):
    """Pseudo-Boolean at-least-k constraint `AtLeast(b1, ..., bn, k)`."""
    args = _get_args(args)
    _hx_assert(len(args) >= 2, "AtLeast expects at least one Boolean and integer k")
    k = args[-1]
    _hx_assert(_is_int(k), "Integer bound k expected")
    lits = args[:-1]
    ctx = _get_ctx(_ctx_from_ast_arg_list(lits))
    if k <= 0:
        return BoolVal(True, ctx)
    if k <= 0xFFFFFFFF:
        lits = _coerce_expr_list(lits, ctx)
        _args, sz = _to_ast_array(lits)
        return BoolRef(Helix_mk_atleast(ctx.ref(), sz, _args, int(k)), ctx)
    return _pb_linear_sum(lits, [1] * len(lits), ctx) >= IntVal(k, ctx)


def _unpack_pb(pairs, ctx=None):
    pairs = list(_get_args_ast_list(pairs))
    if not pairs:
        return _get_ctx(ctx), [], []
    lits, coeffs = [], []
    for a, b in pairs:
        if _is_int(a) and not _is_int(b):
            a, b = b, a
        _hx_assert(_is_int(b), "Integer coefficient expected in PB constraint")
        lits.append(a)
        coeffs.append(b)
    c = _get_ctx(_ctx_from_ast_arg_list(lits, ctx))
    return c, lits, coeffs


def PbLe(args, k, ctx=None):
    """Pseudo-Boolean constraint `sum(c_i * b_i) <= k`."""
    _hx_assert(_is_int(k), "Integer bound k expected")
    c, lits, coeffs = _unpack_pb(args, ctx)
    if not lits:
        return BoolVal(0 <= k, c)
    if _fits_c_int(k) and all(_fits_c_int(w) for w in coeffs):
        lits = _coerce_expr_list(lits, c)
        _args, sz = _to_ast_array(lits)
        _coeffs = (ctypes.c_int * sz)(*[int(w) for w in coeffs])
        return BoolRef(Helix_mk_pble(c.ref(), sz, _args, _coeffs, int(k)), c)
    return _pb_linear_sum(lits, coeffs, c) <= IntVal(k, c)


def PbGe(args, k, ctx=None):
    """Pseudo-Boolean constraint `sum(c_i * b_i) >= k`."""
    _hx_assert(_is_int(k), "Integer bound k expected")
    c, lits, coeffs = _unpack_pb(args, ctx)
    if not lits:
        return BoolVal(0 >= k, c)
    if _fits_c_int(k) and all(_fits_c_int(w) for w in coeffs):
        lits = _coerce_expr_list(lits, c)
        _args, sz = _to_ast_array(lits)
        _coeffs = (ctypes.c_int * sz)(*[int(w) for w in coeffs])
        return BoolRef(Helix_mk_pbge(c.ref(), sz, _args, _coeffs, int(k)), c)
    return _pb_linear_sum(lits, coeffs, c) >= IntVal(k, c)


def PbEq(args, k, ctx=None):
    """Pseudo-Boolean constraint `sum(c_i * b_i) == k`."""
    _hx_assert(_is_int(k), "Integer bound k expected")
    c, lits, coeffs = _unpack_pb(args, ctx)
    if not lits:
        return BoolVal(0 == k, c)
    if _fits_c_int(k) and all(_fits_c_int(w) for w in coeffs):
        lits = _coerce_expr_list(lits, c)
        _args, sz = _to_ast_array(lits)
        _coeffs = (ctypes.c_int * sz)(*[int(w) for w in coeffs])
        return BoolRef(Helix_mk_pbeq(c.ref(), sz, _args, _coeffs, int(k)), c)
    return _pb_linear_sum(lits, coeffs, c) == IntVal(k, c)


def solve(*args, **keywords):
    """Convenience helper: solve constraints and print a model (or 'no solution')."""
    show = keywords.pop("show", False)
    ctx = _ctx_from_ast_arg_list(_get_args(args))
    s = Solver(ctx=ctx)
    if keywords:
        s.set(**keywords)
    s.add(*args)
    if show:
        print(s)
    r = s.check()
    if r == unsat:
        print("no solution")
    elif r == unknown:
        print("failed to solve")
    else:
        print(s.model())


def solve_using(s, *args, **keywords):
    """Convenience helper: solve constraints using solver `s`."""
    show = keywords.pop("show", False)
    _hx_assert(isinstance(s, Solver), "Solver expected")
    if keywords:
        s.set(**keywords)
    s.add(*args)
    if show:
        print("Problem:")
        print(s)
    r = s.check()
    if r == unsat:
        print("no solution")
    elif r == unknown:
        print("failed to solve")
    else:
        if show:
            print("Solution:")
        print(s.model())


def prove(claim, show=False, **keywords):
    """Convenience helper: try to prove `claim` by checking `Not(claim)`."""
    _hx_assert(is_bool(claim), "Helix Boolean expression expected")
    s = Solver(ctx=claim.ctx)
    if keywords:
        s.set(**keywords)
    s.add(Not(claim))
    if show:
        print(s)
    r = s.check()
    if r == unsat:
        print("proved")
    elif r == unknown:
        print("failed to prove")
    else:
        print("counterexample")
        print(s.model())


def _dict2sarray(sorts, ctx):
    if not sorts:
        return 0, (Symbol * 0)(), (Sort * 0)()
    sz = len(sorts)
    _names = (Symbol * sz)()
    _sorts = (Sort * sz)()
    for i, (k, v) in enumerate(sorts.items()):
        _hx_assert(isinstance(k, str) and is_sort(v), "Sort map must map str -> SortRef")
        _names[i] = to_symbol(k, ctx)
        _sorts[i] = v.ast
    return sz, _names, _sorts


def _dict2darray(decls, ctx):
    if not decls:
        return 0, (Symbol * 0)(), (FuncDecl * 0)(), []
    sz = len(decls)
    _names = (Symbol * sz)()
    _decls = (FuncDecl * sz)()
    keep = []
    for i, (k, v) in enumerate(decls.items()):
        _hx_assert(isinstance(k, str) and (is_func_decl(v) or is_const(v)), "Decl map must map str -> FuncDeclRef|const")
        _names[i] = to_symbol(k, ctx)
        d = v.decl() if is_const(v) else v
        keep.append(d)
        _decls[i] = d.ast
    return sz, _names, _decls, keep


class ParserContext:
    """Incremental SMT-LIB2 parser context preserving declared sorts and functions."""

    def __init__(self, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.pctx = Helix_mk_parser_context(self.ctx.ref())
        Helix_parser_context_inc_ref(self.ctx.ref(), self.pctx)

    def __del__(self):
        if (
            getattr(self, "ctx", None) is not None
            and self.ctx.ref() is not None
            and self.pctx is not None
            and Helix_parser_context_dec_ref is not None
        ):
            Helix_parser_context_dec_ref(self.ctx.ref(), self.pctx)
            self.pctx = None

    def add_sort(self, sort):
        _hx_assert(is_sort(sort), "Helix sort expected")
        Helix_parser_context_add_sort(self.ctx.ref(), self.pctx, sort.ast)

    def add_decl(self, decl):
        if is_const(decl):
            decl = decl.decl()
        _hx_assert(is_func_decl(decl), "Helix declaration expected")
        Helix_parser_context_add_decl(self.ctx.ref(), self.pctx, decl.ast)

    def from_string(self, s):
        return AstVector(Helix_parser_context_from_string(self.ctx.ref(), self.pctx, str(s)), self.ctx)


def parse_smt2_string(s, sorts=None, decls=None, ctx=None):
    """Parse SMT-LIB2 script string `s`, returning asserted formulas as an `AstVector`."""
    ctx = _get_ctx(ctx)
    if not sorts and not decls:
        return AstVector(Helix_parse_smtlib2_string(ctx.ref(), str(s)), ctx)
    ssz, snames, ssorts = _dict2sarray(sorts, ctx)
    dsz, dnames, ddecls, _keep = _dict2darray(decls, ctx)
    return AstVector(
        Helix_parse_smtlib2_string_with_decls(ctx.ref(), str(s), ssz, snames, ssorts, dsz, dnames, ddecls),
        ctx,
    )


def parse_smt2_file(f, sorts=None, decls=None, ctx=None):
    """Parse SMT-LIB2 file `f`, returning asserted formulas as an `AstVector`."""
    ctx = _get_ctx(ctx)
    if not sorts and not decls:
        return AstVector(Helix_parse_smtlib2_file(ctx.ref(), str(f)), ctx)
    ssz, snames, ssorts = _dict2sarray(sorts, ctx)
    dsz, dnames, ddecls, _keep = _dict2darray(decls, ctx)
    return AstVector(
        Helix_parse_smtlib2_file_with_decls(ctx.ref(), str(f), ssz, snames, ssorts, dsz, dnames, ddecls),
        ctx,
    )


# =========================================================================
# Optimization Modulo Theories (Optimize / OptimizeObjective)
# =========================================================================


class OptimizeObjective:
    """Handle for an objective added via `Optimize.maximize()`, `minimize()`, or `add_soft()`."""

    def __init__(self, opt, idx: int, is_max: bool):
        self._opt = opt
        self._idx = int(idx)
        self._is_max = bool(is_max)

    def lower(self):
        """Return the lower bound of the objective from the last `check()`."""
        opt = self._opt
        return _to_expr_ref(Helix_optimize_get_lower(opt.ctx.ref(), opt.optimize, self._idx), opt.ctx)

    def upper(self):
        """Return the upper bound of the objective from the last `check()`."""
        opt = self._opt
        return _to_expr_ref(Helix_optimize_get_upper(opt.ctx.ref(), opt.optimize, self._idx), opt.ctx)

    def lower_values(self):
        """Return the lower bound as `[inf_coeff, finite, eps_coeff]` (`a*oo + b + c*epsilon`)."""
        opt = self._opt
        return AstVector(Helix_optimize_get_lower_as_vector(opt.ctx.ref(), opt.optimize, self._idx), opt.ctx)

    def upper_values(self):
        """Return the upper bound as `[inf_coeff, finite, eps_coeff]` (`a*oo + b + c*epsilon`)."""
        opt = self._opt
        return AstVector(Helix_optimize_get_upper_as_vector(opt.ctx.ref(), opt.optimize, self._idx), opt.ctx)

    def value(self):
        """Return the optimal value (`upper()` for maximize, `lower()` for minimize/add_soft)."""
        return self.upper() if self._is_max else self.lower()

    def __str__(self):
        return f"{self._idx}:{self._is_max}"


class _OptOnModelState:
    __slots__ = ("__weakref__", "on_model", "mdl")

    def __init__(self, on_model, mdl):
        self.on_model = on_model
        self.mdl = mdl


_OPT_ON_MODEL_LOCK = threading.Lock()
_OPT_ON_MODEL_PTR_MASK = (1 << (ctypes.sizeof(ctypes.c_void_p) * 8)) - 1
_OPT_ON_MODEL_NEXT_TOKEN = 1
_OPT_ON_MODEL_REGISTRY = {}
_OPT_ON_MODEL_CB = None


def _make_opt_on_model_cleanup(tok, reg, lock):
    def _cleanup(ref):
        with lock:
            if reg.get(tok) is ref:
                reg.pop(tok, None)

    return _cleanup


def _register_opt_on_model_state(state):
    global _OPT_ON_MODEL_NEXT_TOKEN
    with _OPT_ON_MODEL_LOCK:
        token = _OPT_ON_MODEL_NEXT_TOKEN
        while token == 0 or token in _OPT_ON_MODEL_REGISTRY:
            token = (token + 1) & _OPT_ON_MODEL_PTR_MASK
        next_tok = (token + 1) & _OPT_ON_MODEL_PTR_MASK
        _OPT_ON_MODEL_NEXT_TOKEN = 1 if next_tok == 0 else next_tok
        ref = weakref.ref(
            state,
            _make_opt_on_model_cleanup(token, _OPT_ON_MODEL_REGISTRY, _OPT_ON_MODEL_LOCK),
        )
        _OPT_ON_MODEL_REGISTRY[token] = ref
        return token, ref


def _unregister_opt_on_model_token(token, ref):
    if token is None:
        return
    reg = _OPT_ON_MODEL_REGISTRY
    lock = _OPT_ON_MODEL_LOCK
    if reg is None:
        return
    if lock is not None:
        with lock:
            if reg.get(token) is ref:
                reg.pop(token, None)
    elif reg.get(token) is ref:
        reg.pop(token, None)


def _opt_on_model_dispatch(user_ctx):
    if user_ctx is None:
        return
    reg = _OPT_ON_MODEL_REGISTRY
    lock = _OPT_ON_MODEL_LOCK
    if reg is None:
        return
    if lock is not None:
        with lock:
            ref = reg.get(user_ctx)
            state = ref() if ref is not None else None
    else:
        ref = reg.get(user_ctx)
        state = ref() if ref is not None else None
    if state is not None:
        state.on_model(state.mdl)


def _get_opt_on_model_cb():
    global _OPT_ON_MODEL_CB
    cb = _OPT_ON_MODEL_CB
    if cb is None:
        with _OPT_ON_MODEL_LOCK:
            cb = _OPT_ON_MODEL_CB
            if cb is None:
                cb = MODEL_EH_CB(_opt_on_model_dispatch)
                _OPT_ON_MODEL_CB = cb
    return cb


class Optimize(HelixPPObject):
    """OMT / MaxSMT optimizer supporting `maximize`, `minimize`, `add_soft`, and lex/box/pareto."""

    def __init__(self, optimize=None, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.optimize = None
        self._on_model_token = None
        self._on_model_ref = None
        self._on_model_state = None
        self.optimize = Helix_mk_optimize(self.ctx.ref()) if optimize is None else optimize
        Helix_optimize_inc_ref(self.ctx.ref(), self.optimize)

    def __del__(self):
        old_token = getattr(self, "_on_model_token", None)
        old_ref = getattr(self, "_on_model_ref", None)
        self._on_model_token = None
        self._on_model_ref = None
        if old_token is not None:
            reg = _OPT_ON_MODEL_REGISTRY
            lock = _OPT_ON_MODEL_LOCK
            if reg is not None:
                if lock is not None:
                    with lock:
                        if reg.get(old_token) is old_ref:
                            reg.pop(old_token, None)
                elif reg.get(old_token) is old_ref:
                    reg.pop(old_token, None)
        self._on_model_state = None
        # Only call Helix_optimize_dec_ref from __del__ so concurrent GC on
        # another thread remains protected by Helix_enable_concurrent_dec_ref;
        # the C++ optimize_ref destructor clears the handler on the owner thread.
        ctx = getattr(self, "ctx", None)
        opt = getattr(self, "optimize", None)
        if (
            ctx is not None
            and ctx.ref() is not None
            and opt is not None
            and Helix_optimize_dec_ref is not None
        ):
            Helix_optimize_dec_ref(ctx.ref(), opt)
            self.optimize = None

    def __copy__(self):
        return self.translate(self.ctx)

    def __deepcopy__(self, memo=None):
        return self.translate(self.ctx)

    def __enter__(self):
        self.push()
        return self

    def __exit__(self, *exc_info):
        self.pop()

    def set(self, *args, **keys):
        """Set optimizer options (e.g. `priority='box'`, `priority='pareto'`, `maxsat_engine='linear'`)."""
        p = args2params(args, keys, self.ctx)
        Helix_optimize_set_params(self.ctx.ref(), self.optimize, p.params)

    def help(self):
        print(Helix_optimize_get_help(self.ctx.ref(), self.optimize))

    def param_descrs(self):
        return ParamDescrsRef(Helix_optimize_get_param_descrs(self.ctx.ref(), self.optimize), self.ctx)

    def assert_exprs(self, *args):
        args = _get_args(args)
        bs = BoolSort(self.ctx)
        for arg in args:
            if isinstance(arg, (Goal, AstVector)):
                for f in arg:
                    Helix_optimize_assert(self.ctx.ref(), self.optimize, f.as_ast())
            else:
                a = bs.cast(arg)
                Helix_optimize_assert(self.ctx.ref(), self.optimize, a.as_ast())

    def add(self, *args):
        self.assert_exprs(*args)

    def __iadd__(self, fml):
        self.add(fml)
        return self

    def assert_and_track(self, a, p):
        if isinstance(p, str):
            p = Bool(p, self.ctx)
        a = BoolSort(self.ctx).cast(a)
        _hx_assert(isinstance(p, BoolRef) and is_const(p), "Tracking literal must be a Boolean constant or string")
        Helix_optimize_assert_and_track(self.ctx.ref(), self.optimize, a.as_ast(), p.as_ast())

    def add_soft(self, arg, weight="1", id=None):
        """Add a weighted soft constraint (penalty paid if violated). Groups share `id`."""
        if _is_int(weight):
            weight = str(weight)
        elif isinstance(weight, float):
            weight = f"{weight:.12g}"
        elif isinstance(weight, Fraction):
            weight = f"{weight.numerator}/{weight.denominator}"
        _hx_assert(isinstance(weight, str), "weight should be an int, float, Fraction, or str")
        gid = to_symbol("" if id is None else id, self.ctx)

        def _asoft(a):
            a = BoolSort(self.ctx).cast(a)
            idx = Helix_optimize_assert_soft(self.ctx.ref(), self.optimize, a.as_ast(), weight, gid)
            return OptimizeObjective(self, idx, is_max=False)

        if isinstance(arg, (list, tuple)):
            return [_asoft(a) for a in arg]
        return _asoft(arg)

    def maximize(self, arg):
        _hx_assert(is_expr(arg), "Helix expression expected")
        return OptimizeObjective(self, Helix_optimize_maximize(self.ctx.ref(), self.optimize, arg.as_ast()), is_max=True)

    def minimize(self, arg):
        _hx_assert(is_expr(arg), "Helix expression expected")
        return OptimizeObjective(self, Helix_optimize_minimize(self.ctx.ref(), self.optimize, arg.as_ast()), is_max=False)

    def set_initial_value(self, var, value):
        value = var.sort().cast(value)
        Helix_optimize_set_initial_value(self.ctx.ref(), self.optimize, var.as_ast(), value.as_ast())

    def push(self):
        Helix_optimize_push(self.ctx.ref(), self.optimize)

    def pop(self):
        Helix_optimize_pop(self.ctx.ref(), self.optimize)

    def check(self, *assumptions):
        assumptions = _get_args(assumptions)
        bs = BoolSort(self.ctx)
        casted = [bs.cast(a) for a in assumptions]
        num = len(casted)
        _assumps = (Ast * num)(*[a.as_ast() for a in casted])
        return CheckSatResult(Helix_optimize_check(self.ctx.ref(), self.optimize, num, _assumps))

    def reason_unknown(self) -> str:
        return Helix_optimize_get_reason_unknown(self.ctx.ref(), self.optimize)

    def model(self):
        raw = Helix_optimize_get_model(self.ctx.ref(), self.optimize)
        if not raw or raw.value is None:
            raise HelixException("model is not available")
        return ModelRef(raw, self.ctx)

    def box_model(self, obj):
        """Return the per-objective optimal witness model from the last `box` `check()`."""
        idx = obj._idx if isinstance(obj, OptimizeObjective) else int(obj)
        raw = Helix_optimize_get_box_model(self.ctx.ref(), self.optimize, idx)
        if not raw or raw.value is None:
            raise HelixException("box model is not available")
        return ModelRef(raw, self.ctx)

    def set_on_model(self, on_model):
        """Register a callback `on_model(model)` invoked on each improving model (or `None` to clear)."""
        if on_model is None:
            Helix_optimize_register_model_eh(self.ctx.ref(), self.optimize, None, None, None)
            old_token = self._on_model_token
            old_ref = self._on_model_ref
            self._on_model_token = None
            self._on_model_ref = None
            _unregister_opt_on_model_token(old_token, old_ref)
            self._on_model_state = None
            return
        _hx_assert(callable(on_model), "callable expected")
        mdl = ModelRef(Helix_mk_model(self.ctx.ref()), self.ctx)
        state = _OptOnModelState(on_model, mdl)
        cb = _get_opt_on_model_cb()
        token, ref = _register_opt_on_model_state(state)
        try:
            Helix_optimize_register_model_eh(
                self.ctx.ref(), self.optimize, mdl.model, ctypes.c_void_p(token), cb
            )
        except BaseException:
            _unregister_opt_on_model_token(token, ref)
            raise
        old_token = self._on_model_token
        old_ref = self._on_model_ref
        self._on_model_token = token
        self._on_model_ref = ref
        _unregister_opt_on_model_token(old_token, old_ref)
        self._on_model_state = state

    def unsat_core(self):
        return AstVector(Helix_optimize_get_unsat_core(self.ctx.ref(), self.optimize), self.ctx)

    def lower(self, obj):
        _hx_assert(isinstance(obj, OptimizeObjective), "OptimizeObjective handle expected")
        return obj.lower()

    def upper(self, obj):
        _hx_assert(isinstance(obj, OptimizeObjective), "OptimizeObjective handle expected")
        return obj.upper()

    def lower_values(self, obj):
        _hx_assert(isinstance(obj, OptimizeObjective), "OptimizeObjective handle expected")
        return obj.lower_values()

    def upper_values(self, obj):
        _hx_assert(isinstance(obj, OptimizeObjective), "OptimizeObjective handle expected")
        return obj.upper_values()

    def assertions(self):
        return AstVector(Helix_optimize_get_assertions(self.ctx.ref(), self.optimize), self.ctx)

    def objectives(self):
        return AstVector(Helix_optimize_get_objectives(self.ctx.ref(), self.optimize), self.ctx)

    def statistics(self):
        return Statistics(Helix_optimize_get_statistics(self.ctx.ref(), self.optimize), self.ctx)

    def from_string(self, s):
        Helix_optimize_from_string(self.ctx.ref(), self.optimize, str(s))

    def from_file(self, filename):
        Helix_optimize_from_file(self.ctx.ref(), self.optimize, str(filename))

    def sexpr(self) -> str:
        return Helix_optimize_to_string(self.ctx.ref(), self.optimize)

    def __repr__(self):
        return self.sexpr()

    def translate(self, target):
        _hx_assert(isinstance(target, Context), "Context expected")
        return Optimize(Helix_optimize_translate(self.ctx.ref(), self.optimize, target.ref()), target)


class Fixedpoint(HelixPPObject):
    """Constrained Horn Clause (CHC) / Fixedpoint solver supporting CEGAR, Symex, and Spacer-PDR."""

    def __init__(self, fixedpoint=None, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.fixedpoint = None
        self.vars = []
        self.fixedpoint = Helix_mk_fixedpoint(self.ctx.ref()) if fixedpoint is None else fixedpoint
        Helix_fixedpoint_inc_ref(self.ctx.ref(), self.fixedpoint)

    def __del__(self):
        ctx = getattr(self, "ctx", None)
        fp = getattr(self, "fixedpoint", None)
        if (
            ctx is not None
            and ctx.ref() is not None
            and fp is not None
            and Helix_fixedpoint_dec_ref is not None
        ):
            Helix_fixedpoint_dec_ref(ctx.ref(), fp)
            self.fixedpoint = None

    def __enter__(self):
        self.push()
        return self

    def __exit__(self, *exc_info):
        self.pop()

    def set(self, *args, **keys):
        """Set fixedpoint parameters (e.g. `engine='cegar'`, `engine='spacer'`, `timeout=5000`)."""
        p = args2params(args, keys, self.ctx)
        Helix_fixedpoint_set_params(self.ctx.ref(), self.fixedpoint, p.params)

    def help(self):
        print(Helix_fixedpoint_get_help(self.ctx.ref(), self.fixedpoint))

    def param_descrs(self):
        return ParamDescrsRef(Helix_fixedpoint_get_param_descrs(self.ctx.ref(), self.fixedpoint), self.ctx)

    def push(self):
        Helix_fixedpoint_push(self.ctx.ref(), self.fixedpoint)

    def pop(self):
        Helix_fixedpoint_pop(self.ctx.ref(), self.fixedpoint)

    def register_relation(self, *relations):
        """Register uninterpreted Boolean predicates as Horn relations."""
        relations = _get_args(relations)
        for f in relations:
            if isinstance(f, ExprRef) and is_app(f) and f.num_args() == 0:
                f = f.decl()
            _hx_assert(isinstance(f, FuncDeclRef), "Function declaration expected")
            Helix_fixedpoint_register_relation(self.ctx.ref(), self.fixedpoint, f.ast)

    def declare_var(self, *vars):
        """Declare constants as implicitly universally quantified variables in rules and existentially in queries."""
        vars = _get_args(vars)
        for v in vars:
            _hx_assert(isinstance(v, ExprRef), "Helix expression expected")
            if not any(v.eq(existing) for existing in self.vars):
                self.vars.append(v)

    def abstract(self, f, is_forall=True):
        if not self.vars:
            return f
        return ForAll(self.vars, f) if is_forall else Exists(self.vars, f)

    def add_rule(self, head, body=None, name=None):
        """Add a Horn rule `body => head` (or fact `head` if `body` is None)."""
        bs = BoolSort(self.ctx)
        h = bs.cast(head)
        if body is None:
            r = h
        elif isinstance(body, (list, tuple)):
            b = And(*[bs.cast(x) for x in body]) if len(body) > 0 else BoolVal(True, self.ctx)
            r = Implies(b, h)
        else:
            r = Implies(bs.cast(body), h)
        if self.vars and not (is_quantifier(r) and r.is_forall()):
            r = ForAll(self.vars, r)
        sym = to_symbol(name, self.ctx) if name is not None else None
        Helix_fixedpoint_add_rule(self.ctx.ref(), self.fixedpoint, r.as_ast(), sym)

    def rule(self, head, body=None, name=None):
        self.add_rule(head, body=body, name=name)

    def update_rule(self, head, body, name):
        bs = BoolSort(self.ctx)
        h = bs.cast(head)
        if body is None:
            r = h
        elif isinstance(body, (list, tuple)):
            b = And(*[bs.cast(x) for x in body]) if len(body) > 0 else BoolVal(True, self.ctx)
            r = Implies(b, h)
        else:
            r = Implies(bs.cast(body), h)
        if self.vars and not (is_quantifier(r) and r.is_forall()):
            r = ForAll(self.vars, r)
        sym = to_symbol(name, self.ctx) if name is not None else None
        Helix_fixedpoint_update_rule(self.ctx.ref(), self.fixedpoint, r.as_ast(), sym)

    def fact(self, head, name=None):
        """Add a Horn fact (either a relation application `P(0, 1)` or `(P, [args])`)."""
        if isinstance(head, tuple) and len(head) == 2 and isinstance(head[0], FuncDeclRef):
            self.add_fact(head[0], head[1])
            return
        self.add_rule(head, body=None, name=name)

    def add_fact(self, r, *args):
        """Add a ground fact for relation `r` with explicit arguments."""
        args = _get_args(args)
        _hx_assert(isinstance(r, FuncDeclRef), "Function declaration expected")
        _hx_assert(len(args) == r.arity(), "Argument count mismatch with relation arity")
        casted = [r.domain(i).cast(args[i]) for i in range(len(args))]
        arr = (Ast * len(casted))(*[a.as_ast() for a in casted])
        Helix_fixedpoint_add_fact_ast(self.ctx.ref(), self.fixedpoint, r.ast, len(casted), arr)

    def assert_exprs(self, *args):
        args = _get_args(args)
        bs = BoolSort(self.ctx)
        for arg in args:
            if isinstance(arg, (Goal, AstVector)):
                for f in arg:
                    Helix_fixedpoint_assert(self.ctx.ref(), self.fixedpoint, f.as_ast())
            else:
                a = bs.cast(arg)
                Helix_fixedpoint_assert(self.ctx.ref(), self.fixedpoint, a.as_ast())

    def add(self, *args):
        self.assert_exprs(*args)

    def query(self, *query):
        """Query derivability: returns `sat` if derivable (CEX exists), `unsat` if safe (invariant exists)."""
        query = _get_args(query)
        _hx_assert(len(query) >= 1, "At least one query argument expected")
        if all(isinstance(q, FuncDeclRef) for q in query):
            arr = (FuncDecl * len(query))(*[q.ast for q in query])
            return CheckSatResult(Helix_fixedpoint_query_relations(self.ctx.ref(), self.fixedpoint, len(query), arr))
        bs = BoolSort(self.ctx)
        q = And(*[bs.cast(x) for x in query]) if len(query) > 1 else bs.cast(query[0])
        if self.vars and not is_quantifier(q):
            q = Exists(self.vars, q)
        return CheckSatResult(Helix_fixedpoint_query(self.ctx.ref(), self.fixedpoint, q.as_ast()))

    def query_relations(self, *relations):
        relations = _get_args(relations)
        arr = (FuncDecl * len(relations))(*[r.ast for r in relations])
        return CheckSatResult(Helix_fixedpoint_query_relations(self.ctx.ref(), self.fixedpoint, len(relations), arr))

    def get_answer(self):
        return _to_expr_ref(Helix_fixedpoint_get_answer(self.ctx.ref(), self.fixedpoint), self.ctx)

    def get_reason_unknown(self) -> str:
        return Helix_fixedpoint_get_reason_unknown(self.ctx.ref(), self.fixedpoint)

    def reason_unknown(self) -> str:
        return self.get_reason_unknown()

    def get_num_levels(self, pred) -> int:
        _hx_assert(isinstance(pred, FuncDeclRef), "Function declaration expected")
        return int(Helix_fixedpoint_get_num_levels(self.ctx.ref(), self.fixedpoint, pred.ast))

    def get_cover_delta(self, level, pred):
        _hx_assert(isinstance(pred, FuncDeclRef), "Function declaration expected")
        return _to_expr_ref(Helix_fixedpoint_get_cover_delta(self.ctx.ref(), self.fixedpoint, int(level), pred.ast), self.ctx)

    def add_cover(self, level, pred, property):
        _hx_assert(isinstance(pred, FuncDeclRef), "Function declaration expected")
        p = BoolSort(self.ctx).cast(property)
        Helix_fixedpoint_add_cover(self.ctx.ref(), self.fixedpoint, int(level), pred.ast, p.as_ast())

    def get_rules(self):
        return AstVector(Helix_fixedpoint_get_rules(self.ctx.ref(), self.fixedpoint), self.ctx)

    def get_assertions(self):
        return AstVector(Helix_fixedpoint_get_assertions(self.ctx.ref(), self.fixedpoint), self.ctx)

    def statistics(self):
        return Statistics(Helix_fixedpoint_get_statistics(self.ctx.ref(), self.fixedpoint), self.ctx)

    def parse_string(self, s):
        return AstVector(Helix_fixedpoint_from_string(self.ctx.ref(), self.fixedpoint, str(s)), self.ctx)

    def parse_file(self, filename):
        return AstVector(Helix_fixedpoint_from_file(self.ctx.ref(), self.fixedpoint, str(filename)), self.ctx)

    def sexpr(self, *queries) -> str:
        queries = _get_args(queries)
        bs = BoolSort(self.ctx)
        qs = [bs.cast(q) for q in queries]
        arr = (Ast * len(qs))(*[q.as_ast() for q in qs]) if qs else None
        return Helix_fixedpoint_to_string(self.ctx.ref(), self.fixedpoint, len(qs), arr)

    def __repr__(self):
        return self.sexpr()


# =========================================================================
# User Propagator (Z3Py-compatible custom theory / search heuristic plugin)
# =========================================================================


class UserPropagateBase:
    """Base class for user-defined theory propagators and branching heuristics.

    Attach to a `Solver` instance `s` via `super().__init__(s)`, override `push()`
    and `pop(num_scopes)` to maintain backtrackable state, and register callbacks
    with `add_fixed`, `add_final`, `add_eq`, `add_diseq`, `add_created`, and
    `add_decide`. Inside callbacks, emit justified consequences/conflicts via
    `propagate(conseq, ids, eqs=())` / `conflict(deps, eqs=())`, steer branching
    with `next_split(e, idx=0, phase=0)`, or dynamically watch expressions via
    `add(e)`.
    """

    def __init__(self, s, ctx=None):
        _hx_assert(s is None or isinstance(s, Solver), "Solver or None expected")
        self._solver_ref = weakref.ref(s) if s is not None else None
        self.ctx = s.ctx if s is not None else get_ctx(ctx)
        self.cb = None
        self._fixed_cb = None
        self._final_cb = None
        self._eq_cb = None
        self._diseq_cb = None
        self._created_cb = None
        self._decide_cb = None
        self._on_binding_cb = None

        def _push_tramp(_uctx, cb):
            self.cb = cb
            self.push()

        def _pop_tramp(_uctx, cb, num_scopes):
            self.cb = cb
            self.pop(int(num_scopes))

        def _fresh_tramp(_uctx, _new_ctx):
            return None

        self._push_cb = USER_PROP_PUSH_CB(_push_tramp)
        self._pop_cb = USER_PROP_POP_CB(_pop_tramp)
        self._fresh_cb = USER_PROP_FRESH_CB(_fresh_tramp)

        if s is not None:
            # Keep strong reference on Solver without creating a reference cycle.
            s._user_propagator = self
            Helix_solver_propagate_init(
                self.ctx.ref(),
                s.solver,
                None,
                self._push_cb,
                self._pop_cb,
                self._fresh_cb,
            )

    @property
    def solver(self):
        return self._solver_ref() if self._solver_ref is not None else None

    def ctx_ref(self):
        return self.ctx.ref()

    def push(self):
        """Called when the solver opens a new backtracking scope."""
        pass

    def pop(self, num_scopes):
        """Called when the solver backtracks `num_scopes` scopes."""
        pass

    def fresh(self, new_ctx):
        """Return a fresh propagator instance for a cloned context (optional)."""
        return self

    def add_fixed(self, fixed_eh):
        """Register `fixed_eh(expr, val)` invoked when a watched expression gets a fixed value."""
        if self.solver is None:
            return
        if fixed_eh is None:
            self._fixed_cb = None
            Helix_solver_propagate_fixed(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb, t_ptr, v_ptr):
            self.cb = cb
            et = _to_expr_ref(Ast(t_ptr), self.ctx)
            ev = _to_expr_ref(Ast(v_ptr), self.ctx)
            fixed_eh(et, ev)

        self._fixed_cb = USER_PROP_FIXED_CB(_tramp)
        Helix_solver_propagate_fixed(self.ctx.ref(), self.solver.solver, self._fixed_cb)

    def add_final(self, final_eh):
        """Register `final_eh()` invoked before the solver reports `sat`."""
        if self.solver is None:
            return
        if final_eh is None:
            self._final_cb = None
            Helix_solver_propagate_final(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb):
            self.cb = cb
            final_eh()

        self._final_cb = USER_PROP_FINAL_CB(_tramp)
        Helix_solver_propagate_final(self.ctx.ref(), self.solver.solver, self._final_cb)

    def add_eq(self, eq_eh):
        """Register `eq_eh(x, y)` invoked when two watched expressions become equal."""
        if self.solver is None:
            return
        if eq_eh is None:
            self._eq_cb = None
            Helix_solver_propagate_eq(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb, lx_ptr, ly_ptr):
            self.cb = cb
            ex = _to_expr_ref(Ast(lx_ptr), self.ctx)
            ey = _to_expr_ref(Ast(ly_ptr), self.ctx)
            eq_eh(ex, ey)

        self._eq_cb = USER_PROP_EQ_CB(_tramp)
        Helix_solver_propagate_eq(self.ctx.ref(), self.solver.solver, self._eq_cb)

    def add_diseq(self, diseq_eh):
        """Register `diseq_eh(x, y)` invoked when two watched expressions become distinct."""
        if self.solver is None:
            return
        if diseq_eh is None:
            self._diseq_cb = None
            Helix_solver_propagate_diseq(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb, lx_ptr, ly_ptr):
            self.cb = cb
            ex = _to_expr_ref(Ast(lx_ptr), self.ctx)
            ey = _to_expr_ref(Ast(ly_ptr), self.ctx)
            diseq_eh(ex, ey)

        self._diseq_cb = USER_PROP_EQ_CB(_tramp)
        Helix_solver_propagate_diseq(self.ctx.ref(), self.solver.solver, self._diseq_cb)

    def add_created(self, created_eh):
        """Register `created_eh(app)` invoked when a custom function declared via `declare_fun` is created."""
        if self.solver is None:
            return
        if created_eh is None:
            self._created_cb = None
            Helix_solver_propagate_created(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb, t_ptr):
            self.cb = cb
            et = _to_expr_ref(Ast(t_ptr), self.ctx)
            created_eh(et)

        self._created_cb = USER_PROP_CREATED_CB(_tramp)
        Helix_solver_propagate_created(self.ctx.ref(), self.solver.solver, self._created_cb)

    def add_decide(self, decide_eh):
        """Register `decide_eh(expr, idx, is_pos)` invoked to customize CDCL branching."""
        if self.solver is None:
            return
        if decide_eh is None:
            self._decide_cb = None
            Helix_solver_propagate_decide(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb, t_ptr, idx, is_pos):
            self.cb = cb
            et = _to_expr_ref(Ast(t_ptr), self.ctx)
            decide_eh(et, int(idx), bool(is_pos))

        self._decide_cb = USER_PROP_DECIDE_CB(_tramp)
        Helix_solver_propagate_decide(self.ctx.ref(), self.solver.solver, self._decide_cb)

    def add_on_binding(self, on_binding_eh):
        """Register `on_binding_eh(q, inst) -> bool` invoked before a quantifier instantiation is asserted."""
        if self.solver is None:
            return
        if on_binding_eh is None:
            self._on_binding_cb = None
            Helix_solver_propagate_on_binding(self.ctx.ref(), self.solver.solver, None)
            return

        def _tramp(_uctx, cb, q_ptr, inst_ptr):
            self.cb = cb
            eq = _to_expr_ref(Ast(q_ptr), self.ctx)
            ei = _to_expr_ref(Ast(inst_ptr), self.ctx)
            return bool(on_binding_eh(eq, ei))

        self._on_binding_cb = USER_PROP_ON_BINDING_CB(_tramp)
        Helix_solver_propagate_on_binding(self.ctx.ref(), self.solver.solver, self._on_binding_cb)

    def add(self, e):
        """Register expression `e` to be watched by this propagator and return `e`."""
        _hx_assert(isinstance(e, ExprRef), "ExprRef expected")
        _hx_assert(e.ctx == self.ctx, "Context mismatch")
        if self.cb is not None:
            Helix_solver_propagate_register_cb(self.ctx.ref(), self.cb, e.as_ast())
        elif self.solver is not None:
            Helix_solver_propagate_register(self.ctx.ref(), self.solver.solver, e.as_ast())
        return e

    def propagate(self, e, ids, eqs=()):
        """Propagate Boolean consequence `e` justified by fixed expressions `ids` and equalities `eqs`."""
        _hx_assert(self.cb is not None, "propagate() must be called inside a user propagator callback")
        bs = BoolSort(self.ctx)
        conseq = bs.cast(e)
        fixed_list = list(ids) if ids is not None else []
        n_fixed = len(fixed_list)
        if n_fixed > 0:
            _fixed = (Ast * n_fixed)(*[x.as_ast() for x in fixed_list])
        else:
            _fixed = None

        eq_list = list(eqs) if eqs is not None else []
        n_eqs = len(eq_list)
        if n_eqs > 0:
            _lhs = (Ast * n_eqs)(*[pair[0].as_ast() for pair in eq_list])
            _rhs = (Ast * n_eqs)(*[pair[1].as_ast() for pair in eq_list])
        else:
            _lhs = None
            _rhs = None

        return Helix_solver_propagate_consequence(
            self.ctx.ref(),
            self.cb,
            n_fixed,
            _fixed,
            n_eqs,
            _lhs,
            _rhs,
            conseq.as_ast(),
        )

    def conflict(self, deps, eqs=()):
        """Emit a conflict clause justified by fixed expressions `deps` and equalities `eqs`."""
        return self.propagate(BoolVal(False, self.ctx), deps, eqs)

    def next_split(self, e, idx=0, phase=0):
        """Request the solver's next decision literal (`phase`: True/+1, False/-1, None/0)."""
        _hx_assert(self.cb is not None, "next_split() must be called inside a user propagator callback")
        if e is None:
            ast_e = None
        else:
            _hx_assert(isinstance(e, ExprRef), "ExprRef or None expected")
            ast_e = e.as_ast()
        if phase is True:
            c_phase = HELIX_L_TRUE
        elif phase is False:
            c_phase = HELIX_L_FALSE
        elif phase is None or phase == 0:
            c_phase = HELIX_L_UNDEF
        else:
            c_phase = HELIX_L_TRUE if int(phase) > 0 else HELIX_L_FALSE
        return Helix_solver_next_split(self.ctx.ref(), self.cb, ast_e, int(idx), int(c_phase))

    def declare_fun(self, name, *sig):
        """Declare a custom function symbol whose applications trigger the `created` callback."""
        if len(sig) == 2 and isinstance(sig[0], (list, tuple)) and isinstance(sig[1], SortRef):
            dom = list(sig[0])
            rng = sig[1]
        else:
            _hx_assert(len(sig) >= 1, "At least return sort required")
            dom = list(sig[:-1])
            rng = sig[-1]
        for s in dom:
            _hx_assert(isinstance(s, SortRef), "SortRef expected in domain")
            _hx_assert(s.ctx == self.ctx, "Context mismatch")
        _hx_assert(isinstance(rng, SortRef), "SortRef expected for range")
        _hx_assert(rng.ctx == self.ctx, "Context mismatch")
        n = len(dom)
        dom_arr = (Sort * n)(*[s.ast for s in dom]) if n > 0 else None
        sym = to_symbol(name, self.ctx)
        fd = Helix_solver_propagate_declare(self.ctx.ref(), sym, n, dom_arr, rng.ast)
        return FuncDeclRef(fd, self.ctx)


# =========================================================================
# Syntax-Guided Synthesis (SyGuS) API
# =========================================================================


class SynthResult:
    """Result of `SyGuS.check_synth()`: `synth_solution`, `synth_no_solution`, or `synth_unknown`."""

    def __init__(self, r):
        self.r = int(r)

    def __deepcopy__(self, memo=None):
        return SynthResult(self.r)

    def __eq__(self, other):
        return isinstance(other, SynthResult) and self.r == other.r

    def __ne__(self, other):
        return not self.__eq__(other)

    def __hash__(self):
        return hash(("SynthResult", self.r))

    def __repr__(self):
        if self.r == HELIX_SYNTH_SOLUTION:
            return "solution"
        if self.r == HELIX_SYNTH_NO_SOLUTION:
            return "infeasible"
        return "unknown"


synth_unknown = SynthResult(HELIX_SYNTH_UNKNOWN)
synth_solution = SynthResult(HELIX_SYNTH_SOLUTION)
synth_no_solution = SynthResult(HELIX_SYNTH_NO_SOLUTION)


class SyGuSGrammar(HelixPPObject):
    """Context-free grammar specification for `SyGuS` synthesis and `Solver.abduct()`."""

    def __init__(self, bound_vars=None, nts=None, ctx=None):
        bvars = list(bound_vars) if bound_vars is not None else []
        nt_list = list(nts) if nts is not None else []
        if ctx is None:
            if bvars and isinstance(bvars[0], ExprRef):
                ctx = bvars[0].ctx
            elif nt_list and isinstance(nt_list[0], ExprRef):
                ctx = nt_list[0].ctx
        self.ctx = _get_ctx(ctx)
        self.grammar = None
        for v in bvars:
            _hx_assert(isinstance(v, ExprRef), "ExprRef expected in bound_vars")
            _hx_assert(v.ctx == self.ctx, "Context mismatch")
        n = len(bvars)
        arr = (Ast * n)(*[v.as_ast() for v in bvars]) if n > 0 else None
        self.grammar = Helix_mk_sygus_grammar(self.ctx.ref(), n, arr)
        Helix_sygus_grammar_inc_ref(self.ctx.ref(), self.grammar)
        for nt in nt_list:
            self.add_nt(nt)

    def __del__(self):
        ctx = getattr(self, "ctx", None)
        g = getattr(self, "grammar", None)
        if (
            ctx is not None
            and ctx.ref() is not None
            and g is not None
            and Helix_sygus_grammar_dec_ref is not None
        ):
            Helix_sygus_grammar_dec_ref(ctx.ref(), g)
            self.grammar = None

    def add_nt(self, nt):
        """Register nonterminal placeholder expression `nt` (first added is start NT)."""
        _hx_assert(isinstance(nt, ExprRef), "ExprRef expected for nonterminal")
        _hx_assert(nt.ctx == self.ctx, "Context mismatch")
        return Helix_sygus_grammar_add_nt(self.ctx.ref(), self.grammar, nt.as_ast())

    def add_rule(self, nt, rule):
        """Add production rule `rule` to nonterminal `nt`."""
        _hx_assert(isinstance(nt, ExprRef), "ExprRef expected for nonterminal")
        _hx_assert(nt.ctx == self.ctx, "Context mismatch")
        r_expr = nt.sort().cast(rule)
        Helix_sygus_grammar_add_rule(self.ctx.ref(), self.grammar, nt.as_ast(), r_expr.as_ast())

    def add_rules(self, nt, rules):
        """Add multiple production rules to nonterminal `nt`."""
        for r in rules:
            self.add_rule(nt, r)

    def add_op_rule(self, nt, op_name, arg_nts):
        """Add an operator production rule `nt -> (op_name arg_nts...)` without eager simplification."""
        _hx_assert(isinstance(nt, ExprRef), "ExprRef expected for nonterminal")
        _hx_assert(nt.ctx == self.ctx, "Context mismatch")
        alist = list(arg_nts)
        for a in alist:
            _hx_assert(isinstance(a, ExprRef), "ExprRef expected for child nonterminal")
            _hx_assert(a.ctx == self.ctx, "Context mismatch")
        n = len(alist)
        arr = (Ast * n)(*[a.as_ast() for a in alist]) if n > 0 else None
        Helix_sygus_grammar_add_op_rule(self.ctx.ref(), self.grammar, nt.as_ast(), str(op_name), n, arr)

    def add_any_constant(self, nt):
        """Add `(Constant <sort>)` production rule to nonterminal `nt`."""
        _hx_assert(isinstance(nt, ExprRef), "ExprRef expected for nonterminal")
        _hx_assert(nt.ctx == self.ctx, "Context mismatch")
        Helix_sygus_grammar_add_any_constant(self.ctx.ref(), self.grammar, nt.as_ast())

    def add_any_variable(self, nt):
        """Add `(Variable <sort>)` production rule to nonterminal `nt`."""
        _hx_assert(isinstance(nt, ExprRef), "ExprRef expected for nonterminal")
        _hx_assert(nt.ctx == self.ctx, "Context mismatch")
        Helix_sygus_grammar_add_any_variable(self.ctx.ref(), self.grammar, nt.as_ast())

    def sexpr(self) -> str:
        return Helix_sygus_grammar_to_string(self.ctx.ref(), self.grammar)

    def __repr__(self):
        return self.sexpr()


class SyGuS(HelixPPObject):
    """Syntax-Guided Synthesis (SyGuS-IF 2.1) solver supporting CEGIS, PBE, Unification, and CHC invariants."""

    def __init__(self, logic=None, ctx=None):
        self.ctx = _get_ctx(ctx)
        self.sygus = None
        if logic is not None:
            self.sygus = Helix_mk_sygus_for_logic(self.ctx.ref(), str(logic))
        else:
            self.sygus = Helix_mk_sygus(self.ctx.ref())
        Helix_sygus_inc_ref(self.ctx.ref(), self.sygus)

    def __del__(self):
        ctx = getattr(self, "ctx", None)
        sy = getattr(self, "sygus", None)
        if (
            ctx is not None
            and ctx.ref() is not None
            and sy is not None
            and Helix_sygus_dec_ref is not None
        ):
            Helix_sygus_dec_ref(ctx.ref(), sy)
            self.sygus = None

    def __enter__(self):
        self.push()
        return self

    def __exit__(self, *exc_info):
        self.pop()

    def set(self, *args, **keys):
        """Set SyGuS parameters (e.g. `check_synth_sol=True`, `sygus_max_size=6`, `timeout=5000`)."""
        p = args2params(args, keys, self.ctx)
        Helix_sygus_set_params(self.ctx.ref(), self.sygus, p.params)

    def declare_var(self, *args):
        """Declare universally quantified SyGuS variable(s).

        Accepts either `(name, sort)` returning a fresh `ExprRef`, or one or more
        existing `ExprRef` constants `declare_var(x, y)`.
        """
        if len(args) == 2 and isinstance(args[0], str) and isinstance(args[1], SortRef):
            _hx_assert(args[1].ctx == self.ctx, "Context mismatch")
            raw = Helix_sygus_declare_var(self.ctx.ref(), self.sygus, args[0], args[1].ast)
            return _to_expr_ref(raw, self.ctx)
        vs = _get_args(args)
        for v in vs:
            _hx_assert(isinstance(v, ExprRef), "ExprRef expected")
            _hx_assert(v.ctx == self.ctx, "Context mismatch")
            Helix_sygus_declare_var_ast(self.ctx.ref(), self.sygus, v.as_ast())
        return vs[0] if len(vs) == 1 else tuple(vs)

    def _extract_param_sorts(self, params):
        sorts = []
        for p in params:
            if isinstance(p, SortRef):
                _hx_assert(p.ctx == self.ctx, "Context mismatch")
                sorts.append(p)
            elif isinstance(p, ExprRef):
                _hx_assert(p.ctx == self.ctx, "Context mismatch")
                sorts.append(p.sort())
            else:
                raise HelixException("SortRef or ExprRef expected in params")
        return sorts

    def synth_fun(self, name, params, ret_sort, grammar=None):
        """Declare a function `name` to synthesize and return its `FuncDeclRef`."""
        _hx_assert(isinstance(ret_sort, SortRef), "SortRef expected for ret_sort")
        _hx_assert(ret_sort.ctx == self.ctx, "Context mismatch")
        sorts = self._extract_param_sorts(params)
        n = len(sorts)
        sarr = (Sort * n)(*[s.ast for s in sorts]) if n > 0 else None
        gram_ref = None
        if grammar is not None:
            _hx_assert(isinstance(grammar, SyGuSGrammar), "SyGuSGrammar expected")
            _hx_assert(grammar.ctx == self.ctx, "Context mismatch")
            gram_ref = grammar.grammar
        fd = Helix_sygus_synth_fun(
            self.ctx.ref(), self.sygus, str(name), n, sarr, ret_sort.ast, gram_ref
        )
        return FuncDeclRef(fd, self.ctx)

    def synth_inv(self, name, params, grammar=None):
        """Declare a Boolean invariant predicate `name` to synthesize and return its `FuncDeclRef`."""
        sorts = self._extract_param_sorts(params)
        n = len(sorts)
        sarr = (Sort * n)(*[s.ast for s in sorts]) if n > 0 else None
        gram_ref = None
        if grammar is not None:
            _hx_assert(isinstance(grammar, SyGuSGrammar), "SyGuSGrammar expected")
            _hx_assert(grammar.ctx == self.ctx, "Context mismatch")
            gram_ref = grammar.grammar
        fd = Helix_sygus_synth_inv(self.ctx.ref(), self.sygus, str(name), n, sarr, gram_ref)
        return FuncDeclRef(fd, self.ctx)

    def define_fun(self, name, params, body, ret_sort=None):
        """Define a helper/transition function (e.g. `pre`, `trans`, `post` for `add_inv_constraint`)."""
        plist = list(params)
        for p in plist:
            _hx_assert(isinstance(p, ExprRef), "ExprRef expected in define_fun params")
            _hx_assert(p.ctx == self.ctx, "Context mismatch")
        b_expr = ret_sort.cast(body) if ret_sort is not None else _py2expr(body, self.ctx)
        rs = ret_sort if ret_sort is not None else b_expr.sort()
        _hx_assert(rs.ctx == self.ctx, "Context mismatch")
        n = len(plist)
        parr = (Ast * n)(*[p.as_ast() for p in plist]) if n > 0 else None
        fd = Helix_sygus_define_fun(
            self.ctx.ref(), self.sygus, str(name), n, parr, rs.ast, b_expr.as_ast()
        )
        return FuncDeclRef(fd, self.ctx)

    def add_constraint(self, *args):
        """Add one or more Boolean synthesis constraints."""
        bs = BoolSort(self.ctx)
        for f in _get_args(args):
            e = bs.cast(f)
            Helix_sygus_add_constraint(self.ctx.ref(), self.sygus, e.as_ast())

    def add_assume(self, *args):
        """Add one or more Boolean synthesis assumptions."""
        bs = BoolSort(self.ctx)
        for f in _get_args(args):
            e = bs.cast(f)
            Helix_sygus_add_assume(self.ctx.ref(), self.sygus, e.as_ast())

    def add_inv_constraint(self, inv, pre, trans, post):
        """Add an invariant synthesis constraint `(inv-constraint inv pre trans post)`."""
        for fn in (inv, pre, trans, post):
            _hx_assert(isinstance(fn, FuncDeclRef), "FuncDeclRef expected")
            _hx_assert(fn.ctx == self.ctx, "Context mismatch")
        Helix_sygus_add_inv_constraint(
            self.ctx.ref(), self.sygus, inv.ast, pre.ast, trans.ast, post.ast
        )

    def push(self):
        Helix_sygus_push(self.ctx.ref(), self.sygus)

    def pop(self, num=1):
        Helix_sygus_pop(self.ctx.ref(), self.sygus, int(num))

    def reset(self):
        Helix_sygus_reset(self.ctx.ref(), self.sygus)

    def check_synth(self):
        """Run syntax-guided synthesis; returns `synth_solution`, `synth_no_solution`, or `synth_unknown`."""
        return SynthResult(Helix_sygus_check_synth(self.ctx.ref(), self.sygus))

    def check_synth_next(self):
        """Synthesize the next semantically distinct solution."""
        return SynthResult(Helix_sygus_check_synth_next(self.ctx.ref(), self.sygus))

    def num_solutions(self) -> int:
        return Helix_sygus_get_num_solutions(self.ctx.ref(), self.sygus)

    def solution(self, idx=0):
        """Return the synthesized body expression for solution `idx`."""
        raw = Helix_sygus_get_solution(self.ctx.ref(), self.sygus, int(idx))
        return _to_expr_ref(raw, self.ctx) if raw and raw.value else None

    def solution_string(self) -> str:
        """Return formatted `(define-fun ...)` solution string(s)."""
        return Helix_sygus_get_solution_string(self.ctx.ref(), self.sygus)


# =========================================================================
# Special Relations (Z3-compatible order & transitive-closure relations)
# =========================================================================


def PartialOrder(a, index=0):
    """Create the binary partial-order special relation `(_ partial-order index)` on sort `a`."""
    _hx_assert(isinstance(a, SortRef), "SortRef expected")
    return FuncDeclRef(Helix_mk_partial_order(a.ctx.ref(), a.ast, int(index)), a.ctx)


def LinearOrder(a, index=0):
    """Create the binary linear-order special relation `(_ linear-order index)` on sort `a`."""
    _hx_assert(isinstance(a, SortRef), "SortRef expected")
    return FuncDeclRef(Helix_mk_linear_order(a.ctx.ref(), a.ast, int(index)), a.ctx)


def PiecewiseLinearOrder(a, index=0):
    """Create the binary piecewise-linear-order special relation on sort `a`."""
    _hx_assert(isinstance(a, SortRef), "SortRef expected")
    return FuncDeclRef(Helix_mk_piecewise_linear_order(a.ctx.ref(), a.ast, int(index)), a.ctx)


def TreeOrder(a, index=0):
    """Create the binary tree-order special relation `(_ tree-order index)` on sort `a`."""
    _hx_assert(isinstance(a, SortRef), "SortRef expected")
    return FuncDeclRef(Helix_mk_tree_order(a.ctx.ref(), a.ast, int(index)), a.ctx)


def TransitiveClosure(f):
    """Create the transitive-closure special relation `(_ transitive-closure f)` of binary relation `f`."""
    _hx_assert(isinstance(f, FuncDeclRef), "FuncDeclRef expected")
    return FuncDeclRef(Helix_mk_transitive_closure(f.ctx.ref(), f.ast), f.ctx)
