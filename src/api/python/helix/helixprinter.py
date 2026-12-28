"""Pretty printer for Helix ASTs, models, solvers, goals, and containers.

Mirrors Z3's z3printer.py conventions (infix Python-style formatting,
configurable line-wrapping and truncation, and optional HTML output).
"""

import html
import io

from . import helix as _hx
from .helixconsts import *
from .helixtypes import HelixException

_PP = {
    "max_depth": 20,
    "max_args": 128,
    "min_depth": 10,
    "max_indent": 65,
    "max_lines": 200,
    "max_width": 80,
    "max_visited": 10000,
    "bounded": False,
    "rational_to_decimal": False,
    "precision": 10,
    "html_mode": False,
    "ellipses": "...",
}


def set_html_mode(flag=True):
    """Enable or disable HTML pretty-printing mode (for Jupyter notebooks)."""
    _PP["html_mode"] = bool(flag)


def in_html_mode():
    """Return True if HTML pretty-printing mode is enabled."""
    return bool(_PP["html_mode"])


is_html_mode = in_html_mode


def set_pp_option(k, v):
    """Set a pretty-printer option. Returns True if `k` is a recognized PP option."""
    if k in _PP:
        _PP[k] = v
        return True
    if k == "max_lines" or k == "max_width" or k == "max_depth" or k == "max_args":
        _PP[k] = v
        return True
    return False


def get_pp_option(k):
    """Return the current value of pretty-printer option `k`."""
    return _PP[k]


_OP_TO_STR = {
    HELIX_OP_TRUE: "True",
    HELIX_OP_FALSE: "False",
    HELIX_OP_EQ: "==",
    HELIX_OP_DISTINCT: "Distinct",
    HELIX_OP_ITE: "If",
    HELIX_OP_AND: "And",
    HELIX_OP_OR: "Or",
    HELIX_OP_IFF: "==",
    HELIX_OP_XOR: "Xor",
    HELIX_OP_NOT: "Not",
    HELIX_OP_IMPLIES: "Implies",
    HELIX_OP_ADD: "+",
    HELIX_OP_SUB: "-",
    HELIX_OP_UMINUS: "-",
    HELIX_OP_MUL: "*",
    HELIX_OP_DIV: "/",
    HELIX_OP_IDIV: "/",
    HELIX_OP_MOD: "%",
    HELIX_OP_ABS: "Abs",
    HELIX_OP_DIVISIBLE: "Divisible",
    HELIX_OP_LE: "<=",
    HELIX_OP_GE: ">=",
    HELIX_OP_LT: "<",
    HELIX_OP_GT: ">",
    HELIX_OP_TO_REAL: "ToReal",
    HELIX_OP_TO_INT: "ToInt",
    HELIX_OP_IS_INT: "IsInt",
    HELIX_OP_STORE: "Store",
    HELIX_OP_SELECT: "Select",
    HELIX_OP_CONST_ARRAY: "K",
    HELIX_OP_ARRAY_EXT: "Ext",
    HELIX_OP_BADD: "+",
    HELIX_OP_BSUB: "-",
    HELIX_OP_BMUL: "*",
    HELIX_OP_BNEG: "-",
    HELIX_OP_BNOT: "~",
    HELIX_OP_BAND: "&",
    HELIX_OP_BOR: "|",
    HELIX_OP_BXOR: "^",
    HELIX_OP_BNAND: "BvNand",
    HELIX_OP_BNOR: "BvNor",
    HELIX_OP_BXNOR: "BvXnor",
    HELIX_OP_BUDIV: "UDiv",
    HELIX_OP_BSDIV: "/",
    HELIX_OP_BUREM: "URem",
    HELIX_OP_BSREM: "SRem",
    HELIX_OP_BSMOD: "%",
    HELIX_OP_ULEQ: "ULE",
    HELIX_OP_ULT: "ULT",
    HELIX_OP_UGEQ: "UGE",
    HELIX_OP_UGT: "UGT",
    HELIX_OP_SLEQ: "<=",
    HELIX_OP_SLT: "<",
    HELIX_OP_SGEQ: ">=",
    HELIX_OP_SGT: ">",
    HELIX_OP_CONCAT: "Concat",
    HELIX_OP_EXTRACT: "Extract",
    HELIX_OP_SIGN_EXT: "SignExt",
    HELIX_OP_ZERO_EXT: "ZeroExt",
    HELIX_OP_REPEAT: "RepeatBitVec",
    HELIX_OP_BSHL: "<<",
    HELIX_OP_BLSHR: "LShR",
    HELIX_OP_BASHR: ">>",
    HELIX_OP_ROTATE_LEFT: "RotateLeft",
    HELIX_OP_ROTATE_RIGHT: "RotateRight",
    HELIX_OP_BCOMP: "BVComp",
    HELIX_OP_BV2INT: "BV2Int",
    HELIX_OP_SBV2INT: "SBV2Int",
    HELIX_OP_INT2BV: "Int2BV",
    HELIX_OP_BNEGO: "bvnego",
    HELIX_OP_BUADDO: "bvuaddo",
    HELIX_OP_BSADDO: "bvsaddo",
    HELIX_OP_BUSUBO: "bvusubo",
    HELIX_OP_BSSUBO: "bvssubo",
    HELIX_OP_BUMULO: "bvumulo",
    HELIX_OP_BSMULO: "bvsmulo",
    HELIX_OP_BSDIVO: "bvsdivo",
    HELIX_OP_FPA_RM_NEAREST_TIES_TO_EVEN: "RNE",
    HELIX_OP_FPA_RM_NEAREST_TIES_TO_AWAY: "RNA",
    HELIX_OP_FPA_RM_TOWARD_POSITIVE: "RTP",
    HELIX_OP_FPA_RM_TOWARD_NEGATIVE: "RTN",
    HELIX_OP_FPA_RM_TOWARD_ZERO: "RTZ",
    HELIX_OP_FPA_PLUS_INF: "+oo",
    HELIX_OP_FPA_MINUS_INF: "-oo",
    HELIX_OP_FPA_NAN: "NaN",
    HELIX_OP_FPA_PLUS_ZERO: "+zero",
    HELIX_OP_FPA_MINUS_ZERO: "-zero",
    HELIX_OP_FPA_ADD: "fpAdd",
    HELIX_OP_FPA_SUB: "fpSub",
    HELIX_OP_FPA_NEG: "fpNeg",
    HELIX_OP_FPA_MUL: "fpMul",
    HELIX_OP_FPA_DIV: "fpDiv",
    HELIX_OP_FPA_REM: "fpRem",
    HELIX_OP_FPA_ABS: "fpAbs",
    HELIX_OP_FPA_MIN: "fpMin",
    HELIX_OP_FPA_MAX: "fpMax",
    HELIX_OP_FPA_FMA: "fpFMA",
    HELIX_OP_FPA_SQRT: "fpSqrt",
    HELIX_OP_FPA_ROUND_TO_INTEGRAL: "fpRoundToIntegral",
    HELIX_OP_FPA_EQ: "fpEQ",
    HELIX_OP_FPA_LT: "fpLT",
    HELIX_OP_FPA_GT: "fpGT",
    HELIX_OP_FPA_LE: "fpLEQ",
    HELIX_OP_FPA_GE: "fpGEQ",
    HELIX_OP_FPA_IS_NAN: "fpIsNaN",
    HELIX_OP_FPA_IS_INF: "fpIsInf",
    HELIX_OP_FPA_IS_ZERO: "fpIsZero",
    HELIX_OP_FPA_IS_NORMAL: "fpIsNormal",
    HELIX_OP_FPA_IS_SUBNORMAL: "fpIsSubnormal",
    HELIX_OP_FPA_IS_NEGATIVE: "fpIsNegative",
    HELIX_OP_FPA_IS_POSITIVE: "fpIsPositive",
    HELIX_OP_FPA_FP: "fpFP",
    HELIX_OP_FPA_TO_FP: "fpToFP",
    HELIX_OP_FPA_TO_FP_UNSIGNED: "fpToFPUnsigned",
    HELIX_OP_FPA_TO_UBV: "fpToUBV",
    HELIX_OP_FPA_TO_SBV: "fpToSBV",
    HELIX_OP_FPA_TO_REAL: "fpToReal",
    HELIX_OP_FF_ADD: "+",
    HELIX_OP_FF_SUB: "-",
    HELIX_OP_FF_NEG: "-",
    HELIX_OP_FF_MUL: "*",
    HELIX_OP_FF_BITSUM: "FFBitsum",
}

_INFIX_OPS = frozenset(
    {
        HELIX_OP_EQ,
        HELIX_OP_IFF,
        HELIX_OP_ADD,
        HELIX_OP_SUB,
        HELIX_OP_MUL,
        HELIX_OP_DIV,
        HELIX_OP_IDIV,
        HELIX_OP_MOD,
        HELIX_OP_LE,
        HELIX_OP_LT,
        HELIX_OP_GE,
        HELIX_OP_GT,
        HELIX_OP_BADD,
        HELIX_OP_BSUB,
        HELIX_OP_BMUL,
        HELIX_OP_BSDIV,
        HELIX_OP_BSMOD,
        HELIX_OP_BOR,
        HELIX_OP_BAND,
        HELIX_OP_BXOR,
        HELIX_OP_SLEQ,
        HELIX_OP_SLT,
        HELIX_OP_SGEQ,
        HELIX_OP_SGT,
        HELIX_OP_BASHR,
        HELIX_OP_BSHL,
        HELIX_OP_FF_ADD,
        HELIX_OP_FF_SUB,
        HELIX_OP_FF_MUL,
    }
)

_UNARY_OPS = frozenset({HELIX_OP_UMINUS, HELIX_OP_BNOT, HELIX_OP_BNEG, HELIX_OP_FF_NEG})

_TIGHT_INFIX = frozenset(
    {
        HELIX_OP_MUL,
        HELIX_OP_DIV,
        HELIX_OP_IDIV,
        HELIX_OP_MOD,
        HELIX_OP_BMUL,
        HELIX_OP_BSDIV,
        HELIX_OP_BSMOD,
        HELIX_OP_FF_MUL,
    }
)

_PRECEDENCE = {
    HELIX_OP_UMINUS: 1,
    HELIX_OP_BNEG: 1,
    HELIX_OP_BNOT: 1,
    HELIX_OP_FF_NEG: 1,
    HELIX_OP_MUL: 2,
    HELIX_OP_DIV: 2,
    HELIX_OP_IDIV: 2,
    HELIX_OP_MOD: 2,
    HELIX_OP_BMUL: 2,
    HELIX_OP_BSDIV: 2,
    HELIX_OP_BSMOD: 2,
    HELIX_OP_FF_MUL: 2,
    HELIX_OP_ADD: 3,
    HELIX_OP_SUB: 3,
    HELIX_OP_BADD: 3,
    HELIX_OP_BSUB: 3,
    HELIX_OP_FF_ADD: 3,
    HELIX_OP_FF_SUB: 3,
    HELIX_OP_BASHR: 4,
    HELIX_OP_BSHL: 4,
    HELIX_OP_BAND: 5,
    HELIX_OP_BXOR: 6,
    HELIX_OP_BOR: 7,
    HELIX_OP_LE: 8,
    HELIX_OP_LT: 8,
    HELIX_OP_GE: 8,
    HELIX_OP_GT: 8,
    HELIX_OP_EQ: 8,
    HELIX_OP_SLEQ: 8,
    HELIX_OP_SLT: 8,
    HELIX_OP_SGEQ: 8,
    HELIX_OP_SGT: 8,
    HELIX_OP_IFF: 8,
}

_ASSOC_OPS = frozenset(
    {
        HELIX_OP_BOR,
        HELIX_OP_BXOR,
        HELIX_OP_BAND,
        HELIX_OP_ADD,
        HELIX_OP_BADD,
        HELIX_OP_MUL,
        HELIX_OP_BMUL,
        HELIX_OP_FF_ADD,
        HELIX_OP_FF_MUL,
    }
)


def _prec(k):
    return _PRECEDENCE.get(k, 100)


def _is_left_assoc(k):
    return k in _ASSOC_OPS or k in (HELIX_OP_SUB, HELIX_OP_BSUB, HELIX_OP_FF_SUB)


class Formatter:
    """Formats Helix objects into human-readable Python-like strings."""

    def __init__(self):
        self.max_depth = _PP["max_depth"]
        self.max_args = _PP["max_args"]
        self.max_lines = _PP["max_lines"]
        self.max_width = _PP["max_width"]
        self.max_visited = _PP["max_visited"]
        self.bounded = _PP["bounded"]
        self.rational_to_decimal = _PP["rational_to_decimal"]
        self.precision = _PP["precision"]
        self.ellipses = _PP["ellipses"]
        self.visited = 0

    def _op_name(self, a):
        k = a.kind()
        if k in _OP_TO_STR:
            return _OP_TO_STR[k]
        return a.decl().name()

    def pp_sort(self, s):
        k = s.kind()
        if k == HELIX_BOOL_SORT:
            return "Bool"
        if k == HELIX_INT_SORT:
            return "Int"
        if k == HELIX_REAL_SORT:
            return "Real"
        if k == HELIX_BV_SORT:
            return f"BitVec({s.size()})"
        if k == HELIX_FINITE_FIELD_SORT:
            return f"FiniteField({s.size()})"
        if k == HELIX_FLOATING_POINT_SORT:
            return f"FPSort({s.ebits()}, {s.sbits()})"
        if k == HELIX_ROUNDING_MODE_SORT:
            return "RoundingMode"
        if k == HELIX_ARRAY_SORT:
            return f"Array({self.pp_sort(s.domain())}, {self.pp_sort(s.range())})"
        return s.name()

    def pp_decl(self, d):
        k = d.kind()
        if k == HELIX_OP_DT_RECOGNISER:
            return d.name()
        return d.name()

    def pp_numeral(self, a):
        if isinstance(a, _hx.IntNumRef):
            return a.as_string()
        if isinstance(a, _hx.RatNumRef):
            if self.rational_to_decimal:
                return a.as_decimal(self.precision)
            return a.as_string()
        if isinstance(a, _hx.BitVecNumRef):
            return a.as_string()
        if isinstance(a, _hx.FiniteFieldNumRef):
            return a.as_string()
        if isinstance(a, _hx.FPNumRef):
            return a.as_string()
        return a.sexpr()

    def _need_parens(self, parent_k, child, is_right=False):
        if not _hx.is_app(child) or child.num_args() == 0:
            return False
        ck = child.kind()
        if ck not in _INFIX_OPS and ck not in _UNARY_OPS:
            return False
        pk = _prec(parent_k)
        cpk = _prec(ck)
        if cpk > pk:
            return True
        if cpk == pk:
            if not is_right and _is_left_assoc(parent_k) and ck == parent_k:
                return False
            if is_right and parent_k in _ASSOC_OPS and ck == parent_k:
                return False
            return True
        return False

    def pp_expr(self, a, depth=0):
        self.visited += 1
        if self.bounded and (depth > self.max_depth or self.visited > self.max_visited):
            return self.ellipses

        if _hx.is_int_value(a) or _hx.is_rational_value(a) or _hx.is_bv_value(a) or _hx.is_fp_value(a) or _hx.is_ff_value(a):
            return self.pp_numeral(a)

        if _hx.is_var(a):
            try:
                return f"Var({_hx.get_var_index(a)})"
            except HelixException:
                return a.sexpr()

        if isinstance(a, _hx.PatternRef):
            return a.sexpr()

        if isinstance(a, _hx.QuantifierRef):
            if a.is_forall():
                qname = "ForAll"
            elif a.is_exists():
                qname = "Exists"
            else:
                qname = "Lambda"
            nv = a.num_vars()
            vnames = [a.var_name(i) for i in range(nv)]
            vstr = f"[{', '.join(vnames)}]" if nv > 1 else (vnames[0] if nv == 1 else "[]")
            bstr = self.pp_expr(a.body(), depth + 1)
            return f"{qname}({vstr}, {bstr})"

        if not _hx.is_app(a):
            return a.sexpr()

        k = a.kind()
        n = a.num_args()

        if k == HELIX_OP_TRUE:
            return "True"
        if k == HELIX_OP_FALSE:
            return "False"

        if n == 0:
            return self.pp_decl(a.decl())

        # Distinct of 2 args prints as a != b (just like Z3)
        if k == HELIX_OP_DISTINCT and n == 2:
            lhs = self.pp_expr(a.arg(0), depth + 1)
            rhs = self.pp_expr(a.arg(1), depth + 1)
            return f"{lhs} != {rhs}"

        # Array select prints as a[i]
        if k == HELIX_OP_SELECT and n == 2:
            arr_s = self.pp_expr(a.arg(0), depth + 1)
            idx_s = self.pp_expr(a.arg(1), depth + 1)
            if _hx.is_app(a.arg(0)) and a.arg(0).kind() in _INFIX_OPS:
                arr_s = f"({arr_s})"
            return f"{arr_s}[{idx_s}]"

        # Const array prints as K(dom, val)
        if k == HELIX_OP_CONST_ARRAY and n == 1:
            dom = self.pp_sort(a.sort().domain())
            val = self.pp_expr(a.arg(0), depth + 1)
            return f"K({dom}, {val})"

        # Indexed BV / arithmetic operators with declaration parameters
        if k in (
            HELIX_OP_EXTRACT,
            HELIX_OP_SIGN_EXT,
            HELIX_OP_ZERO_EXT,
            HELIX_OP_REPEAT,
            HELIX_OP_ROTATE_LEFT,
            HELIX_OP_ROTATE_RIGHT,
            HELIX_OP_INT2BV,
            HELIX_OP_DIVISIBLE,
        ):
            op = self._op_name(a)
            ps = a.params()
            if k == HELIX_OP_DIVISIBLE and len(ps) >= 1:
                return f"Divisible({self.pp_expr(a.arg(0), depth + 1)}, {ps[0]})"
            if k == HELIX_OP_INT2BV and len(ps) >= 1:
                return f"Int2BV({self.pp_expr(a.arg(0), depth + 1)}, {ps[0]})"
            parts = [str(p) for p in ps] + [self.pp_expr(a.arg(i), depth + 1) for i in range(n)]
            return f"{op}({', '.join(parts)})"

        # Unary operators (-, ~)
        if k in _UNARY_OPS and n == 1:
            op = _OP_TO_STR[k]
            c = a.arg(0)
            cs = self.pp_expr(c, depth + 1)
            if self._need_parens(k, c, is_right=True):
                cs = f"({cs})"
            return f"{op}{cs}"

        # Binary / n-ary infix operators
        if k in _INFIX_OPS and n >= 2:
            op = _OP_TO_STR[k]
            sep = op if k in _TIGHT_INFIX else f" {op} "
            limit = min(n, self.max_args) if self.bounded else n
            parts = []
            for i in range(limit):
                c = a.arg(i)
                cs = self.pp_expr(c, depth + 1)
                if self._need_parens(k, c, is_right=(i > 0)):
                    cs = f"({cs})"
                parts.append(cs)
            if limit < n:
                parts.append(self.ellipses)
            return sep.join(parts)

        # Standard function application
        op = self._op_name(a)
        limit = min(n, self.max_args) if self.bounded else n
        parts = [self.pp_expr(a.arg(i), depth + 1) for i in range(limit)]
        if limit < n:
            parts.append(self.ellipses)
        return f"{op}({', '.join(parts)})"

    def pp_seq(self, items, open_ch="[", close_ch="]"):
        if not items:
            return f"{open_ch}{close_ch}"
        limit = min(len(items), self.max_args) if self.bounded else len(items)
        rendered = [self.pp_obj(items[i]) for i in range(limit)]
        if limit < len(items):
            rendered.append(self.ellipses)
        single = f"{open_ch}{', '.join(rendered)}{close_ch}"
        if len(single) <= self.max_width and "\n" not in single:
            return single
        indent = " " * len(open_ch)
        body = f",\n{indent}".join(rendered)
        return f"{open_ch}{body}{close_ch}"

    def pp_func_interp(self, fi):
        parts = []
        for i in range(fi.num_entries()):
            e = fi.entry(i)
            na = e.num_args()
            if na == 1:
                lhs = self.pp_obj(e.arg_value(0))
            else:
                lhs = f"({', '.join(self.pp_obj(e.arg_value(j)) for j in range(na))})"
            parts.append(f"{lhs} -> {self.pp_obj(e.value())}")
        ev = fi.else_value()
        if ev is not None:
            parts.append(f"else -> {self.pp_obj(ev)}")
        return f"[{', '.join(parts)}]"

    def pp_model(self, m):
        decls = m.decls()
        items = []
        limit = min(len(decls), self.max_args) if self.bounded else len(decls)
        for i in range(limit):
            d = decls[i]
            val = m[d]
            items.append(f"{d.name()} = {self.pp_obj(val)}")
        if limit < len(decls):
            items.append(self.ellipses)
        if not items:
            return "[]"
        single = "[" + ", ".join(items) + "]"
        if len(single) <= self.max_width and "\n" not in single:
            return single
        return "[" + ",\n ".join(items) + "]"

    def pp_obj(self, a):
        if isinstance(a, _hx.SortRef):
            return self.pp_sort(a)
        if isinstance(a, _hx.FuncDeclRef):
            return self.pp_decl(a)
        if isinstance(a, _hx.ExprRef):
            return self.pp_expr(a, 0)
        if isinstance(a, _hx.AstRef):
            return a.sexpr()
        if isinstance(a, _hx.ModelRef):
            return self.pp_model(a)
        if isinstance(a, _hx.FuncInterp):
            return self.pp_func_interp(a)
        if isinstance(a, _hx.FuncEntry):
            return self.pp_seq(a.as_list())
        if isinstance(a, _hx.Solver):
            return self.pp_seq(list(a.assertions()))
        if isinstance(a, _hx.Goal):
            return self.pp_seq([a[i] for i in range(len(a))])
        if isinstance(a, _hx.ApplyResult):
            return self.pp_seq([a[i] for i in range(len(a))])
        if isinstance(a, _hx.AstVector):
            return self.pp_seq([a[i] for i in range(len(a))])
        if isinstance(a, _hx.AstMap):
            ks = a.keys()
            pairs = [f"{self.pp_obj(k)}: {self.pp_obj(a[k])}" for k in ks]
            return "{" + ", ".join(pairs) + "}"
        if isinstance(a, list):
            return self.pp_seq(a, "[", "]")
        if isinstance(a, tuple):
            return self.pp_seq(a, "(", ")")
        if isinstance(a, dict):
            pairs = [f"{self.pp_obj(k)}: {self.pp_obj(v)}" for k, v in a.items()]
            return "{" + ", ".join(pairs) + "}"
        return str(a)

    def format(self, a):
        out = self.pp_obj(a)
        if self.bounded:
            lines = out.splitlines()
            if len(lines) > self.max_lines:
                lines = lines[: self.max_lines] + [self.ellipses]
                out = "\n".join(lines)
        return out


def obj_to_string(a):
    """Format a Helix object to a string (plain text or HTML if html_mode is enabled)."""
    txt = Formatter().format(a)
    if in_html_mode():
        return "<pre>" + html.escape(txt) + "</pre>"
    return txt


def pp(a):
    """Pretty-print a Helix object to stdout."""
    print(obj_to_string(a))


def print_matrix(m):
    """Pretty-print a 2D matrix of Helix expressions or values."""
    print(obj_to_string(m))
