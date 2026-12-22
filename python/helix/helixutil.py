"""Utility helpers for the Helix Python API (mirrors Z3's z3util.py)."""

import ctypes

from .helix import *  # noqa: F401,F403


def vset(seq, idfun=None, as_list=True):
    """Order-preserving deduplication of `seq`."""

    def _uniq_normal(items):
        seen = {}
        for s in items:
            if s not in seen:
                seen[s] = None
                yield s

    def _uniq_idfun(items, fn):
        seen = {}
        for s in items:
            h = fn(s)
            if h not in seen:
                seen[h] = None
                yield s

    res = _uniq_normal(seq) if idfun is None else _uniq_idfun(seq, idfun)
    return list(res) if as_list else res


def get_helix_version(as_str=False):
    """Return Helix version tuple (or dotted string if `as_str=True`)."""
    v = get_version()
    if as_str:
        return "{}.{}.{}.{}".format(*v)
    return v


def ehash(v):
    """Return a disambiguated string hash key incorporating sort kind."""
    if not is_expr(v):
        raise ValueError(f"ehash expects a Helix expression, got {type(v)}")
    return f"{v}_{v.hash()}_{v.sort_kind()}"


def is_expr_var(v) -> bool:
    """Return True if `v` is an uninterpreted constant (symbolic variable)."""
    return is_const(v) and v.decl().kind() == HELIX_OP_UNINTERPRETED


def is_expr_val(v) -> bool:
    """Return True if `v` is an interpreted constant (literal / constructor value)."""
    return is_const(v) and v.decl().kind() != HELIX_OP_UNINTERPRETED


def get_vars(f, rs=None):
    """Collect all symbolic variables occurring in expression `f` (order-preserving)."""
    if rs is None:
        rs = []
    if not is_expr(f):
        raise ValueError("Helix expression expected")
    seen = {str(x) for x in rs}
    out = list(rs)
    stack = [f]
    visited_ids = set()
    while stack:
        cur = stack.pop()
        cid = cur.get_id()
        if cid in visited_ids:
            continue
        visited_ids.add(cid)
        if is_const(cur):
            if is_expr_var(cur):
                key = str(cur)
                if key not in seen:
                    seen.add(key)
                    out.append(cur)
        else:
            for ch in reversed(cur.children()):
                stack.append(ch)
    return out


def mk_var(name, vsort):
    """Create a symbolic variable of sort `vsort` named `name`."""
    k = vsort.kind()
    if k == HELIX_INT_SORT:
        return Int(name, vsort.ctx)
    if k == HELIX_REAL_SORT:
        return Real(name, vsort.ctx)
    if k == HELIX_BOOL_SORT:
        return Bool(name, vsort.ctx)
    if k == HELIX_BV_SORT:
        return BitVec(name, vsort)
    return Const(name, vsort)


def get_models(f, k):
    """Return up to `k` distinct models satisfying `f` (False if unsat, None if unknown)."""
    if not is_expr(f) or k < 1:
        raise ValueError("Expected Helix Bool expression and k >= 1")
    s = Solver(ctx=f.ctx)
    s.add(f)
    models = []
    i = 0
    while i < k:
        r = s.check()
        if r == unknown:
            return None if i == 0 else models
        if r == unsat:
            return False if i == 0 else models
        i += 1
        m = s.model()
        decls = [d for d in m.decls() if d.arity() == 0]
        if not decls:
            break
        models.append(m)
        s.add(Not(And([d() == m[d] for d in decls])))
    return models


def prove_claim(claim, assume=None, verbose=0):
    """Prove `assume => claim`, returning `(True, None)`, `(False, counterexample)`, or `(None, None)`."""
    to_prove = Implies(assume, claim) if assume is not None else claim
    if verbose >= 2:
        print("to_prove:", to_prove)
    models = get_models(Not(to_prove), k=1)
    if models is None:
        return None, None
    if models is False:
        return True, None
    return False, (models[0] if models else [])


def is_tautology(claim, verbose=0):
    """Return True if `claim` is valid (a tautology)."""
    return prove_claim(claim, verbose=verbose)[0]


def is_contradiction(claim, verbose=0):
    """Return True if `claim` is unsatisfiable (a contradiction)."""
    return prove_claim(Not(claim), verbose=verbose)[0]


def exact_one_model(f) -> bool:
    """Return True if `f` has exactly one model."""
    models = get_models(f, k=2)
    return isinstance(models, list) and len(models) == 1


def myBinOp(op, *L):
    if len(L) == 1 and isinstance(L[0], (list, tuple)):
        L = L[0]
    items = [val for val in L if is_expr(val)]
    if not items:
        return None
    if len(items) == 1:
        return items[0]
    if op == HELIX_OP_OR:
        return Or(items)
    if op == HELIX_OP_AND:
        return And(items)
    if op == HELIX_OP_IMPLIES:
        return Implies(items[0], items[1])
    raise ValueError(f"Unsupported binary op: {op}")


def myAnd(*L):
    return myBinOp(HELIX_OP_AND, *L)


def myOr(*L):
    return myBinOp(HELIX_OP_OR, *L)


def myImplies(a, b):
    return myBinOp(HELIX_OP_IMPLIES, [a, b])


def model_str(m, as_str=True):
    """Format a model sorted by declaration name."""
    if not m:
        return str(m) if as_str else m
    vs = sorted([(d, m[d]) for d in m.decls()], key=lambda kv: str(kv[0]))
    if as_str:
        return "\n".join(f"{k} = {v}" for k, v in vs)
    return vs
