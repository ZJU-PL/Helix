#!/usr/bin/env python3
"""Generate src/api/python/helix/helixconsts.py and helixcore.py from C API headers.

Usage:
    python3 scripts/gen_python_api.py
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
HEADERS = [
    ROOT / "include" / "helix" / "helix_api.h",
    ROOT / "include" / "helix" / "helix_ast_containers.h",
]
OUT_DIR = ROOT / "src" / "api" / "python" / "helix"

TYPE_MAP = {
    "void": "None",
    "bool": "ctypes.c_bool",
    "int": "ctypes.c_int",
    "unsigned": "ctypes.c_uint",
    "unsigned int": "ctypes.c_uint",
    "int64_t": "ctypes.c_int64",
    "uint64_t": "ctypes.c_uint64",
    "float": "ctypes.c_float",
    "double": "ctypes.c_double",
    "Helix_string": "ctypes.c_char_p",
    "Helix_char_ptr": "ctypes.c_char_p",
    "Helix_config": "Config",
    "Helix_context": "ContextObj",
    "Helix_symbol": "Symbol",
    "Helix_sort": "Sort",
    "Helix_func_decl": "FuncDecl",
    "Helix_ast": "Ast",
    "Helix_app": "Ast",
    "Helix_pattern": "Pattern",
    "Helix_constructor": "Constructor",
    "Helix_constructor_list": "ConstructorList",
    "Helix_params": "Params",
    "Helix_param_descrs": "ParamDescrs",
    "Helix_solver": "SolverObj",
    "Helix_model": "ModelObj",
    "Helix_func_interp": "FuncInterpObj",
    "Helix_func_entry": "FuncEntryObj",
    "Helix_stats": "StatsObj",
    "Helix_ast_vector": "AstVectorObj",
    "Helix_ast_map": "AstMapObj",
    "Helix_parser_context": "ParserContextObj",
    "Helix_goal": "GoalObj",
    "Helix_tactic": "TacticObj",
    "Helix_probe": "ProbeObj",
    "Helix_apply_result": "ApplyResultObj",
    "Helix_optimize": "OptimizeObj",
    "Helix_fixedpoint": "FixedpointObj",
    "Helix_error_handler": "_error_handler_type",
    "Helix_on_clause_eh": "ctypes.c_void_p",
    "Helix_model_eh": "ctypes.c_void_p",
}

NO_CHECK_FUNCS = {
    "Helix_del_context",
    "Helix_inc_ref",
    "Helix_dec_ref",
    "Helix_get_error_code",
    "Helix_set_error",
    "Helix_set_error_handler",
    "Helix_get_error_msg",
    "Helix_context_reset_error_code",
    "Helix_interrupt",
    "Helix_solver_interrupt",
    "Helix_del_constructor",
    "Helix_del_constructor_list",
}

TRANSLATE_FUNCS = {
    "Helix_translate",
    "Helix_ast_vector_translate",
    "Helix_solver_translate",
    "Helix_model_translate",
    "Helix_goal_translate",
    "Helix_optimize_translate",
}


def strip_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    src = re.sub(r"//[^\n]*", "", src)
    return src


def parse_enums(src: str):
    enum_types = set()
    enums = []
    for m in re.finditer(r"typedef\s+enum\s*\{(.*?)\}\s*(Helix_[A-Za-z0-9_]+)\s*;", src, flags=re.S):
        body, enum_name = m.group(1), m.group(2)
        enum_types.add(enum_name)
        items = []
        val = 0
        for raw_item in body.split(","):
            item = raw_item.strip()
            if not item:
                continue
            if "=" in item:
                name, expr = [x.strip() for x in item.split("=", 1)]
                val = int(expr, 0)
            else:
                name = item
            items.append((name, val))
            val += 1
        enums.append((enum_name, items))
    return enum_types, enums


def map_c_type(raw_type: str, enum_types: set):
    t = re.sub(r"\s+", " ", raw_type.strip())
    is_array = t.endswith("[]")
    if is_array:
        t = t[:-2].strip()
    ptr_count = 0
    while t.endswith("*"):
        ptr_count += 1
        t = t[:-1].strip()
    t = re.sub(r"\bconst\b", "", t).strip()
    t = re.sub(r"\s+", " ", t)
    if t in enum_types:
        base = "ctypes.c_int"
    elif t in TYPE_MAP:
        base = TYPE_MAP[t]
    else:
        raise ValueError(f"Unmapped C type: {raw_type!r} (normalized {t!r})")
    if is_array:
        ptr_count += 1
    if base == "None" and ptr_count > 0:
        base = "ctypes.c_void_p"
        ptr_count -= 1
    is_str_in = (base == "ctypes.c_char_p" and ptr_count == 0)
    res = base
    for _ in range(ptr_count):
        res = f"ctypes.POINTER({res})"
    return res, is_str_in


def parse_param(param: str, enum_types: set):
    p = re.sub(r"\s+", " ", param.strip())
    if not p or p == "void":
        return None
    is_arr = False
    if p.endswith("[]"):
        is_arr = True
        p = p[:-2].strip()
    m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", p)
    if not m:
        raise ValueError(f"Cannot parse parameter: {param!r}")
    raw_t, name = m.group(1).strip(), m.group(2).strip()
    if is_arr:
        raw_t += "[]"
    ct, is_str_in = map_c_type(raw_t, enum_types)
    return (name, raw_t, ct, is_str_in)


def parse_functions(src: str, enum_types: set):
    funcs = []
    pat = re.compile(r"HELIX_API\s+([^;]+?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*;", flags=re.S)
    for m in pat.finditer(src):
        ret_raw = re.sub(r"\s+", " ", m.group(1).strip())
        fn_name = m.group(2).strip()
        params_raw = m.group(3).strip()
        ret_ct, ret_is_str = map_c_type(ret_raw, enum_types)
        params = []
        if params_raw and params_raw != "void":
            for part in params_raw.split(","):
                parsed = parse_param(part, enum_types)
                if parsed is not None:
                    params.append(parsed)
        funcs.append((fn_name, ret_raw, ret_ct, ret_is_str, params))
    return funcs


def generate_consts(enums) -> str:
    lines = [
        '"""Auto-generated Helix C API enumeration constants."""',
        "# Generated by scripts/gen_python_api.py — do not edit manually.",
        "",
    ]
    for enum_name, items in enums:
        lines.append(f"# {enum_name}")
        for name, val in items:
            if val >= 0x100 and (val % 0x100 == 0 or name.startswith("HELIX_OP_")):
                lines.append(f"{name} = {hex(val)}")
            else:
                lines.append(f"{name} = {val}")
        lines.append("")
    return "\n".join(lines)


CORE_HEADER = '''"""Auto-generated low-level ctypes bindings for the Helix C API."""
# Generated by scripts/gen_python_api.py — do not edit manually.

import builtins
import ctypes
import os
import sys

from .helixconsts import *
from .helixtypes import *

_ext = (
    "dll"
    if sys.platform in ("win32", "cygwin")
    else "dylib"
    if sys.platform == "darwin"
    else "so"
)
_lib_name = f"helix.{_ext}" if sys.platform in ("win32", "cygwin") else f"libhelix.{_ext}"
_lib = None
_lib_path = None
_error_handler_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_int)


def _candidate_dirs():
    here = os.path.dirname(os.path.abspath(__file__))
    repo_root = os.path.abspath(
        os.path.join(here, os.pardir, os.pardir, os.pardir, os.pardir)
    )
    dirs = []

    env_path = os.environ.get("HELIX_LIBRARY_PATH")
    if env_path:
        sep = ";" if sys.platform == "win32" else ":"
        dirs.extend(p for p in env_path.split(sep) if p)

    if hasattr(builtins, "HELIX_LIB_DIRS"):
        dirs.extend(builtins.HELIX_LIB_DIRS)

    local_builds = [
        os.path.join(repo_root, "build", "src"),
        os.path.join(repo_root, "build", "release", "src"),
        os.path.join(repo_root, "build", "debug", "src"),
        os.path.join(repo_root, "build", "asan", "src"),
        os.path.join(repo_root, "build", "release"),
        os.path.join(repo_root, "build"),
    ]
    local_builds.sort(
        key=lambda d: os.path.getmtime(os.path.join(d, _lib_name))
        if os.path.exists(os.path.join(d, _lib_name))
        else -1.0,
        reverse=True,
    )

    dirs.extend(
        [
            os.path.join(here, "lib"),
            here,
            *local_builds,
            os.path.join(sys.prefix, "lib"),
            ".",
        ]
    )

    for env_var in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH", "PATH"):
        val = os.environ.get(env_var)
        if val:
            sep = ";" if sys.platform == "win32" else ":"
            dirs.extend(p for p in val.split(sep) if p)

    return dirs


def _load_library(explicit_path=None):
    global _lib, _lib_path
    if explicit_path is not None:
        p = os.path.realpath(explicit_path)
        if os.path.isdir(p):
            p = os.path.join(p, _lib_name)
        _lib = ctypes.CDLL(p)
        _lib_path = p
        _bind_signatures(_lib)
        return _lib

    failures = []
    seen = set()
    for d in _candidate_dirs():
        if not d:
            continue
        try:
            rp = os.path.realpath(d)
        except OSError:
            continue
        if rp in seen:
            continue
        seen.add(rp)
        candidate = rp if os.path.isfile(rp) else os.path.join(rp, _lib_name)
        if os.path.isfile(candidate):
            try:
                _lib = ctypes.CDLL(candidate)
                _lib_path = candidate
                _bind_signatures(_lib)
                return _lib
            except OSError as exc:
                failures.append((candidate, exc))

    try:
        _lib = ctypes.CDLL(_lib_name)
        _lib_path = _lib_name
        _bind_signatures(_lib)
        return _lib
    except OSError as exc:
        failures.append((_lib_name, exc))

    details = "; ".join(f"{p}: {e}" for p, e in failures[:5])
    raise HelixException(
        f"Could not find {_lib_name}. Build with -DHELIX_BUILD_SHARED=ON or set "
        f"HELIX_LIBRARY_PATH to the directory or file path of {_lib_name}. ({details})"
    )


def init(path):
    """Explicitly load the Helix shared library from `path` (file or directory)."""
    return _load_library(path)


def lib():
    """Return the loaded ctypes CDLL handle for libhelix."""
    if _lib is None:
        _load_library()
    return _lib


def lib_path():
    """Return the resolved path of the loaded libhelix shared library."""
    if _lib is None:
        _load_library()
    return _lib_path


def _str_to_bytes(s):
    if s is None:
        return None
    if isinstance(s, bytes):
        return s
    if isinstance(s, str):
        return s.encode("utf-8")
    return str(s).encode("utf-8")


def _to_pystr(s):
    if s is None:
        return ""
    if isinstance(s, bytes):
        return s.decode("utf-8", errors="replace")
    return str(s)


def _check_error(ctx):
    if ctx is None:
        return
    err = _lib.Helix_get_error_code(ctx)
    if err != HELIX_OK:
        msg = _to_pystr(_lib.Helix_get_error_msg(ctx, err))
        raise HelixException(msg if msg else f"Helix error code {err}")
'''


def generate_core(funcs) -> str:
    lines = [CORE_HEADER, ""]
    lines.append("def _bind_signatures(library):")
    for fn_name, _ret_raw, ret_ct, _ret_is_str, params in funcs:
        argtypes = ", ".join(p[2] for p in params)
        lines.append(f"    library.{fn_name}.restype = {ret_ct}")
        lines.append(f"    library.{fn_name}.argtypes = [{argtypes}]")
    lines.append("")
    lines.append("_load_library()")
    lines.append("")

    for fn_name, _ret_raw, ret_ct, ret_is_str, params in funcs:
        if fn_name == "Helix_set_error_handler":
            lines.extend(
                [
                    "def Helix_set_error_handler(c, h):",
                    "    cb = _error_handler_type(h) if h is not None else _error_handler_type()",
                    "    _lib.Helix_set_error_handler(c, cb)",
                    "    return cb",
                    "",
                ]
            )
            continue

        if fn_name == "Helix_solver_register_on_clause":
            lines.extend(
                [
                    "ON_CLAUSE_CB = ctypes.CFUNCTYPE(None, ctypes.c_void_p, Ast, ctypes.c_uint, ctypes.POINTER(ctypes.c_uint), AstVectorObj)",
                    "",
                    "def Helix_solver_register_on_clause(a0, a1, a2, a3):",
                    "    cb = ctypes.cast(a3, ctypes.c_void_p) if a3 is not None else None",
                    "    _lib.Helix_solver_register_on_clause(a0, a1, a2, cb)",
                    "    _check_error(a0)",
                    "",
                ]
            )
            continue

        if fn_name == "Helix_optimize_register_model_eh":
            lines.extend(
                [
                    "MODEL_EH_CB = ctypes.CFUNCTYPE(None, ctypes.c_void_p)",
                    "",
                    "def Helix_optimize_register_model_eh(a0, a1, a2, a3, a4):",
                    "    cb = ctypes.cast(a4, ctypes.c_void_p) if a4 is not None else None",
                    "    _lib.Helix_optimize_register_model_eh(a0, a1, a2, a3, cb)",
                    "    _check_error(a0)",
                    "",
                ]
            )
            continue

        arg_names = [f"a{i}" for i in range(len(params))]
        sig = ", ".join(arg_names)
        lines.append(f"def {fn_name}({sig}):")
        call_args = []
        for i, (_pname, _praw, _pct, is_str_in) in enumerate(params):
            if is_str_in:
                call_args.append(f"_str_to_bytes(a{i})")
            else:
                call_args.append(f"a{i}")
        call_str = ", ".join(call_args)

        has_ctx = len(params) > 0 and params[0][2] == "ContextObj"
        skip_check = (
            not has_ctx
            or fn_name in NO_CHECK_FUNCS
            or fn_name.endswith("_inc_ref")
            or fn_name.endswith("_dec_ref")
        )

        if ret_ct == "None":
            lines.append(f"    _lib.{fn_name}({call_str})")
            if not skip_check:
                lines.append("    _check_error(a0)")
                if fn_name in TRANSLATE_FUNCS and len(params) >= 3:
                    lines.append("    _check_error(a2)")
        else:
            lines.append(f"    r = _lib.{fn_name}({call_str})")
            if not skip_check:
                lines.append("    _check_error(a0)")
                if fn_name in TRANSLATE_FUNCS and len(params) >= 3:
                    lines.append("    _check_error(a2)")
            if ret_is_str:
                lines.append("    return _to_pystr(r)")
            else:
                lines.append("    return r")
        lines.append("")

    return "\n".join(lines)


def main():
    combined = "\n".join(strip_comments(h.read_text(encoding="utf-8")) for h in HEADERS)
    enum_types, enums = parse_enums(combined)
    funcs = parse_functions(combined, enum_types)

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    consts_path = OUT_DIR / "helixconsts.py"
    core_path = OUT_DIR / "helixcore.py"

    consts_path.write_text(generate_consts(enums), encoding="utf-8")
    core_path.write_text(generate_core(funcs), encoding="utf-8")

    total_consts = sum(len(items) for _, items in enums)
    print(f"Generated {consts_path} ({len(enums)} enums, {total_consts} constants)")
    print(f"Generated {core_path} ({len(funcs)} C API functions)")


if __name__ == "__main__":
    main()
