"""Opaque ctypes handle types and exception class for the Helix Python API."""

import ctypes


class HelixException(Exception):
    """Exception raised by Helix API operations."""

    def __init__(self, value):
        super().__init__(value)
        self.value = value

    def __str__(self):
        return str(self.value)


class _OpaqueHandle(ctypes.c_void_p):
    def __init__(self, value=None):
        super().__init__(value)
        self._as_parameter_ = self

    @classmethod
    def from_param(cls, obj):
        return obj


class ContextObj(_OpaqueHandle):
    pass


class Config(_OpaqueHandle):
    pass


class Symbol(_OpaqueHandle):
    pass


class Sort(_OpaqueHandle):
    pass


class FuncDecl(_OpaqueHandle):
    pass


class Ast(_OpaqueHandle):
    pass


App = Ast


class Pattern(_OpaqueHandle):
    pass


class Constructor(_OpaqueHandle):
    pass


class ConstructorList(_OpaqueHandle):
    pass


class Params(_OpaqueHandle):
    pass


class ParamDescrs(_OpaqueHandle):
    pass


class SolverObj(_OpaqueHandle):
    pass


class ModelObj(_OpaqueHandle):
    pass


class FuncInterpObj(_OpaqueHandle):
    pass


class FuncEntryObj(_OpaqueHandle):
    pass


class StatsObj(_OpaqueHandle):
    pass


class AstVectorObj(_OpaqueHandle):
    pass


class AstMapObj(_OpaqueHandle):
    pass


class ParserContextObj(_OpaqueHandle):
    pass


class GoalObj(_OpaqueHandle):
    pass


class TacticObj(_OpaqueHandle):
    pass


class ProbeObj(_OpaqueHandle):
    pass


class ApplyResultObj(_OpaqueHandle):
    pass


class OptimizeObj(_OpaqueHandle):
    pass


class FixedpointObj(_OpaqueHandle):
    pass
