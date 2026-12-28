# Helix Python API

Python `ctypes` bindings for the Helix SMT, CHC, OMT, and SyGuS solver over `libhelix`.

## Installation

First build `libhelix` with CMake (`HELIX_BUILD_SHARED=ON`, enabled by default), then install in editable mode:

```bash
pip install -e src/api/python
```

If `libhelix.{dylib,so,dll}` is placed outside the default build directories, set `HELIX_LIBRARY_PATH` to the library path or its containing directory.
