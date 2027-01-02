Installation & Building
=======================

Helix uses modern CMake (≥ 3.21) and C++20. It provides ready-to-use CMake presets in ``CMakePresets.json`` for Release, Debug, and ASan/UBSan builds.

Requirements
------------

.. list-table::
   :header-rows: 1

   * - Component
     - Requirement
     - Notes
   * - CMake
     - ≥ 3.21
     - Ninja generator is recommended and used by default presets
   * - C++ Compiler
     - C++20 capable
     - Clang or GCC (``CMAKE_CXX_EXTENSIONS=OFF``)
   * - `GMP <https://gmplib.org/>`_
     - **Required**
     - Arbitrary-precision integer and rational arithmetic
   * - `CaDiCaL <https://github.com/arminbiere/cadical>`_
     - **Required** (≥ 3.0)
     - Auto-downloads bundled ``3.1.1`` if unavailable when ``HELIX_CADICAL_FALLBACK_DOWNLOAD=ON``
   * - `LibPoly <https://github.com/SRI-CSL/libpoly>`_
     - Optional
     - Powers the MCSAT nonlinear arithmetic engine; auto-downloads bundled ``0.2.1`` if unavailable
   * - `MPFR <https://www.mpfr.org/>`_
     - Optional
     - Fast concrete floating-point arithmetic; falls back to SymFPU+GMP when absent
   * - `Kissat <https://github.com/arminbiere/kissat>`_
     - Optional
     - Extra SAT backend (auto-detected if installed; bundled ``4.0.4`` if fallback download enabled)
   * - `CryptoMiniSat <https://github.com/msoos/cryptominisat>`_
     - Optional
     - Extra SAT backend (auto-detected if installed; bundled ``5.11.21`` if fallback download enabled)
   * - Python
     - ≥ 3.9
     - Only required for the Python bindings (``src/api/python/helix``) and Python API tests

CaDiCaL ≥ 3.0 is strictly required for the standalone bit-vector stack and bounded string SAT engine (with optional Kissat and CryptoMiniSat backends).

SymFPU (used for IEEE-754 floating-point word-blasting) is vendored under ``third_party/symfpu/``.

Quick Build (CMake Presets)
---------------------------

.. code-block:: bash

   # Release build with LTO and CaDiCaL
   cmake --preset release
   cmake --build --preset release
   ctest --preset release

   # Debug build
   cmake --preset debug
   cmake --build --preset debug

   # Debug build with AddressSanitizer + UndefinedBehaviorSanitizer
   cmake --preset asan
   cmake --build --preset asan
   ctest --preset asan

Built executables in ``build/<preset>/src/``:

* ``helix`` — Main SMT solver CLI
* ``helix_proofcheck`` — Standalone proof checker (``--resolute``, ``--alethe``, ``--legacy``, ``--lrat``)
* ``libhelix.{dylib,so,dll}`` — Shared library for C/Python FFI (when ``HELIX_BUILD_SHARED=ON``)

Note that ``src/CMakeLists.txt`` is modularized into per-directory ``CMakeLists.txt`` files and compiles ``helix_core`` as an umbrella over 10 strictly-acyclic static sub-libraries (``helix_cdcl``, ``helix_fmb``, ``helix_ef``, ``helix_opt``, ``helix_chc``, ``helix_sygus``, ``helix_induct``, ``helix_fo``, ``helix_tptp``, ``helix_dimacs``).

Custom Dependency Prefixes & Offline Builds
-------------------------------------------

Pass custom installation paths via CMake or environment variables:

.. code-block:: bash

   cmake --preset release -DGMP_ROOT=/opt/homebrew -DCADICAL_ROOT=/path/to/cadical -DLIBPOLY_ROOT=/path/to/libpoly

Available fallback/offline controls in ``CMakeLists.txt``:

* ``HELIX_<DEP>_FALLBACK_DOWNLOAD=OFF`` to disable automatic downloads (e.g., for offline packaging).
* ``HELIX_FORCE_BUNDLED_<DEP>=ON`` to always fetch and build the pinned version.
* ``HELIX_<DEP>_SOURCE_DIR=/path/to/src`` to build the bundled dependency from a local source checkout.

Where ``<DEP>`` is one of ``CADICAL``, ``LIBPOLY``, ``KISSAT``, or ``CMS``.

CMake Build Options
-------------------

All options are declared in ``CMakeLists.txt``:

.. list-table::
   :header-rows: 1

   * - Option
     - Default
     - Description
   * - ``HELIX_ENABLE_LTO``
     - ``ON``
     - Enable interprocedural optimization (IPO/LTO) in Release builds
   * - ``HELIX_ENABLE_LTO_CACHE``
     - ``ON``
     - Enable ThinLTO linker cache for fast incremental Release links
   * - ``HELIX_ENABLE_LTO_TESTS``
     - ``OFF``
     - Enable LTO compilation on unit/API test sources when ``HELIX_ENABLE_LTO=ON``
   * - ``HELIX_ENABLE_PCH``
     - ``ON``
     - Use precompiled C++20 STL headers to speed up builds
   * - ``HELIX_ENABLE_ASAN``
     - ``OFF``
     - Enable AddressSanitizer and UndefinedBehaviorSanitizer
   * - ``HELIX_USE_MPFR``
     - ``ON``
     - Use MPFR for concrete FP evaluation (falls back to SymFPU+GMP)
   * - ``HELIX_USE_LIBPOLY``
     - ``ON``
     - Enable LibPoly-backed MCSAT nonlinear arithmetic solver
   * - ``HELIX_LIBPOLY_FALLBACK_DOWNLOAD``
     - ``ON``
     - Auto-download bundled LibPoly ``0.2.1`` if system LibPoly is missing
   * - ``HELIX_FORCE_BUNDLED_LIBPOLY``
     - ``OFF``
     - Always use bundled LibPoly
   * - ``HELIX_CADICAL_FALLBACK_DOWNLOAD``
     - ``ON``
     - Auto-download bundled CaDiCaL ``3.1.1`` if system CaDiCaL ≥ 3.0 is missing
   * - ``HELIX_FORCE_BUNDLED_CADICAL``
     - ``OFF``
     - Always use bundled CaDiCaL
   * - ``HELIX_USE_KISSAT``
     - ``ON``
     - Enable optional Kissat SAT backend when found
   * - ``HELIX_KISSAT_FALLBACK_DOWNLOAD``
     - ``OFF``
     - Auto-download bundled Kissat ``4.0.4`` if missing
   * - ``HELIX_FORCE_BUNDLED_KISSAT``
     - ``OFF``
     - Always use bundled Kissat
   * - ``HELIX_USE_CMS``
     - ``ON``
     - Enable optional CryptoMiniSat SAT backend when found
   * - ``HELIX_CMS_FALLBACK_DOWNLOAD``
     - ``OFF``
     - Auto-download bundled CryptoMiniSat ``5.11.21`` if missing
   * - ``HELIX_FORCE_BUNDLED_CMS``
     - ``OFF``
     - Always use bundled CryptoMiniSat
   * - ``HELIX_BUILD_CLI``
     - ``ON``
     - Build the ``helix`` CLI executable
   * - ``HELIX_BUILD_PROOFCHECK``
     - ``ON``
     - Build the ``helix_proofcheck`` standalone proof checker
   * - ``HELIX_BUILD_C_API``
     - ``ON``
     - Build static C API library (``Helix::api``)
   * - ``HELIX_BUILD_SHARED``
     - ``ON``
     - Build shared library (``libhelix``) for C/Python FFI
   * - ``HELIX_BUILD_PYTHON``
     - ``ON``
     - Enable Python bindings and Python API CTest (implies ``HELIX_BUILD_SHARED=ON``)
   * - ``HELIX_BUILD_TESTS``
     - ``ON`` (top-level)
     - Build unit/API/regression tests and register CTest
   * - ``HELIX_WARNINGS_AS_ERRORS``
     - ``OFF``
     - Treat compiler warnings as errors

Installing & Consuming via CMake
--------------------------------

Install Helix into a prefix:

.. code-block:: bash

   cmake --install build/release --prefix /usr/local

This exports CMake package config files (``HelixConfig.cmake``, ``HelixConfigVersion.cmake``, ``HelixTargets.cmake``) under ``<prefix>/lib/cmake/Helix/`` along with the ``Find*.cmake`` / ``Fetch*.cmake`` helper modules, so downstream projects can use:

.. code-block:: cmake

   find_package(Helix REQUIRED)
   target_link_libraries(my_app PRIVATE Helix::api)

Installing the Python Package
-----------------------------

After building ``libhelix`` (default in Release):

.. code-block:: bash

   pip install -e src/api/python

If ``libhelix.{dylib,so,dll}`` is placed outside the default build directories, set the environment variable ``HELIX_LIBRARY_PATH`` to the library path or its containing directory. See :doc:`Python API </api/python>` for usage details.
