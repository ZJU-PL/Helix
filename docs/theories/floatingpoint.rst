Floating-Point Arithmetic
=========================

Helix supports IEEE-754 floating-point arithmetic (``FloatingPoint``, ``RoundingMode``) via bit-accurate **SymFPU** word-blasting into its bit-vector stack (``src/theory/fp/``), plus optional **MPFR** acceleration for concrete floating-point evaluation.

Components
----------

* ``fp_word_blaster.{hpp,cpp}``: Modeled on Bitwuzla's ``fp::WordBlaster``. Unpacks IEEE-754 format ``(eb, sb)`` terms into ``BitVec`` fields (``nan``, ``inf``, ``zero``, ``sign``, ``exp``, ``sig``), tracks leaf validity axioms, and introduces internal UF helpers for partial operators (``fp.min``, ``fp.max``, ``fp.to_sbv``, ``fp.to_ubv``).
* ``fp_rewriter.{hpp,cpp}``: Floating-point simplification and rewriting rules.
* ``symfpu_wrapper.{hpp,cpp}`` & ``symfpu_concrete.hpp``: Wraps vendored SymFPU (``third_party/symfpu/``, including experimental-format patches).
* ``fp_value.{hpp,cpp}`` & ``rounding_mode.hpp``: Concrete IEEE-754 values using MPFR when built with ``HELIX_USE_MPFR=ON`` and MPFR is found; automatically falls back to SymFPU+GMP otherwise.

Supported Sorts, Rounding Modes & Operators
-------------------------------------------

* **Sorts**: ``(_ FloatingPoint eb sb)``, ``Float16``, ``Float32``, ``Float64``, ``Float128``, ``RoundingMode``
* **Rounding modes**: ``RNE`` / ``roundNearestTiesToEven``, ``RNA`` / ``roundNearestTiesToAway``, ``RTP`` / ``roundTowardPositive``, ``RTN`` / ``roundTowardNegative``, ``RTZ`` / ``roundTowardZero``
* **Constants**: ``+zero``, ``-zero``, ``+oo``, ``-oo``, ``NaN``, ``(fp sign exp sig)``
* **Arithmetic**: ``fp.abs``, ``fp.neg``, ``fp.add``, ``fp.sub``, ``fp.mul``, ``fp.div``, ``fp.fma``, ``fp.sqrt``, ``fp.rem``, ``fp.roundToIntegral``, ``fp.min``, ``fp.max``
* **Predicates**: ``fp.leq``, ``fp.lt``, ``fp.geq``, ``fp.gt``, ``fp.eq``, ``fp.isNormal``, ``fp.isSubnormal``, ``fp.isZero``, ``fp.isInfinite``, ``fp.isNaN``, ``fp.isNegative``, ``fp.isPositive``
* **Conversions**: ``to_fp``, ``to_fp_unsigned``, ``fp.to_ubv``, ``fp.to_sbv``, ``fp.to_real``
