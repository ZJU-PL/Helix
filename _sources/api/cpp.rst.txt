C++ API
=======

The C++ API is a header-only Z3-compatible RAII wrapper located in ``include/helix/helix++.h``. It manages reference counts automatically and converts C API errors into ``helix::exception``.

Quickstart
----------

.. code-block:: cpp

   #include <helix/helix++.h>
   #include <cassert>
   #include <iostream>

   int main() {
       helix::context c;
       helix::expr x = c.int_const("x");
       helix::expr y = c.int_const("y");

       helix::solver s(c, "QF_LIA");
       s.add(x + y == 10);
       s.add(x - y == 4);

       assert(s.check() == helix::sat);
       helix::model m = s.get_model();
       std::cout << "x = " << m.eval(x) << ", y = " << m.eval(y) << "\n";
       return 0;
   }

Compile and link against an installed Helix prefix via CMake:

.. code-block:: cmake

   find_package(Helix REQUIRED)
   target_link_libraries(my_app PRIVATE Helix::api)

Core Classes
------------

.. list-table::
   :header-rows: 1

   * - Class
     - Role
   * - ``helix::config``
     - Key-value configuration passed to ``helix::context``
   * - ``helix::context``
     - Owns the AST arena, sorts, symbols, error state, and AST print mode
   * - ``helix::symbol``
     - Integer or string identifier
   * - ``helix::params`` / ``helix::param_descrs``
     - Typed parameter maps for solvers, tactics, optimizers, and fixedpoint engines
   * - ``helix::ast``
     - Base handle for reference-counted AST nodes
   * - ``helix::sort``
     - Sorts (``bool_sort``, ``int_sort``, ``real_sort``, ``bv_sort``, ``ff_sort``, ``array_sort``, ``uninterpreted_sort``, datatypes/tuples/enums)
   * - ``helix::func_decl``
     - Function, constant, constructor, and special-relation declarations (``partial_order``, ``linear_order``, ``piecewise_linear_order``, ``tree_order``, ``transitive_closure``)
   * - ``helix::expr``
     - Terms and formulas with overloaded arithmetic, bitwise, Boolean, and comparison operators
   * - ``helix::ast_vector_tpl<T>`` / ``helix::expr_vector``
     - Reference-counted AST vectors with STL-style iterators
   * - ``helix::ast_map``
     - Context-local map from AST to AST
   * - ``helix::model``
     - Satisfying assignment with ``eval(...)``, ``extrapolate(...)`` (``model_extrapolate``), ``get_const_interp(...)``, ``get_func_interp(...)``, ``size()``, and ``translate(...)``
   * - ``helix::func_interp`` / ``helix::func_entry``
     - Finite function interpretation tables in models
   * - ``helix::stats``
     - Solver statistics snapshot
   * - ``helix::solver``
     - Incremental SMT solver with ``add``, ``push``, ``pop``, ``reset``, ``check``, ``consequences``, ``cube`` / ``cubes``, ``set_initial_value``, ``prefer``, ``reset_preferences``, ``get_model``, ``model_core_string``, ``block_model``, ``block_model_values``, ``timeout_core``, ``unsat_core``, ``proof``, ``proof_string``, ``interpolants``, ``get_abduct``, ``get_abduct_next``, ``from_string``, ``interrupt``
   * - ``helix::sygus`` / ``helix::sygus_grammar``
     - SyGuS-IF 2.1 synthesis solver (``synth_fun``, ``synth_inv``, ``define_fun``, ``add_constraint``, ``add_assume``, ``add_inv_constraint``, ``check_synth``, ``check_synth_next``, ``num_solutions``, ``solution``, ``solution_string``) and CFG grammars
   * - ``helix::user_propagator_base``
     - Custom theory propagator base class (``push``, ``pop``, ``fixed``, ``final``, ``eq``, ``diseq``, ``created``, ``decide``, ``on_binding``, ``propagate``, ``conflict``, ``next_split``)
   * - ``helix::optimize``
     - Optimization Modulo Theories (``add``, ``add_soft``, ``maximize``, ``minimize``, ``check``, ``lower``, ``upper``, ``get_model``, ``from_string``)
   * - ``helix::fixedpoint``
     - CHC/Horn solver (``register_relation``, ``add_rule``, ``add_fact``, ``query``, ``get_answer``, ``get_cover_delta``, ``from_string``)
   * - ``helix::goal`` / ``helix::tactic`` / ``helix::probe`` / ``helix::apply_result``
     - Goal/tactic rewriting and probing infrastructure
   * - ``helix::parser_context``
     - Incremental SMT-LIB 2 expression parser
   * - ``helix::exception``
     - Exception thrown when the underlying ``Helix_context`` records an error

Key Idioms
----------

Craig Interpolation
^^^^^^^^^^^^^^^^^^^

.. code-block:: cpp

   helix::config cfg;
   cfg.set("produce_interpolants", "true");
   helix::context c(cfg);
   helix::expr a = c.int_const("a");
   helix::expr b = c.int_const("b");
   helix::expr p1 = c.bool_const("p1");
   helix::expr p2 = c.bool_const("p2");

   helix::solver s(c);
   s.add(a >= 10 && b == a + 1, p1);
   s.add(b <= 5, p2);
   assert(s.check() == helix::unsat);

   helix::expr_vector parts(c);
   parts.push_back(p1);
   parts.push_back(p2);
   // Sequence interpolation (start_of_subtree = {0, 0}) or tree interpolation:
   helix::expr_vector itps = s.interpolants(parts, {0, 0});

Proof Retrieval
^^^^^^^^^^^^^^^

.. code-block:: cpp

   helix::config cfg;
   cfg.set("proof", "true");
   cfg.set("proof-format", "alethe"); // or "resolute" / "lrat"
   helix::context c(cfg);
   // ... assert & check() == unsat ...
   helix::expr pf_ast = s.proof();
   std::string pf_text = s.proof_string();

Custom User Propagator
^^^^^^^^^^^^^^^^^^^^^^

Subclass ``helix::user_propagator_base`` to attach callbacks directly to the CDCL(T) search loop (``push``, ``pop``, ``fixed``, ``final``, ``eq``, ``diseq``, ``created``, ``decide``, ``on_binding``). Callbacks can watch expressions, filter quantifier instantiations, record custom equalities/conflicts, and steer branching via ``next_split``.

Multiple Solvers per Context
^^^^^^^^^^^^^^^^^^^^^^^^^^^^

Each ``helix::solver`` owns its own internal ``HelixSolver``/``Theory`` arena, so calling ``reset()``, ``pop()``, ``set_logic()``, or ``from_string()`` on one solver never invalidates ASTs owned by the parent ``context`` or sibling solvers.

See ``tests/api/test_cpp_api.cpp`` and :doc:`Examples </examples/examples>` for more patterns.
