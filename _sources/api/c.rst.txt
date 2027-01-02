C API
=====

The C API is exposed through ``<helix/helix.h>`` (which includes ``include/helix/helix_api.h``, ``helix_macros.h``, and ``helix_ast_containers.h``). It mirrors Z3's C API conventions and provides a stable ABI for C applications and language bindings.

Quickstart
----------

.. code-block:: c

   #include <helix/helix.h>
   #include <assert.h>
   #include <stdio.h>

   int main(void) {
       Helix_config cfg = Helix_mk_config();
       Helix_set_param_value(cfg, "model", "true");
       Helix_context ctx = Helix_mk_context_rc(cfg);
       Helix_del_config(cfg);

       Helix_sort int_s = Helix_mk_int_sort(ctx);
       Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "x"), int_s);
       Helix_inc_ref(ctx, x);
       Helix_ast ten = Helix_mk_int(ctx, 10, int_s);
       Helix_inc_ref(ctx, ten);

       Helix_ast args[2] = { x, ten };
       Helix_ast eq = Helix_mk_eq(ctx, x, ten);
       Helix_inc_ref(ctx, eq);

       Helix_solver s = Helix_mk_solver(ctx);
       Helix_solver_inc_ref(ctx, s);
       Helix_solver_assert(ctx, s, eq);
       assert(Helix_solver_check(ctx, s) == HELIX_L_TRUE);

       Helix_model m = Helix_solver_get_model(ctx, s);
       Helix_model_inc_ref(ctx, m);
       printf("%s\n", Helix_model_to_string(ctx, m));

       Helix_model_dec_ref(ctx, m);
       Helix_solver_dec_ref(ctx, s);
       Helix_dec_ref(ctx, eq);
       Helix_dec_ref(ctx, ten);
       Helix_dec_ref(ctx, x);
       Helix_del_context(ctx);
       return 0;
   }

Reference Counting & Contexts
-----------------------------

Helix provides two context constructors:

* ``Helix_mk_context(cfg)``: Context owns returned ASTs until ``Helix_del_context(ctx)`` (simple lifecycle for short-lived queries).
* ``Helix_mk_context_rc(cfg)``: Explicit reference counting. Call ``Helix_inc_ref`` / ``Helix_dec_ref`` for ASTs and the matching ``Helix_<type>_inc_ref`` / ``Helix_<type>_dec_ref`` for ``solver``, ``model``, ``params``, ``ast_vector``, ``ast_map``, ``stats``, ``optimize``, ``fixedpoint``, ``sygus``, ``sygus_grammar``, ``goal``, ``tactic``, etc.

For managed runtimes where GC finalizers run on background threads, call:

.. code-block:: c

   Helix_enable_concurrent_dec_ref(ctx);

This makes cross-thread ``dec_ref`` calls safely defer release work to the owning thread.

Error Handling
--------------

Query and clear context error state using:

* ``Helix_get_error_code(ctx)`` → returns ``Helix_error_code`` (``HELIX_OK``, ``HELIX_INVALID_ARG``, ``HELIX_SORT_ERROR``, etc.)
* ``Helix_get_error_msg(ctx, code)`` → static human-readable message string
* ``Helix_context_reset_error_code(ctx)`` → clears the last error code
* ``Helix_set_error_handler(ctx, handler)`` → registers ``void (*handler)(Helix_context, Helix_error_code)`` (pass ``NULL`` to suppress the default handler and poll error codes manually)

Major Function Groups
---------------------

All functions live in ``include/helix/helix_api.h``:

* **Version & Config**: ``Helix_get_version``, ``Helix_get_full_version``, ``Helix_mk_config``, ``Helix_set_param_value``, ``Helix_global_param_*``
* **Context & Printing**: ``Helix_mk_context``, ``Helix_mk_context_rc``, ``Helix_del_context``, ``Helix_interrupt``, ``Helix_set_ast_print_mode`` (``HELIX_PRINT_SMTLIB2_COMPLIANT``, ``HELIX_PRINT_SMTLIB2_CSE``)
* **Symbols, Params & Containers**: ``Helix_mk_int_symbol``, ``Helix_mk_string_symbol``, ``Helix_mk_params``, ``Helix_mk_ast_vector``, ``Helix_mk_ast_map``
* **Sorts & Datatypes**: Bool, Int, Real, BitVec, Array, Uninterpreted, Tuple, Enumeration, recursive Datatypes (``Helix_mk_constructor``, ``Helix_mk_datatype``, ``Helix_mk_datatypes``), FloatingPoint, String, RegLan, FiniteField (``Helix_mk_finite_field_sort``)
* **Terms & Operators**: Core Boolean & PB (``at-most``, ``at-least``, ``pble``, ``pbge``, ``pbeq``), Arithmetic (``+``, ``-``, ``*``, ``/``, ``div``, ``mod``, ``abs``, ``to_real``, ``to_int``, ``is_int``), Bit-Vectors (including ``bv*o`` overflow ops), Floating-Point, Strings/Regex, Arrays, FiniteField (``Helix_mk_ff_numeral``, ``Helix_mk_ff_neg``, ``Helix_mk_ff_add``, ``Helix_mk_ff_sub``, ``Helix_mk_ff_mul``, ``Helix_mk_ff_bitsum``), Special Relations (``Helix_mk_partial_order``, ``Helix_mk_linear_order``, ``Helix_mk_piecewise_linear_order``, ``Helix_mk_tree_order``, ``Helix_mk_transitive_closure``), Quantifiers
* **Solver**: ``Helix_mk_solver``, ``Helix_mk_solver_for_logic``, ``Helix_solver_assert``, ``Helix_solver_assert_and_track``, ``Helix_solver_check``, ``Helix_solver_get_consequences``, ``Helix_solver_cube``, ``Helix_solver_set_initial_value``, ``Helix_solver_prefer``, ``Helix_solver_reset_preferences``, ``Helix_solver_get_model``, ``Helix_solver_get_model_core_string``, ``Helix_solver_block_model``, ``Helix_solver_block_model_values``, ``Helix_solver_get_timeout_core``, ``Helix_solver_get_unsat_core``, ``Helix_solver_get_proof``, ``Helix_solver_get_proof_string``, ``Helix_solver_get_interpolants``, ``Helix_solver_get_abduct``, ``Helix_solver_get_abduct_next``, ``Helix_solver_interrupt``
* **Models & Projection**: ``Helix_model_eval``, ``Helix_model_extrapolate``, ``Helix_qe_model_project``, ``Helix_qe_model_project_skolem``, ``Helix_qe_model_project_with_witness``, ``Helix_qe_lite``, ``Helix_model_translate``
* **SyGuS & Grammars**: ``Helix_mk_sygus``, ``Helix_mk_sygus_for_logic``, ``Helix_mk_sygus_grammar`` (``add_nt``, ``add_rule``, ``add_op_rule``, ``add_any_constant``, ``add_any_variable``, ``to_string``), ``Helix_sygus_declare_var``, ``Helix_sygus_synth_fun``, ``Helix_sygus_synth_inv``, ``Helix_sygus_define_fun``, ``Helix_sygus_add_constraint``, ``Helix_sygus_add_assume``, ``Helix_sygus_add_inv_constraint``, ``Helix_sygus_push``, ``Helix_sygus_pop``, ``Helix_sygus_reset``, ``Helix_sygus_check_synth``, ``Helix_sygus_check_synth_next``, ``Helix_sygus_get_num_solutions``, ``Helix_sygus_get_solution``, ``Helix_sygus_get_solution_string``
* **User Propagator**: callback registration (``fixed``, ``final``, ``eq``, ``diseq``, ``created``, ``decide``, ``Helix_solver_propagate_on_binding``) and ``next_split`` / ``propagate_consequence`` hooks
* **Optimization**: ``Helix_mk_optimize``, ``Helix_optimize_assert_soft``, ``Helix_optimize_maximize``, ``Helix_optimize_minimize``, ``Helix_optimize_check``, ``Helix_optimize_get_lower``, ``Helix_optimize_get_upper``, ``Helix_optimize_get_model``
* **Fixedpoint (CHC)**: ``Helix_mk_fixedpoint``, ``Helix_fixedpoint_register_relation``, ``Helix_fixedpoint_add_rule``, ``Helix_fixedpoint_add_fact``, ``Helix_fixedpoint_query``, ``Helix_fixedpoint_get_answer``, ``Helix_fixedpoint_get_cover_delta``
* **Tactics / Goals / Probes**: ``Helix_mk_goal``, ``Helix_mk_tactic``, ``Helix_tactic_apply``, ``Helix_mk_probe``
