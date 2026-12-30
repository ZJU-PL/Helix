target_sources(helix_opt PRIVATE
    opt_value.cpp
    lp_relaxation.cpp
    sat_cnf_encoder.cpp
    sat_maxsat.cpp
    maxsmt_common.cpp
    maxsmt.cpp
    optsmt.cpp
    optsmt_lex_unbounded.cpp
    optsmt_symba.cpp
    bv_box_parallel.cpp
    opt_translator.cpp
    opt_preprocess.cpp
    opt_context.cpp
    opt_exec.cpp
    opt_model_eval.cpp
    opt_parse.cpp
)
