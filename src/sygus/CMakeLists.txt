# Stateless SyGuS term/grammar/eval/rewriter/enumerator infrastructure used by
# theory/quant/sygus_inst.cpp and smtlib2/smtlib2_parser.cpp inside helix_cdcl.
target_sources(helix_cdcl PRIVATE
    sygus_rewriter.cpp
    sygus_eval.cpp
    sygus_grammar.cpp
    sygus_grammar_cons.cpp
    sygus_grammar_norm.cpp
    sygus_enumerator.cpp
)

# Full SyGuS / Abduction / FindSynth / SyGuS-Inference solver library.
target_sources(helix_sygus PRIVATE
    sygus_smart_enum.cpp
    sygus_sampler.cpp
    find_synth.cpp
    sygus_verifier.cpp
    sygus_cegis.cpp
    sygus_unif.cpp
    sygus_pbe.cpp
    sygus_solver.cpp
    cegis_core_connective.cpp
    sygus_abduct.cpp
    sygus_reconstruct.cpp
    sygus_single_inv.cpp
    sygus_inference.cpp
)
