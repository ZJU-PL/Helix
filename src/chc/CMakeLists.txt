# Core CHC infrastructure (IR, parser, preprocessor, verifier, contracts, portfolio orchestrator)
target_sources(helix_chc PRIVATE
    chc_clause.cpp
    chc_engine_contract.cpp
    chc_parser.cpp
    chc_verifier.cpp
    chc_preprocessor.cpp
    chc_solver.cpp
)

add_subdirectory(analysis)
add_subdirectory(encoding)
add_subdirectory(engines)
