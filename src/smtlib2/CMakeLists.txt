target_sources(helix_cdcl PRIVATE
    smtlib2_parser.cpp
    helix_solver.cpp
    helix_solver_consequences.cpp
    helix_solver_model.cpp
    helix_solver_proof_core.cpp
    helix_solver_side_engines.cpp
    side_engine_hooks.cpp
)

target_sources(helix_core PRIVATE
    portfolio_driver.cpp
    side_engine_registry.cpp
)
