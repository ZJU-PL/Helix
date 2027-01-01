# CHC solving engines (1-to-1 with :chc.engine modes, plus internal ts_common shared by kind & tpa)
target_sources(helix_chc PRIVATE
    # Spacer (IC3/PDR + MBP + IUC + Global Guidance)
    spacer/chc_prop_solver.cpp
    spacer/chc_convex_closure.cpp
    spacer/chc_global_guide.cpp
    spacer/chc_spacer_iuc.cpp
    spacer/chc_spacer.cpp
    spacer/chc_spacer_mbp.cpp
    spacer/chc_spacer_gen.cpp

    # Bottom-up CEGAR + loop templates + template interpolation
    cegar/chc_loop_templates.cpp
    cegar/chc_template_interp.cpp
    cegar/chc_cegar.cpp

    # Internal LinearTS reduction, interpolation, analysis & bounded PDR shared by kind & tpa
    ts_common/chc_linear_ts.cpp
    ts_common/chc_linear_ts_interp.cpp
    ts_common/chc_linear_ts_analysis.cpp
    ts_common/chc_ts_pdr.cpp

    # k-Induction
    kind/chc_kind.cpp

    # Binary Transition Power Abstraction (TPA)
    tpa/chc_tpa.cpp

    # Bit-level IC3/PDR (pure BV/Bool)
    bit_ic3/chc_bit_ic3.cpp
    bit_ic3/chc_bit_ic3_encode.cpp
    bit_ic3/chc_bit_ic3_houdini.cpp
    bit_ic3/chc_bit_ic3_reconstruct.cpp

    # QuIC3 (quantified array IC3)
    quic3/chc_quant_array.cpp
    quic3/chc_quant_array_analysis.cpp

    # ICE-DT learning engine (HoIce-style)
    ice/chc_ice.cpp
    ice/chc_ice_data.cpp
    ice/chc_ice_quals.cpp
    ice/chc_ice_str_teacher.cpp
    ice/chc_ice_sfa.cpp
    ice/chc_ice_weq_diseq.cpp
    ice/chc_ice_pcp.cpp

    # Bounded forward symbolic execution / BMC
    symex/chc_symex.cpp

    # Symbolic abstraction-based abstract interpretation (Interval/Zone/Octagon/Poly + WTO + OMT)
    symabs/chc_symabs_wto.cpp
    symabs/chc_symabs_lbe.cpp
    symabs/chc_symabs_domain.cpp
    symabs/chc_symabs_alpha.cpp
    symabs/chc_symabs_witness.cpp
    symabs/chc_symabs.cpp
)
