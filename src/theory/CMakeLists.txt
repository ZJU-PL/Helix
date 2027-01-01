target_sources(helix_cdcl PRIVATE
    user_propagator.cpp
)

add_subdirectory(bv)
add_subdirectory(fp)
add_subdirectory(strings)
add_subdirectory(cclosure)
add_subdirectory(linar)
add_subdirectory(nl)
add_subdirectory(difflogic)
add_subdirectory(quant)
add_subdirectory(specrels)
