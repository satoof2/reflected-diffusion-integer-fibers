import ReflectedFiber.Applications.Multiplicity

open ReflectedFiber.Multiplicity

-- Concrete check for non-binary dimensions: 2 × 3 × 4
example :
    sPlus 2 3 4 = 1 * 66 + 3 * 28 + 6 * 15 ∧
    sDistinct 2 3 4 = (1 * 66 + 3 * 28 + 6 * 15) - 4 * 1 * 3 - 3 * 1 * 6 - 2 * 3 * 6 := by
  unfold sDistinct sPlus
  decide

-- Binary 2 × 2 × 2 check: 18 vs 12 directions, 2/9 & 1/3 vs 1/4, trace 1
#check binary_counts
#print axioms binary_counts
#check binary_coefficients
#print axioms binary_coefficients

-- Orthogonal decomposition
#check oneWayKer_eq_sup
#print axioms oneWayKer_eq_sup
#check decomp_unique
#print axioms decomp_unique
#check sum_sq_sub_lt
#print axioms sum_sq_sub_lt
#check rect_quad_sum
#print axioms rect_quad_sum

-- Three lists, duplicate classification, general coefficients, trace = 1
#check U_A_inter_U_B
#print axioms U_A_inter_U_B
#check U_A_inter_U_C
#print axioms U_A_inter_U_C
#check U_B_inter_U_C
#print axioms U_B_inter_U_C
#check U_triple_inter_empty
#print axioms U_triple_inter_empty
#check listMult_mem_one_two
#print axioms listMult_mem_one_two
#check sum_listMult
#print axioms sum_listMult
#check card_U_all_eq_sDistinct
#print axioms card_U_all_eq_sDistinct
#check quadPlus_decomp
#print axioms quadPlus_decomp
#check quadDistinct_decomp
#print axioms quadDistinct_decomp
#check trace_distinct_eq_one
#print axioms trace_distinct_eq_one
#check trace_plus_eq_one
#print axioms trace_plus_eq_one

-- Connections to 46, 21, 42
#check card_swapRep_eq_sDistinct
#print axioms card_swapRep_eq_sDistinct
#check approx_of_marginLimits
#print axioms approx_of_marginLimits
#check positivePoint_of_marginLimits
#print axioms positivePoint_of_marginLimits
#check LimitBody.Approx.exists_scalingLimit
#print axioms LimitBody.Approx.exists_scalingLimit
#check exists_effective_threeWay
#print axioms exists_effective_threeWay
#check effective_threeWay_distinct
#print axioms effective_threeWay_distinct
#check multWeights_ge_inv_sPlus
#print axioms multWeights_ge_inv_sPlus
#check multWeights_quad_eq
#print axioms multWeights_quad_eq
#check multWeights_mixing
#print axioms multWeights_mixing

-- Binary effective matrices
#check binary_effective
#print axioms binary_effective
#check binary_multWeights_quad
#print axioms binary_multWeights_quad

-- Fixed two-way margins and 2 × 2 × 2 alternating generator
#check mem_twoWayKer_iff
#print axioms mem_twoWayKer_iff
#check twoWayKer_inf_pairs_eq_bot
#print axioms twoWayKer_inf_pairs_eq_bot
#check alt222Vec_parity
#print axioms alt222Vec_parity
#check alt222Vec_supp_and_norm
#print axioms alt222Vec_supp_and_norm
#check alt222Vec_not_mem_U_all
#print axioms alt222Vec_not_mem_U_all
#check twoWay222_fiber_interval
#print axioms twoWay222_fiber_interval
#check twoWay222_parameter_speed
#print axioms twoWay222_parameter_speed
