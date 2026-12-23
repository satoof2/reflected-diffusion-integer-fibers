import ReflectedFiber.Applications.Dilation

/-!
# Statements, axioms and instances
-/

namespace ReflectedFiber.Dilation.Test

open Filter Set Topology ReflectedFiber.Contract

/-! ### The hypotheses hold for concrete data -/

/-- The four-variable family satisfies the hypotheses of `affine_scales`. No boundedness or common
denominator is supplied. -/
example {d : ℕ} (hd : 0 < d) : ∀ ε, 0 < ε → ε < 1 → ∃ τ, HasCoefficient (Period.family d hd) ε τ ∧
    (∀ L, 0 < τ L) ∧ ∀ L, τ (L + minors (Period.data d)) = τ L :=
  (affine_scales (Period.isAffine d hd) ⟨_, Period.endX_mem hd, _, Period.endY_mem hd, fun h => by
    have : (d : ℝ) ≠ 0 := by positivity
    simpa [Period.endX, Period.endY, this] using congrArg (fun x : E 4 => x 0) h⟩).1

theorem parity_nontrivial : (slopeBody Parity.data ![1]).Nontrivial := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 0], ⟨fun i => ?_, fun i => ?_⟩, WithLp.toLp 2 ![0, 1 / 2],
    ⟨fun i => ?_, fun i => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i; simp [Parity.data, Fin.sum_univ_two]
  · fin_cases i <;> simp
  · fin_cases i; simp [Parity.data, Fin.sum_univ_two]
  · simpa using congrArg (fun x : E 2 => x 0) h

theorem parity_bounded : Bornology.IsBounded (slopeBody Parity.data ![1]) := by
  refine isBounded_slopeBody (b' := 0) ⟨0, le_rfl, by simp⟩ ?_ _
  refine (Set.finite_singleton (0 : Fin 2 → ℤ)).subset fun z hz => ?_
  have h := congrFun hz.2 0
  have h0 := hz.1 0
  have h1 := hz.1 1
  simp [Parity.data, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h h0 h1
  funext i
  fin_cases i <;> simp <;> omega

/-- The slice of `2 x + 2 y = 1` has no integral vertex. The orders hold on the even numbers. -/
example : ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 0 < N → Even N → N₀ ≤ N →
    c * (N : ℝ) ^ sliceDim Parity.data ![1] ≤ (Parity.data.fiber ((N : ℤ) • ![1])).ncard := by
  obtain ⟨c, C, N₀, hc, hC, H⟩ := dilation_order parity_bounded parity_nontrivial
  exact ⟨c, C, N₀, hc, hC, fun N h0 h2 hN =>
    (H N (Parity.feasible_eq ▸ ⟨h0, h2⟩) hN).2.2.1.1⟩

/-- Thin strips of width `2` and of width about `√L` are instances of `Strips`. -/
def two : Wedge.Strips where
  len k := k + 1
  wid _ := 2
  off _ := 0
  len_pos k := k.succ_pos
  wid_pos _ := two_pos
  off_lt _ := two_pos
  tendsto_len := tendsto_add_atTop_nat 1
  thin := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def root : Wedge.Strips where
  len k := (k + 1) ^ 2
  wid k := k + 1
  off _ := 0
  len_pos k := by positivity
  wid_pos k := k.succ_pos
  off_lt k := k.succ_pos
  tendsto_len := (tendsto_pow_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1)
  thin := by
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun k => ?_
    simp only [Function.comp_apply]
    push_cast
    field_simp

/-- Constant width `2`: `ρ = 1 / 2` and `T / L² → 48 / 5 · H(ε)`. -/
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : Tendsto (fun k => (two.family.mixTime k ε : ℝ) /
    (two.len k : ℝ) ^ 2) atTop (𝓝 (48 / 5 * unitTime ε)) := by
  have := two.time (ρ := 2⁻¹) (tendsto_const_nhds.congr fun k => by simp [two]) h0 h1
  convert this using 2
  ring

/-- Diverging width: `ρ = 0` and `T / L² → 8 · H(ε)`. -/
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : Tendsto (fun k => (root.family.mixTime k ε : ℝ) /
    (root.len k : ℝ) ^ 2) atTop (𝓝 (8 * unitTime ε)) := by
  have := root.time (ρ := 0) (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))) h0 h1
  convert this using 2
  ring

example : (Wedge.data.fiber (Wedge.rhs 7 3 0)).ncard = 18 := by
  have := Wedge.card_wedge (L := 7) (h := 3) (by norm_num)
  omega

/-! ### Statements -/

#check @unit_kernel
#check @unit_time
#check @unitTime_spec
#check @line_limit
#check @line_density
#check @width_limit
#check @exists_seeds
#check @feasible_residues
#check @supAbs_le_diameter
#check @choose_le_card
#check @dilation_order
#check @dilation_time
#check @time_card
#check @card_eq_one
#check @feasible_eq_empty
#check @width_le_of_translate
#check @translate_growth
#check @Boxes.cubic_rhs
#check @Boxes.cubic_scales
#check @Parity.feasible_eq
#check @sum_le_of_finite
#check @isBounded_slopeBody
#check @nonempty_slopeBody
#check @exists_denominator
#check @affine_scales
#check @FourVariables.card_family
#check @FourVariables.width_family
#check @FourVariables.coefficient
#check @FourVariables.periodic_time_not_width
#check @four_variable_scales
#check @Wedge.reachable
#check @Wedge.card_wedge
#check @Wedge.card_strip
#check @Wedge.width_wedge
#check @Wedge.speed_fixed
#check @Wedge.speed_wide
#check @Wedge.Strips.exists_labels
#check @Wedge.Strips.density
#check @Wedge.Strips.time
#check @Wedge.Strips.time_uniform
#check @Wedge.missing_wedge

/-! ### Axioms -/

#print axioms unit_kernel
#print axioms unit_time
#print axioms unitTime_spec
#print axioms line_limit
#print axioms line_density
#print axioms width_limit
#print axioms exists_seeds
#print axioms feasible_residues
#print axioms supAbs_le_diameter
#print axioms choose_le_card
#print axioms dilation_order
#print axioms dilation_time
#print axioms time_card
#print axioms card_eq_one
#print axioms feasible_eq_empty
#print axioms width_le_of_translate
#print axioms translate_growth
#print axioms Boxes.cubic_rhs
#print axioms Boxes.cubic_scales
#print axioms Parity.feasible_eq
#print axioms sum_le_of_finite
#print axioms isBounded_slopeBody
#print axioms nonempty_slopeBody
#print axioms exists_denominator
#print axioms affine_scales
#print axioms FourVariables.card_family
#print axioms FourVariables.width_family
#print axioms FourVariables.coefficient
#print axioms FourVariables.periodic_time_not_width
#print axioms four_variable_scales
#print axioms Wedge.reachable
#print axioms Wedge.card_wedge
#print axioms Wedge.card_strip
#print axioms Wedge.width_wedge
#print axioms Wedge.speed_fixed
#print axioms Wedge.speed_wide
#print axioms Wedge.Strips.exists_labels
#print axioms Wedge.Strips.density
#print axioms Wedge.Strips.time
#print axioms Wedge.Strips.time_uniform
#print axioms Wedge.missing_wedge

end ReflectedFiber.Dilation.Test
