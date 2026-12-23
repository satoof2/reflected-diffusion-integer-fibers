import ReflectedFiber.Consequences.NoCutoff
import ReflectedFiber.Consequences.Period.Example
import ReflectedFiber.Consequences.Period.Slope
import ReflectedFiber.Consequences.Period.Unimodular

/-!
# Affine right hand sides

The section "Affine right hand sides" of `paper/consequences.tex`, with the proofs of
`paper/arithmetic.tex`.

* `affinePeriod`: `Contract.AffinePeriod`. For `b_L = L b + c` with bounded slope body of positive
  dimension, `T_L(ε) / L²` is `τ(L) + o(1)` with `τ > 0`, and every common denominator of the
  vertices is a period of `τ`. For a totally unimodular matrix `τ` is constant.
* `exists_coefficients`: the four-variable family of `Period.Example` has the coefficient `T` for
  `d ∤ L` and `4 / 5 T` for `d ∣ L`, with `T > 0`.
* `periodRealized`: `Contract.PeriodRealized`. The minimal period is `d`, the number of values is 2.
* `dvd_of_eventual_period`: for that family, `d` divides every eventual period of every function
  describing the coefficients up to `o(1)`.

The limit body is that of the whole family. Only the labels, and hence the matrix, depend on the
residue class. Two matrices `C` and `a C` are compared by the time change `q (a t)`.
-/

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Period

open Body Contract

/-! ### Time change -/

section TimeChange

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ} {a : ℝ}

/-- The heat kernel of `a C` is `q (a t)`. -/
theorem isHeatKernel_smul (h : IsHeatKernel K C q) (ha : 0 < a) :
    IsHeatKernel K (a • C) fun t => q (a * t) where
  continuousOn := h.continuousOn.comp (f := fun p : ℝ × V × V => (a * p.1, p.2.1, p.2.2))
    (by fun_prop) fun _ hp => ⟨mul_pos ha hp.1, hp.2⟩
  weak f hf := by
    obtain ⟨G, hG, hd⟩ := h.weak f hf
    refine ⟨fun t => G (a * t), fun t ht => hG _ (mul_pos ha ht), fun v Gv hv t ht => ?_⟩
    have h1 := (hd v Gv hv (a * t) (mul_pos ha ht)).comp t ((hasDerivAt_id t).const_mul a)
    have h2 : form K (a • C) (G (a * t)) Gv = a * form K C (G (a * t)) Gv := by
      rw [form, form, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
      change ⟪a • C (G (a * t) x), Gv x⟫ = _
      rw [real_inner_smul_left]
    have h3 : -form K (a • C) (G (a * t)) Gv = -form K C (G (a * t)) Gv * (a * 1) := by
      rw [h2]; ring
    rw [h3]
    exact h1
  initial f hf := by
    refine (h.initial f hf).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 (a * 0)) := (continuous_const_mul a).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha ht

open scoped Pointwise in
theorem mixTime_smul (ha : 0 < a) (ε : ℝ) :
    Body.mixTime K (fun t => q (a * t)) ε = Body.mixTime K q ε / a := by
  have : {t | 0 < t ∧ worstTV K (fun t => q (a * t)) t ≤ ε} =
      a⁻¹ • {t | 0 < t ∧ worstTV K q t ≤ ε} := by
    ext t
    rw [mem_inv_smul_set_iff₀ ha.ne']
    simp only [mem_ofPred_eq, smul_eq_mul, mul_pos_iff_of_pos_left ha]
    rfl
  rw [Body.mixTime, this, Real.sInf_smul_of_nonneg (inv_nonneg.2 ha.le), smul_eq_mul,
    inv_mul_eq_div]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Symmetric matrices are determined by their quadratic forms. -/
theorem eq_smul_of_quadratic {C' : V →L[ℝ] V} (h : IsPosDef C) (h' : IsPosDef C')
    (hq : ∀ v, ⟪C' v, v⟫ = a * ⟪C v, v⟫) : C' = a • C := by
  have hs : ((C' - a • C : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := fun v w => by
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.symm v w,
      h'.symm v w]
  have h0 := hs.inner_map_self_eq_zero.1 fun v => by
    simp [inner_sub_left, inner_smul_left, hq v]
  exact sub_eq_zero.1 (ContinuousLinearMap.coe_injective h0)

end TimeChange

/-! ### Limits along residue classes -/

section Residues

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {b c : Fin m → ℤ} {L₀ N : ℕ} {ε : ℝ}

theorem mixTime_subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) (j : ℕ) :
    (F.subseq φ hφ).mixTime j ε = F.mixTime (φ j) ε := rfl

/-- Along a subsequence with bounded labels the normalized mixing times converge to a positive
number, the mixing time of any heat kernel of the effective matrix. -/
theorem tendsto_subseq (S : ScalingLimit F) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (Λ : BoundedLabels (F.subseq φ hφ)) {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}
    (hC : IsEffective (S.subseq φ hφ) Λ C) (hq : IsHeatKernel S.body C q) (h0 : 0 < ε)
    (h1 : ε < 1) : 0 < Body.mixTime S.body q ε ∧
      Tendsto (fun j => (F.mixTime (φ j) ε : ℝ) / (F.scale (φ j) : ℝ) ^ 2) atTop
        (𝓝 (Body.mixTime S.body q ε)) := by
  have hq' : IsHeatKernel (S.subseq φ hφ).body C q := hq
  have hp : KernelProperties (S.subseq φ hφ).body q :=
    NoCutoff.kernelProperties (S := S.subseq φ hφ) hC hq'
  have hk : KernelLimit (S.subseq φ hφ) q := Kernel.kernelLimit (S.subseq φ hφ) Λ hC hq'
  have ht := NoCutoff.tendsto_mixTime (S := S.subseq φ hφ) hq' hp hk h0 h1
  simp only [mixTime_subseq] at ht
  exact ⟨(NoCutoff.mixTime_spec (S := S.subseq φ hφ) hq' hp h0 h1).1, ht⟩

/-- A periodic function describes the coefficients if it gives the limit on each residue class. -/
theorem hasCoefficient_of_residues (aff : IsAffine F b c L₀) (hN : 0 < N) {τ : ℕ → ℝ}
    (hτ : ∀ L, τ (L + N) = τ L)
    (h : ∀ r < N, ∃ s, Tendsto (fun j => (F.mixTime (r + (s + j) * N) ε : ℝ) /
      (F.scale (r + (s + j) * N) : ℝ) ^ 2) atTop (𝓝 (τ (r + L₀)))) :
    HasCoefficient F ε τ := by
  have hper (L j : ℕ) : τ (L + j * N) = τ L := by
    induction j with
    | zero => simp
    | succ j ih => rw [add_mul, one_mul, ← add_assoc, hτ, ih]
  refine Metric.tendsto_nhds.2 fun η hη => eventually_of_residues hN fun r hr => ?_
  obtain ⟨s, hs⟩ := h r hr
  have h1 := (tendsto_add_atTop_iff_nat s
    (f := fun j => (F.mixTime (r + j * N) ε : ℝ) / (F.scale (r + j * N) : ℝ) ^ 2)).1
    (by simpa only [add_comm s] using hs)
  filter_upwards [Metric.tendsto_nhds.1 h1 η hη] with j hj
  have h2 : τ (F.scale (r + j * N)) = τ (r + L₀) := by
    rw [aff.scale_eq, add_right_comm, hper]
  rw [h2, Real.dist_eq, sub_zero, ← Real.dist_eq]
  exact hj

/-- **Affine right hand sides.** A common denominator of the vertices is a period of the leading
coefficient, which is positive. Total unimodularity gives a single limit. -/
theorem affinePeriod (F : FiberFamily D) : AffinePeriod F := by
  intro b c L₀ aff hb hP ε h0 h1
  have main (N : ℕ) (hN : 0 < N)
      (hv : ∀ v ∈ extremePoints ℝ (slopeBody D b), ∀ i, ∃ z : ℤ, N * v i = z) :
      ∃ τ, HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧ ∀ L, τ (L + N) = τ L := by
    have sh := Shifts.of_extremePoints hb hN hv
    obtain ⟨S, -, -, -⟩ := exists_scalingLimit aff hb hP sh
    have hres (r : ℕ) : ∃ g : ℝ, 0 < g ∧ ∃ s, Tendsto (fun j =>
        (F.mixTime (r + (s + j) * N) ε : ℝ) / (F.scale (r + (s + j) * N) : ℝ) ^ 2)
        atTop (𝓝 g) := by
      obtain ⟨s, ⟨Λ⟩⟩ := exists_labels aff hb hP.nonempty sh r
      obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq _ (strictMono_residue hN r s)) Λ
      obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body
        (Profile.convex_body S) (Columns.interior_nonempty S) hC.toIsPosDef
      have := tendsto_subseq S _ Λ hC hq h0 h1
      exact ⟨_, this.1, s, this.2⟩
    choose g hg hlim using hres
    have hτ (L : ℕ) : g ((L + N + (N - 1) * L₀) % N) = g ((L + (N - 1) * L₀) % N) := by
      rw [add_right_comm, Nat.add_mod_right]
    refine ⟨fun L => g ((L + (N - 1) * L₀) % N), ?_, fun L => hg _, hτ⟩
    refine hasCoefficient_of_residues aff hN hτ fun r hr => ?_
    have e : (r + L₀ + (N - 1) * L₀) % N = r := by
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
      rw [show r + L₀ + (0 + M + 1 - 1) * L₀ = r + (0 + M + 1) * L₀ by
        simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    simp only [e]
    exact hlim r
  refine ⟨main, fun hA => ?_⟩
  obtain ⟨τ, hτ, hpos, hper⟩ := main 1 one_pos fun v hv i => by
    obtain ⟨z, hz⟩ := integral_of_unimodular hA hv i
    exact ⟨z, by rw [Nat.cast_one, one_mul, hz]⟩
  have hc (L : ℕ) : τ L = τ 0 := by
    induction L with
    | zero => rfl
    | succ L ih => rw [hper, ih]
  exact ⟨τ 0, hpos 0, by simpa only [HasCoefficient, hc] using hτ⟩

end Residues

/-! ### Every period from four variables -/

section Realized

variable {d : ℕ}

theorem mem_slope {x : E 4} : x ∈ slopeBody (data d) slope ↔
    (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3) ∧ d * x 0 + d * x 1 + x 2 = 1 ∧ x 2 + x 3 = 0 := by
  simp [slopeBody, data, slope, Fin.forall_fin_succ, Fin.sum_univ_four]

/-- The end of the slope body on the axis of `x`. -/
noncomputable def endX (d : ℕ) : E 4 := WithLp.toLp 2 ![(d : ℝ)⁻¹, 0, 0, 0]

/-- The end of the slope body on the axis of `y`. -/
noncomputable def endY (d : ℕ) : E 4 := WithLp.toLp 2 ![0, (d : ℝ)⁻¹, 0, 0]

theorem endX_mem (hd : 0 < d) : endX d ∈ slopeBody (data d) slope := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp [mem_slope, endX, this]

theorem endY_mem (hd : 0 < d) : endY d ∈ slopeBody (data d) slope := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp [mem_slope, endY, this]

theorem slope_eq (hd : 0 < d) : slopeBody (data d) slope = segment ℝ (endX d) (endY d) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine Subset.antisymm (fun x hx => ?_)
    (convex_slopeBody.segment_subset (endX_mem hd) (endY_mem hd))
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := mem_slope.1 hx
  refine ⟨d * x 0, d * x 1, by positivity, by positivity, by linarith, ?_⟩
  ext i
  fin_cases i <;> simp [endX, endY] <;> first | field_simp | linarith

theorem slope_shifts (hd : 0 < d) : Shifts (data d) slope d {endX d, endY d} where
  pos := hd
  subset := by
    rintro _ (rfl | rfl)
    exacts [endX_mem hd, endY_mem hd]
  dense := by rw [slope_eq hd, convexHull_pair]; exact subset_closure
  integral := by
    have hd' : (d : ℝ) ≠ 0 := by positivity
    rintro _ (rfl | rfl) i
    · fin_cases i
      · exact ⟨1, by simp [endX, hd']⟩
      all_goals exact ⟨0, by simp [endX]⟩
    · fin_cases i
      · exact ⟨0, by simp [endY]⟩
      · exact ⟨1, by simp [endY, hd']⟩
      all_goals exact ⟨0, by simp [endY]⟩

/-- The limit body of the four-variable family is an interval in the direction of `B`. -/
theorem exists_interval (hd : 0 < d) : ∃ S : ScalingLimit (family d hd), toE moveB ∈ S.V := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hb : Bornology.IsBounded (slopeBody (data d) slope) := by
    rw [slope_eq hd, ← convexHull_pair]
    exact isBounded_convexHull.2 (Set.toFinite _).isBounded
  have hne : endX d ≠ endY d := fun h => by
    simpa [endX, endY, hd'] using congrArg (fun x : E 4 => x 0) h
  obtain ⟨S, p₀, -, hK⟩ := exists_scalingLimit (isAffine d hd) hb
    ⟨_, endX_mem hd, _, endY_mem hd, hne⟩ (slope_shifts hd)
  refine ⟨S, ?_⟩
  have h1 : endX d - p₀ ∈ S.V := S.K_subset_V (hK ▸ mem_image_of_mem _ (endX_mem hd))
  have h2 : endY d - p₀ ∈ S.V := S.K_subset_V (hK ▸ mem_image_of_mem _ (endY_mem hd))
  have e : toE moveB = (d : ℝ) • ((endX d - p₀) - (endY d - p₀)) := by
    rw [sub_sub_sub_cancel_right]
    ext i
    fin_cases i <;> simp [moveB, endX, endY, hd']
  rw [e]
  exact S.V.smul_mem _ (S.V.sub_mem h1 h2)

/-- **The two coefficients.** For the four-variable family `T_L(ε) / L²` is close to `T` when
`d ∤ L` and to `4 / 5 T` when `d ∣ L`. -/
theorem exists_coefficients (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ T : ℝ, 0 < T ∧ HasCoefficient (family d (by omega)) ε
      fun L => if d ∣ L then 4 / 5 * T else T := by
  have hd0 : 0 < d := by omega
  obtain ⟨S, hB⟩ := exists_interval hd0
  -- one layer
  have one (r : ℕ) (hr : ¬ d ∣ r + 1) : ∃ (Λ : BoundedLabels ((family d hd0).subseq _
      (residue_strictMono hd0 r))) (C : S.V →L[ℝ] S.V),
      IsEffective (S.subseq _ (residue_strictMono hd0 r)) Λ C ∧
      ∀ v : S.V, ⟪C v, v⟫ = 1 / 12 * ⟪(v : E 4), toE moveB⟫ ^ 2 := by
    obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq _ (residue_strictMono hd0 r))
      (labels hd0 r _ (mem_one hd0 hr))
    exact ⟨_, C, hC, fun v => speed_one hd0 hB _ _ (hC.formula v)⟩
  -- two layers
  have two (r : ℕ) (hr : d ∣ r + 1) : ∃ (Λ : BoundedLabels ((family d hd0).subseq _
      (residue_strictMono hd0 r))) (C : S.V →L[ℝ] S.V),
      IsEffective (S.subseq _ (residue_strictMono hd0 r)) Λ C ∧
      ∀ v : S.V, ⟪C v, v⟫ = 5 / 48 * ⟪(v : E 4), toE moveB⟫ ^ 2 := by
    obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq _ (residue_strictMono hd0 r))
      (labels hd0 r _ (mem_two hd0 hr))
    exact ⟨_, C, hC, fun v => speed_two hd0 hB (hC.formula v)⟩
  have hnd : ¬ d ∣ 0 + 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  obtain ⟨Λ₁, C₁, hC₁, hv₁⟩ := one 0 hnd
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body
    (Profile.convex_body S) (Columns.interior_nonempty S) hC₁.toIsPosDef
  refine ⟨Body.mixTime S.body q ε, (tendsto_subseq S _ Λ₁ hC₁ hq h0 h1).1, ?_⟩
  refine hasCoefficient_of_residues (isAffine d hd0) hd0 (fun L => by simp) fun r _ => ⟨0, ?_⟩
  simp only [zero_add]
  split_ifs with hr
  · obtain ⟨Λ, C, hC, hv⟩ := two r hr
    have e : C = (5 / 4 : ℝ) • C₁ :=
      eq_smul_of_quadratic hC₁.toIsPosDef hC.toIsPosDef fun v => by rw [hv, hv₁]; ring
    have h2 := (tendsto_subseq S _ Λ hC
      (e ▸ isHeatKernel_smul hq (by norm_num : (0 : ℝ) < 5 / 4)) h0 h1).2
    rw [mixTime_smul (by norm_num)] at h2
    convert h2 using 2
    ring
  · obtain ⟨Λ, C, hC, hv⟩ := one r hr
    have e : C = (1 : ℝ) • C₁ :=
      eq_smul_of_quadratic hC₁.toIsPosDef hC.toIsPosDef fun v => by rw [hv, hv₁]; ring
    rw [one_smul] at e
    exact (tendsto_subseq S _ Λ hC (e ▸ hq) h0 h1).2

/-- **Every minimal period is realized** by four variables, with two different coefficients. -/
theorem periodRealized : PeriodRealized := by
  intro d hd
  refine ⟨2, data d, family d (by omega), slope, offs d, 1, isAffine d _, fun ε h0 h1 => ?_⟩
  obtain ⟨T, hT, h⟩ := exists_coefficients hd h0 h1
  have hne : 4 / 5 * T ≠ T := by linarith
  refine ⟨_, h, fun N => ⟨fun hN => ?_, fun hN L => ?_⟩, ?_⟩
  · have := hN 0
    simp only [zero_add, dvd_zero, ite_true] at this
    by_contra hcon
    rw [ite_eq_right hcon] at this
    exact hne this.symm
  · simp only [Nat.dvd_add_left hN]
  · have : range (fun L => if d ∣ L then 4 / 5 * T else T) = {4 / 5 * T, T} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨L, rfl⟩
        by_cases hL : d ∣ L <;> simp [hL]
      · rintro _ (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, ite_eq_right fun h => by have := Nat.le_of_dvd one_pos h; omega⟩
    rw [this, ncard_pair hne]

/-- For the four-variable family, `d` divides every eventual period of any function that describes
the coefficients up to `o(1)`. -/
theorem dvd_of_eventual_period (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {τ : ℕ → ℝ}
    (hτ : HasCoefficient (family d (by omega)) ε τ) {N L₁ : ℕ}
    (hN : ∀ L ≥ L₁, τ (L + N) = τ L) : d ∣ N := by
  obtain ⟨T, hT, h⟩ := exists_coefficients hd h0 h1
  by_contra hcon
  -- the two descriptions differ by `o(1)` along all sizes
  have h2 : Tendsto (fun L => τ L - if d ∣ L then 4 / 5 * T else T) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := h.sub hτ
    rw [sub_zero] at this
    exact this.congr fun k => sub_sub_sub_cancel_left _ _ _
  have hm : Tendsto (fun j : ℕ => j * d) atTop atTop :=
    tendsto_id.atTop_mul_const' (by omega)
  have h3 := (h2.comp ((tendsto_add_atTop_nat N).comp hm)).sub (h2.comp hm)
  have h4 : Tendsto (fun _ : ℕ => 4 / 5 * T - T) atTop (𝓝 (0 - 0)) := by
    refine h3.congr' ?_
    filter_upwards [hm.eventually_ge_atTop L₁] with j hj
    have a1 : ¬ d ∣ j * d + N := fun h => hcon ((Nat.dvd_add_right (dvd_mul_left d j)).1 h)
    simp only [Function.comp_apply, hN _ hj, dvd_mul_left, ite_true, a1, ite_false]
    ring
  have := tendsto_nhds_unique h4 tendsto_const_nhds
  linarith

end Realized

end ReflectedFiber.Period
