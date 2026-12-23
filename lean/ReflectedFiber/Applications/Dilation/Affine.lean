import ReflectedFiber.Applications.Dilation.Limit
import ReflectedFiber.Applications.UniformOrder
import FiberMix.RationalSlice

/-!
# Affine right hand sides: hypotheses, period and width

`paper/arithmetic.tex`, "An integral shift along a ray" and "Stabilization". Period proves
`Period.affinePeriod` for a bounded slope body `P = {x ≥ 0 : A x = b}` and a given common denominator
of its vertices. Here the hypotheses are derived from what the paper assumes: finite nonempty fibers
with right hand sides `L b + c`.

* `sum_le_of_finite`: `|z| ≤ C |A z|` for `z ≥ 0`, because the recession cone is trivial.
* `isBounded_slopeBody`, `nonempty_slopeBody`: `P` is bounded and nonempty.
* `exists_denominator`: the vertices of `P` have a common denominator, even if there were infinitely
  many of them, since it is a product of minors of `A`.
* `affine_scales`: the coefficient of `T_L / L²` is periodic; `D_L / L` converges.
-/

noncomputable section

open Filter Metric Set Topology
open ReflectedFiber.Contract (slopeBody IsAffine HasCoefficient)
open FiberMix (Between)

namespace ReflectedFiber.Dilation

variable {m n : ℕ} {D : MoveData m n} {b c : Fin m → ℤ}

/-! ### The recession cone -/

/-- A nonempty finite fiber excludes nonzero nonnegative solutions of `A u = 0`. The rational
direction comes from the slice of `A` with the additional row `∑ u = 1`. -/
theorem recession_trivial {b : Fin m → ℤ} (hne : (D.fiber b).Nonempty) (hfin : (D.fiber b).Finite)
    {u : Fin n → ℝ} (h0 : 0 ≤ u) (hA : ∀ i, ∑ j, (D.A i j : ℝ) * u j = 0) : u = 0 := by
  by_contra hu
  have hs : 0 < ∑ j, u j := (Finset.sum_nonneg fun j _ => h0 j).lt_of_ne fun h => hu (funext fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).1 h.symm j (Finset.mem_univ j))
  let A' : Matrix (Option (Fin m)) (Fin n) ℤ := fun i j => i.elim 1 fun i => D.A i j
  let b' : Option (Fin m) → ℤ := fun i => i.elim 1 fun _ => 0
  have hmem : (fun j => u j / ∑ j, u j) ∈ FiberMix.realSlice A' b' := by
    refine ⟨fun j => div_nonneg (h0 j) hs.le, fun i => ?_⟩
    rcases i with _ | i
    · simp [A', b', ← Finset.sum_div, hs.ne']
    · simp only [A', b', Option.elim, Int.cast_zero, ← mul_div_assoc, ← Finset.sum_div, hA, zero_div]
  obtain ⟨h, w, hh, hw0, hw, -⟩ := FiberMix.exists_rat_affine_points A' b' ⟨_, hmem⟩
  have w1 : ∑ j, w 0 j = h := by
    have := congrFun (hw 0) none
    simpa [Matrix.mulVec, dotProduct, A', b'] using this
  have w2 : D.A.mulVec (w 0) = 0 := funext fun i => by
    have := congrFun (hw 0) (some i)
    simpa [Matrix.mulVec, dotProduct, A', b'] using this
  obtain ⟨z, hz⟩ := hne
  have hz' (j : ℕ) : z + j • w 0 ∈ D.fiber b :=
    ⟨add_nonneg hz.1 (nsmul_nonneg (hw0 0) j), by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, w2, smul_zero, add_zero, hz.2]⟩
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => z + j • w 0) (fun i j hij => ?_)
    hz' hfin
  · have h1 := congrArg (fun v : Fin n → ℤ => ∑ l, v l) (add_left_cancel hij)
    simp only [Pi.smul_apply, nsmul_eq_mul, ← Finset.mul_sum, w1] at h1
    have : (h : ℤ) ≠ 0 := by omega
    exact_mod_cast mul_right_cancel₀ this h1

/-- The unit simplex. -/
private def simplex (n : ℕ) : Set (Fin n → ℝ) := {u | 0 ≤ u ∧ ∑ j, u j = 1}

private theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ fun u hu =>
    ⟨hu.1, fun j => ?_⟩
  · exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · exact (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ j)).trans hu.2.le

/-- **Linear bound.** `∑ z ≤ C ∑ |A z|` for `z ≥ 0`. -/
theorem sum_le_of_finite {b : Fin m → ℤ} (hne : (D.fiber b).Nonempty) (hfin : (D.fiber b).Finite) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin n → ℝ, 0 ≤ z →
      ∑ j, z j ≤ C * ∑ i, |∑ j, (D.A i j : ℝ) * z j| := by
  let f (u : Fin n → ℝ) : ℝ := ∑ i, |∑ j, (D.A i j : ℝ) * u j|
  have hf : Continuous f := by fun_prop
  have hf0 (u) : 0 ≤ f u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases (simplex n).eq_empty_or_nonempty with he | hs
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    have : IsEmpty (Fin n) := by
      by_contra h
      rw [not_isEmpty_iff] at h
      have : (Pi.single h.some 1 : Fin n → ℝ) ∈ simplex n :=
        ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
      rwa [he] at this
    rw [one_mul, Fintype.sum_empty]
    exact hf0 z
  obtain ⟨u, hu, hmin⟩ := (isCompact_simplex n).exists_isMinOn hs hf.continuousOn
  have hpos : 0 < f u := (hf0 u).lt_of_ne fun h => by
    have h1 := recession_trivial hne hfin hu.1 fun i => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h.symm i (Finset.mem_univ i))
    have := hu.2
    simp [h1] at this
  refine ⟨(f u)⁻¹, inv_pos.2 hpos, fun z hz => ?_⟩
  rcases (Finset.sum_nonneg fun j _ => hz j).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (inv_nonneg.2 hpos.le) (hf0 z)
  · have hm : (∑ j, z j)⁻¹ • z ∈ simplex n :=
      ⟨fun j => mul_nonneg (inv_nonneg.2 h.le) (hz j), by
        simp [← Finset.mul_sum, inv_mul_cancel₀ h.ne']⟩
    have h1 : f u ≤ f ((∑ j, z j)⁻¹ • z) := hmin hm
    have h2 : f ((∑ j, z j)⁻¹ • z) = (∑ j, z j)⁻¹ * f z := by
      simp only [f, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (∑ j, z j)⁻¹, ← Finset.mul_sum,
        abs_mul, abs_of_pos (inv_pos.2 h)]
    rw [h2, inv_mul_eq_div, le_div_iff₀ h] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact h1

theorem isBounded_slopeBody {b' : Fin m → ℤ} (hne : (D.fiber b').Nonempty)
    (hfin : (D.fiber b').Finite) (b : Fin m → ℤ) : Bornology.IsBounded (slopeBody D b) := by
  obtain ⟨C, hC, h⟩ := sum_le_of_finite hne hfin
  refine isBounded_iff_forall_norm_le.2 ⟨C * ∑ i, |(b i : ℝ)|, fun x hx => ?_⟩
  have h1 := h (fun j => x j) hx.1
  simp only [hx.2] at h1
  refine le_trans ?_ h1
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun j _ => hx.1 j)]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hx.1 j

variable {F : FiberFamily D} {L₀ : ℕ}

/-- **The slope body is nonempty**, by scaling and taking limits. -/
theorem nonempty_slopeBody (aff : IsAffine F b c L₀) : (slopeBody D b).Nonempty := by
  obtain ⟨C, hC, h⟩ := sum_le_of_finite (F.nonempty 0) (F.finite 0)
  choose z hz using F.nonempty
  let x (k : ℕ) : Fin n → ℝ := fun j => (z k j : ℝ) / F.scale k
  have hL (k) := F.scale_cast_pos k
  have hx0 (k) : 0 ≤ x k := fun j => div_nonneg (Int.cast_nonneg ((hz k).1 j)) (hL k).le
  have hxA (k i) : ∑ j, (D.A i j : ℝ) * x k j = b i + c i / F.scale k := by
    have h1 := congrFun (hz k).2 i
    rw [aff.rhs_eq] at h1
    have h2 : ∑ j, (D.A i j : ℝ) * z k j = F.scale k * b i + c i := by
      simp only [Matrix.mulVec, dotProduct] at h1
      exact_mod_cast h1
    simp only [x, ← mul_div_assoc, ← Finset.sum_div, h2]
    have := (hL k).ne'
    field_simp
  have hbox (k) : x k ∈ Icc (0 : Fin n → ℝ) fun _ => C * ∑ i, (|(b i : ℝ)| + |(c i : ℝ)|) := by
    refine ⟨hx0 k, fun j => ?_⟩
    refine (Finset.single_le_sum (fun j _ => hx0 k j) (Finset.mem_univ j)).trans
      ((h _ (hx0 k)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC.le
    rw [hxA]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos (hL k)]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast F.scale_pos k)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨WithLp.toLp 2 y, hy.1, fun i => ?_⟩
  have h1 : Tendsto (fun k => ∑ j, (D.A i j : ℝ) * x (φ k) j) atTop
      (𝓝 (∑ j, (D.A i j : ℝ) * y j)) :=
    tendsto_finsetSum _ fun j _ => ((tendsto_pi_nhds.1 hlim j).const_mul _)
  have h2 : Tendsto (fun k => ∑ j, (D.A i j : ℝ) * x (φ k) j) atTop (𝓝 (b i + 0)) := by
    simp only [hxA]
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_natCast_atTop_atTop.comp (F.tendsto_scale.comp hφ.tendsto_atTop)
  rw [add_zero] at h2
  exact tendsto_nhds_unique h1 h2

/-! ### A common denominator -/

open Classical in
variable (D) in
/-- The product of the absolute values of all nonzero minors of `A`. -/
def minors : ℕ := ∏ p : Σ s : Finset (Fin n), (s → Fin m),
  if (D.A.submatrix p.2 (Subtype.val : p.1 → Fin n)).det = 0 then 1
    else (D.A.submatrix p.2 (Subtype.val : p.1 → Fin n)).det.natAbs

variable (D) in
theorem minors_pos : 0 < minors D := Finset.prod_pos fun p _ => by
  split_ifs with h
  · exact one_pos
  · exact Int.natAbs_pos.2 h

/-- **Vertices have a common denominator**: the columns in the support are independent, so Cramer's
rule applies to one of the finitely many minors. -/
theorem exists_denominator {v : E n} (hv : v ∈ extremePoints ℝ (slopeBody D b)) (i : Fin n) :
    ∃ z : ℤ, (minors D : ℝ) * v i = z := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j => v j ≠ 0
  have hsv (j) : j ∈ s ↔ v j ≠ 0 := by simp [s]
  let M : Matrix (Fin m) s ℝ := fun i j => D.A i j
  have ext0 (g : s → ℝ) (i : Fin m) :
      ∑ j, (D.A i j : ℝ) * (if h : j ∈ s then g ⟨j, h⟩ else 0) = ∑ j : s, (D.A i j : ℝ) * g j := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by
      rw [dite_eq_right hj, mul_zero]).symm.trans ?_
    refine (Finset.sum_coe_sort s fun j =>
      (D.A i j : ℝ) * (if h : j ∈ s then g ⟨j, h⟩ else 0)).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.2]
  have hM (g : s → ℝ) (hg : M.mulVec g = 0) : g = 0 := by
    have h1 := Period.eq_zero_of_extreme hv
      (u := WithLp.toLp 2 fun j => if h : j ∈ s then g ⟨j, h⟩ else 0)
      (fun i => (ext0 g i).trans (congrFun hg i)) (fun j hj => by simp [hsv, hj])
    funext j
    have h2 := congrArg (fun x : E n => x j) h1
    simpa [j.2] using h2
  obtain ⟨f, hf⟩ := Period.exists_rows M hM
  let Q : Matrix s s ℤ := D.A.submatrix f Subtype.val
  have hQ : M.submatrix f id = Q.map (Int.castRingHom ℝ) := rfl
  have hdet : ((Q.det : ℤ) : ℝ) = (M.submatrix f id).det := by
    rw [hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hd0 : Q.det ≠ 0 := fun h => hf (by rw [← hdet, h, Int.cast_zero])
  -- the minor divides the product
  have hdvd : (Q.det : ℤ) ∣ (minors D : ℤ) := by
    rw [← Int.natAbs_dvd]
    refine Int.natCast_dvd_natCast.2 ?_
    have := Finset.dvd_prod_of_mem (fun p : Σ s : Finset (Fin n), (s → Fin m) =>
      if (D.A.submatrix p.2 (Subtype.val : p.1 → Fin n)).det = 0 then 1
        else (D.A.submatrix p.2 (Subtype.val : p.1 → Fin n)).det.natAbs)
      (Finset.mem_univ (⟨s, f⟩ : Σ s : Finset (Fin n), (s → Fin m)))
    dsimp only at this
    rw [ite_eq_right hd0] at this
    exact this
  obtain ⟨r, hr⟩ := hdvd
  by_cases hi : i ∈ s
  · -- Cramer's rule
    let g : s → ℝ := fun j => v j
    have hg : (M.submatrix f id).mulVec g = fun x => (b (f x) : ℝ) := funext fun x => by
      change ∑ j : s, (D.A (f x) j : ℝ) * v j = b (f x)
      rw [← ext0 (fun j => v j) (f x), ← hv.1.2 (f x)]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : v j = 0 <;> simp [h, hsv]
    have h1 : (M.submatrix f id).det • g =
        (M.submatrix f id).adjugate.mulVec fun x => (b (f x) : ℝ) := by
      rw [← hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (M.submatrix f id).adjugate = Q.adjugate.map (Int.castRingHom ℝ) := by
      rw [hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    refine ⟨r * Q.adjugate.mulVec (fun x => b (f x)) ⟨i, hi⟩, ?_⟩
    have h3 := congrFun h1 ⟨i, hi⟩
    rw [h2, ← hdet] at h3
    have h4 : (minors D : ℝ) = Q.det * r := by exact_mod_cast hr
    have h5 : ((Q.adjugate.mulVec (fun x => b (f x)) ⟨i, hi⟩ : ℤ) : ℝ) = Q.det * v i := by
      refine Eq.trans ?_ h3.symm
      simp [Matrix.mulVec, dotProduct]
    rw [h4, Int.cast_mul, h5]
    ring
  · have : v i = 0 := by simpa [hsv] using hi
    exact ⟨0, by simp [this]⟩

/-! ### Period of the time and scale of the width -/

/-- **Periodic coefficient and order of the width.** Hypotheses: right hand sides `L b + c`, finite
nonempty connected fibers, and a slope body with two points.

* `T_L(ε) / L² = τ L + o(1)` with `τ` positive and periodic. The period is a product of minors of `A`
  and does not depend on `ε`, `b` or `c`.
* `D_L / L → s` with a single `s > 0` for all residues.
* The orders `L` and `L² log (1 / ε)` do not see the residue. -/
theorem affine_scales (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Nontrivial) :
    (∀ ε, 0 < ε → ε < 1 → ∃ τ, HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧
      ∀ L, τ (L + minors D) = τ L) ∧
    (∃ s, 0 < s ∧ IsGreatest {s | ∃ x ∈ slopeBody D b, ∃ y ∈ slopeBody D b, ∃ i, s = |x i - y i|} s ∧
      Tendsto (fun k => ((F.single k).width : ℝ) / F.scale k) atTop (𝓝 s)) ∧
    ∃ c' C', 0 < c' ∧ 0 < C' ∧ ∀ᶠ k in atTop, Between c' C' ((F.single k).width : ℝ) (F.scale k) ∧
      ∀ ε, 0 < ε → ε ≤ 1 / 4 →
        Between c' C' (F.mixTime k ε : ℝ) ((F.scale k : ℝ) ^ 2 * Real.log (1 / ε)) := by
  have hb := isBounded_slopeBody (F.nonempty 0) (F.finite 0) b
  have hv : ∀ v ∈ extremePoints ℝ (slopeBody D b), ∀ i, ∃ z : ℤ, (minors D : ℝ) * v i = z :=
    fun v hv i => exists_denominator hv i
  obtain ⟨S, p₀, -, hK⟩ := Period.exists_scalingLimit aff hb hP
    (Period.Shifts.of_extremePoints hb (minors_pos D) hv)
  obtain ⟨s, hs, hs0, hlim⟩ := width_limit S
  have hset : spreads S =
      {s | ∃ x ∈ slopeBody D b, ∃ y ∈ slopeBody D b, ∃ i, s = |x i - y i|} := by
    ext s
    simp only [spreads, hK, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, i, rfl⟩
      exact ⟨x, hx, y, hy, i, by simp⟩
    · rintro ⟨x, hx, y, hy, i, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, i, by simp⟩
  refine ⟨fun ε h0 h1 => (Period.affinePeriod F b c L₀ aff hb hP ε h0 h1).1 _ (minors_pos D) hv,
    ⟨s, hs0, hset ▸ hs, hlim⟩, ?_⟩
  obtain ⟨c₁, C₁, d₀, hc₁, hC₁, hd₀, H⟩ := UniformOrder.uniform_order D
  refine ⟨min (s / 2) (c₁ * (s / 2) ^ 2), max (2 * s) (C₁ * (2 * s) ^ 2), by positivity,
    by positivity, ?_⟩
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  filter_upwards [hlim.eventually_const_lt (half_lt_self hs0),
    hlim.eventually_lt_const (show s < 2 * s by linarith),
    hL.eventually_ge_atTop (d₀ / (s / 2))] with k h1 h2 h3
  have hLk := F.scale_cast_pos k
  rw [lt_div_iff₀ hLk] at h1
  rw [div_lt_iff₀ hLk] at h2
  rw [div_le_iff₀ (by positivity)] at h3
  have hd : d₀ ≤ (F.single k).width := by linarith
  have hw : 0 < (F.single k).width := Nat.cast_pos.1 (hd₀.trans_le hd)
  refine ⟨⟨?_, ?_⟩, fun ε e0 e1 => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hLk.le).trans h1.le
  · exact h2.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLk.le)
  · obtain ⟨-, -, h4⟩ := H (F.single k) ((F.single k).width_pos_iff.1 hw)
    obtain ⟨h5, h6⟩ := h4 hd ε e0 e1
    have hl : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ e0]; linarith)
    constructor
    · refine le_trans ?_ h5
      calc _ ≤ c₁ * (s / 2) ^ 2 * ((F.scale k : ℝ) ^ 2 * Real.log (1 / ε)) := by
            gcongr; exact min_le_right _ _
        _ = c₁ * ((s / 2 * F.scale k) ^ 2 * Real.log (1 / ε)) := by ring
        _ ≤ _ := by gcongr
    · refine h6.trans ?_
      calc _ ≤ C₁ * ((2 * s * F.scale k) ^ 2 * Real.log (1 / ε)) := by gcongr
        _ = C₁ * (2 * s) ^ 2 * ((F.scale k : ℝ) ^ 2 * Real.log (1 / ε)) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

end ReflectedFiber.Dilation
