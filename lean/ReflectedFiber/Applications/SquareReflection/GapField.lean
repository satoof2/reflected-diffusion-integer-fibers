/- From a good vector field on a polytope to uniform Hardy inequalities for its smoothings. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapPenalty
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set Real
open scoped ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {e : ι → E}

/-- The regularised length. -/
def len (y : E) : ℝ := √(1 + ‖y‖ ^ 2)

theorem len_pos (y : E) : 0 < len y := sqrt_pos.mpr (by positivity)

theorem len_sq (y : E) : len y ^ 2 = 1 + ‖y‖ ^ 2 := sq_sqrt (by positivity)

theorem norm_le_len (y : E) : ‖y‖ ≤ len y := le_sqrt_of_sq_le (by linarith)

theorem len_le (y : E) : len y ≤ 1 + ‖y‖ :=
  (sqrt_le_left (by positivity)).mpr (by nlinarith [norm_nonneg y])

theorem len_contDiff : ContDiff ℝ 1 (len : E → ℝ) :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt fun y => by positivity

/-- A small radial field pointing inwards. -/
def radial (τ : ℝ) (y : E) : E := (-τ * (len y)⁻¹) • y

theorem radial_contDiff (τ : ℝ) : ContDiff ℝ 1 (radial τ : E → E) :=
  (contDiff_const.mul (len_contDiff.inv fun y => (len_pos y).ne')).smul contDiff_id

theorem radial_norm {τ : ℝ} (h : 0 ≤ τ) (y : E) : ‖radial τ y‖ ≤ τ := by
  rw [radial, norm_smul, norm_mul, norm_neg, norm_inv, norm_eq_abs, norm_eq_abs, abs_of_nonneg h,
    abs_of_pos (len_pos y), mul_assoc]
  exact mul_le_of_le_one_right h (inv_mul_le_one_of_le₀ (norm_le_len y) (len_pos y).le)

omit [Fintype ι] in
theorem radial_inner (τ : ℝ) (c : ι) (y : E) :
    ⟪radial τ y, e c⟫ = τ * ((1 - wall e c y) / len y) := by
  rw [radial, real_inner_smul_left, wall, real_inner_comm]
  ring

theorem radial_dv [CompleteSpace E] (hP : Parseval e) {τ : ℝ} (h : 0 ≤ τ) (y : E) :
    -(τ * Fintype.card ι) ≤ dv e (radial τ) y := by
  have hl := len_pos y
  have h1 : HasFDerivAt (fun y : E => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_add 1
  have h2 := (hasDerivAt_sqrt (show 1 + ‖y‖ ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt y h1
  have h3 := ((hasDerivAt_inv hl.ne').comp_hasFDerivAt y h2).const_mul (-τ)
  have hg : HasGradientAt (fun y : E => -τ * (len y)⁻¹) ((τ * (len y ^ 3)⁻¹) • y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine HasFDerivAt.congr_fderiv h3 ?_
    ext v
    simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    change -τ * (-(len y ^ 2)⁻¹ * (1 / (2 * len y) * ((2 : ℕ) * ⟪y, v⟫))) = _
    push_cast
    field_simp
  have hd := dv_smul e hP hg (F := fun y => y) differentiableAt_id
  change _ ≤ dv e (fun y => (-τ * (len y)⁻¹) • y) y
  rw [hd, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hid : dv e (fun y : E => y) y ≤ Fintype.card ι := by
    rw [dv]
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun c _ => ?_).trans (by simp)
    rw [fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (hP.norm_le c)
  have hid0 : 0 ≤ dv e (fun y : E => y) y := by
    rw [dv]
    refine Finset.sum_nonneg fun c _ => ?_
    rw [fderiv_fun_id, ContinuousLinearMap.id_apply]
    exact real_inner_self_nonneg
  have hl1 : 1 ≤ len y := by
    have := len_sq y
    nlinarith [sq_nonneg ‖y‖]
  have h4 : (len y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have h5 : 0 ≤ τ * (len y ^ 3)⁻¹ * ‖y‖ ^ 2 := by positivity
  have h6 : (len y)⁻¹ * dv e (fun y : E => y) y ≤ 1 * Fintype.card ι := by gcongr
  have h7 := mul_le_mul_of_nonneg_left h6 h
  linarith

/-- Localise a field near the polytope while keeping its good properties. -/
theorem localise [FiniteDimensional ℝ E] (hP : Parseval e) {K : Set E} (hK : IsCompact K)
    (hKe : K = {y | ∀ c, 0 ≤ wall e c y}) {c0 M τ : ℝ} (hM : 0 ≤ M) (hτ : 0 < τ) (o : ι)
    {X : E → E} (hX : ContDiff ℝ 1 X) (h1 : ∀ y ∈ K, c0 ≤ dv e X y) (h2 : ∀ y ∈ K, ‖X y‖ ≤ M)
    (h3 : ∀ y ∈ K, ∀ c, c ≠ o → wall e c y = 0 → 0 ≤ ⟪X y, e c⟫) :
    ∃ X' : E → E, ∃ B ε : ℝ, ContDiff ℝ 1 X' ∧ 0 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ y ∈ K, c0 ≤ dv e X' y) ∧ (∀ y, -B ≤ dv e X' y) ∧ (∀ y, ‖X' y‖ ≤ M + 1) ∧
      ∀ c, c ≠ o → ∀ y, wall e c y ≤ ε →
        0 ≤ ⟪X' y, e c⟫ + τ * ((1 - wall e c y) / len y) / 2 := by
  classical
  let G := fun (c : ι) (y : E) => ⟪X y, e c⟫ + τ * ((1 - wall e c y) / len y) / 2
  have hG (c : ι) : Continuous (G c) := by
    have := hX.continuous
    have := wall_continuous (e := e) c
    have hl := (len_contDiff (E := E)).continuous
    have hd : Continuous fun y => (1 - wall e c y) / len y :=
      (continuous_const.sub this).div hl fun y => (len_pos y).ne'
    fun_prop
  let U := {y | ‖X y‖ < M + 1} ∩ ⋂ c, {y | c ≠ o → 0 < max (wall e c y) (G c y)}
  have hU : IsOpen U := by
    refine (isOpen_lt hX.continuous.norm continuous_const).inter
      (isOpen_iInter_of_finite fun c => ?_)
    by_cases hc : c = o
    · simp [hc]
    · simp only [ne_eq, hc, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const ((wall_continuous c).max (hG c))
  have hKU : K ⊆ U := by
    intro y hy
    refine ⟨(h2 y hy).trans_lt (lt_add_one M), mem_iInter.mpr fun c hc => ?_⟩
    rw [lt_max_iff]
    have hy' := hy
    rw [hKe] at hy'
    rcases (hy' c).lt_or_eq with h | h
    · exact Or.inl h
    · right
      have hl := len_pos y
      have := h3 y hy c hc h.symm
      simp only [G, ← h, sub_zero]
      positivity
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨ζ, hζ, hr, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_interior hK.isClosed hKT
  have h01 (y : E) : 0 ≤ ζ y ∧ ζ y ≤ 1 := hr (mem_range_self y)
  have hζ1 : ContDiff ℝ 1 ζ := hζ
  have hX' : ContDiff ℝ 1 fun y => ζ y • X y := hζ1.smul hX
  have hz (y : E) (hy : y ∉ T) : ζ y = 0 := by
    by_contra hn
    have : y ∈ Function.support ζ := hn
    rw [hsupp] at this
    exact hy (interior_subset this)
  have hc : HasCompactSupport fun y => ζ y • X y :=
    HasCompactSupport.intro hT fun y hy => by rw [hz y hy, zero_smul]
  have hdc : HasCompactSupport (dv e fun y => ζ y • X y) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E => ∑ c, ⟪e c, A (e c)⟫) (by simp)
  obtain ⟨B, hB⟩ := (dv_continuous e hX').bounded_above_of_compact_support hdc
  have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c, c ≠ o → ∀ y ∈ T, wall e c y ≤ ε → 0 < G c y := by
    refine eventually_all.mpr fun c => ?_
    by_cases hco : c = o
    · exact Eventually.of_forall fun _ h => absurd hco h
    obtain ⟨δ, hδ, hle⟩ := hT.exists_forall_le' (f := fun y => max (wall e c y) (G c y)) (a := 0)
      ((wall_continuous c).max (hG c)).continuousOn fun y hy => mem_iInter.mp (hTU hy).2 c hco
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε _ y hy hw
    rcases le_max_iff.mp (hle y hy) with h | h
    · exact absurd (h.trans hw) (not_le.mpr hε)
    · exact hδ.trans_le h
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨ε, he, he0, he1⟩ := (heps.and (hpos.and hlt)).exists
  refine ⟨fun y => ζ y • X y, B, ε, hX', (norm_nonneg _).trans (hB 0), he0, he1.le, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy1 : ζ y = 1 := (hone y).mp hy
    have hmax : IsLocalMax ζ y := Eventually.of_forall fun x => by rw [hy1]; exact (h01 x).2
    have hd := (hζ1.differentiable (by norm_num) y).hasGradientAt
    rw [dv_smul e hP hd (hX.differentiable (by norm_num) y), hy1, one_mul, gradient,
      IsLocalMax.fderiv_eq_zero hmax, map_zero, inner_zero_left, add_zero]
    exact h1 y hy
  · intro y
    exact neg_le_of_abs_le (hB y)
  · intro y
    beta_reduce
    by_cases hy : y ∈ T
    · rw [norm_smul, norm_eq_abs, abs_of_nonneg (h01 y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h01 y).2).trans (hTU hy).1.le
    · rw [hz y hy, zero_smul, norm_zero]
      positivity
  · intro c hco y hw
    beta_reduce
    have hp : 0 ≤ τ * ((1 - wall e c y) / len y) / 2 := by
      have := len_pos y
      have h4 : 0 ≤ 1 - wall e c y := by
        have : ε < 1 := he1
        linarith
      positivity
    by_cases hy : y ∈ T
    · have h4 := he c hco y hy hw
      have h5 := mul_nonneg (h01 y).1 h4.le
      have h6 := mul_nonneg (sub_nonneg.mpr (h01 y).2) hp
      rw [real_inner_smul_left]
      simp only [G] at h5
      linarith
    · rw [hz y hy, zero_smul, inner_zero_left, zero_add]
      exact hp

theorem term_low {p S x τ r η M w ε : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (hx : |x| ≤ M + 1) (hM : 0 ≤ M) (hr : |τ * r| ≤ 1) (hη : 0 ≤ η)
    (hw : w ≤ ε → 0 ≤ x + τ * r / 2 ∧ 0 ≤ τ * r) (hpη : ε ≤ w → p ≤ η) :
    -(η * (M + 2)) ≤ p * (S * x + τ * r) := by
  rcases le_total w ε with h | h
  · obtain ⟨h1, h2⟩ := hw h
    have h3 := mul_nonneg hS h1
    have h4 : 0 ≤ S * x + τ * r := by nlinarith
    have h5 := mul_nonneg hp h4
    have h6 : 0 ≤ η * (M + 2) := by positivity
    linarith
  · have h1 : |S * x + τ * r| ≤ M + 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hS]
      have := mul_le_of_le_one_left (abs_nonneg x) hS1
      linarith
    have h2 : p * |S * x + τ * r| ≤ η * (M + 2) := mul_le_mul (hpη h) h1 (abs_nonneg _) hη
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (S * x + τ * r)) hp
    linarith

theorem term_neg {p S x τ r n : ℝ} (hp : n / 2 ≤ p) (hn : 0 ≤ n) (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (h1 : 0 ≤ x + τ * r / 2) (h2 : 0 ≤ τ * r) :
    n * (τ * r) / 4 ≤ p * (S * x + τ * r) := by
  have h3 := mul_nonneg hS h1
  have h4 : τ * r / 2 ≤ S * x + τ * r := by nlinarith
  calc _ = n / 2 * (τ * r / 2) := by ring
    _ ≤ _ := mul_le_mul hp h4 (by positivity) (le_trans (by positivity) hp)

/-- Uniform Hardy inequality in the direction opposite to one wall. -/
theorem eventually_hardy [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hP : Parseval e) {K : Set E} (hK : IsCompact K)
    (hKe : K = {y | ∀ c, 0 ≤ wall e c y}) {c0 M : ℝ} (hc0 : 0 < c0) (hM : 0 ≤ M) (o : ι)
    {X : E → E} (hX : ContDiff ℝ 1 X) (h1 : ∀ y ∈ K, c0 ≤ dv e X y) (h2 : ∀ y ∈ K, ‖X y‖ ≤ M)
    (h3 : ∀ y ∈ K, ∀ c, c ≠ o → wall e c y = 0 → 0 ≤ ⟪X y, e c⟫) :
    ∀ᶠ n : ℝ in atTop, Hardy (pen e n) (curv e n o)
      (2 / (c0 / 4) * max 1 (2 * (M + 2) ^ 2 / (c0 / 4))) := by
  classical
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := by positivity
  let τ := min 1 (c0 / (16 * (m + 1)))
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτm : τ * m ≤ c0 / 16 := by
    have : τ * (16 * (m + 1)) ≤ c0 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨X', B, ε, hX', hB, hε, hε1, g1, g2, g3, g4⟩ := localise hP hK hKe hM hτ o hX h1 h2 h3
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hexp : Tendsto (fun n : ℝ => n * exp (-(n * ε))) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const hε)
    have h' := h.const_mul ε⁻¹
    rw [mul_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, id_eq, pow_one]
    field_simp
  have hexp' := (hexp.const_mul (m * (M + 2)))
  rw [mul_zero] at hexp'
  have hlin : Tendsto (fun n : ℝ => n * (τ / (4 * (1 + R)))) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * (M + 1)),
    hexp'.eventually (ge_mem_nhds (show (0 : ℝ) < c0 / 16 by positivity)),
    hlin.eventually_ge_atTop (B + c0)] with n hn hnM hnE hnB
  let S := fun y : E => logis (n * wall e o y)
  have hS0 (y : E) : 0 ≤ S y := logis_nonneg _
  have hS1 (y : E) : S y ≤ 1 := logis_le_one _
  have hSg (y : E) : HasGradientAt S ((S y * (1 - S y) * n) • e o) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (wall_hasFDerivAt n o y).congr_fderiv ?_
    ext v
    simp [S, real_inner_smul_left]
  let F := fun y : E => S y • X' y + radial τ y
  have hSX : ContDiff ℝ 1 fun y => S y • X' y := (wall_contDiff n o).smul hX'
  have hF : ContDiff ℝ 1 F := hSX.add (radial_contDiff τ)
  refine hardy_of_field hP (pen_density hP hn.le) ((pen_hessian hP hn.le).cont o) hF
    (by positivity) ?_ ?_ fun y => mul_nonneg (sq_nonneg n) (sig_curv_nonneg _)
  · intro y
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖S y • X' y‖ ≤ M + 1 := by
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (hS0 y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hS1 y)).trans (g3 y)
    have h5 := radial_norm hτ.le y
    linarith
  intro y
  have hl := len_pos y
  let η := n * exp (-(n * ε))
  have hη : 0 ≤ η := by positivity
  let r := fun c => (1 - wall e c y) / len y
  let x := fun c => if c = o then 0 else ⟪X' y, e c⟫
  let T := fun c => react e n c y * (S y * x c + τ * r c)
  have hip (c : ι) (v : E) (hv : ‖v‖ ≤ M + 1) : |⟪v, e c⟫| ≤ M + 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hP.norm_le c)).trans hv)
  have hxM (c : ι) : |x c| ≤ M + 1 := by
    by_cases h : c = o
    · simp only [x, h, if_true, abs_zero]
      positivity
    · simp only [x, h, if_false]
      exact hip c _ (g3 y)
  have hr (c : ι) : |τ * r c| ≤ 1 := by
    rw [← radial_inner]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_one₀ ((radial_norm hτ.le y).trans hτ1) (norm_nonneg _) (hP.norm_le c))
  have hgood (c : ι) (hw : wall e c y ≤ ε) : 0 ≤ x c + τ * r c / 2 ∧ 0 ≤ τ * r c := by
    have hp : 0 ≤ τ * r c := by
      have : 0 ≤ 1 - wall e c y := by linarith
      positivity
    refine ⟨?_, hp⟩
    by_cases h : c = o
    · simp only [x, h, if_true, zero_add]
      rw [h] at hp
      linarith
    · simp only [x, h, if_false]
      exact g4 c h y hw
  have hsmall (c : ι) (hw : ε ≤ wall e c y) : react e n c y ≤ η := by
    refine mul_le_mul_of_nonneg_left ((sig_tail _).trans (exp_le_exp.mpr ?_)) hn.le
    exact neg_le_neg (mul_le_mul_of_nonneg_left hw hn.le)
  have hT (c : ι) : -(η * (M + 2)) ≤ T c :=
    term_low (react_nonneg hn.le c y) (hS0 y) (hS1 y) (hxM c) hM (hr c) hη (hgood c) (hsmall c)
  have hmη : m * (η * (M + 2)) ≤ c0 / 16 := by
    calc _ = m * (M + 2) * (n * exp (-(n * ε))) := by ring
      _ ≤ _ := hnE
  -- the divergence of the field
  have hdiv : dv e F y = S y * dv e X' y + S y * (1 - S y) * n * ⟪X' y, e o⟫ +
      dv e (radial τ) y := by
    rw [show dv e F y = _ from dv_add e (hSX.differentiable (by norm_num) y)
      ((radial_contDiff τ).differentiable (by norm_num) y),
      dv_smul e hP (hSg y) (hX'.differentiable (by norm_num) y), real_inner_smul_left,
      real_inner_comm]
  have hdr : -⟪F y, drift e n y⟫ = ∑ c, T c + n * (1 - S y) * (S y * ⟪X' y, e o⟫) := by
    have he : ∑ c, (if c = o then react e n c y * (S y * ⟪X' y, e c⟫) else 0) =
        n * (1 - S y) * (S y * ⟪X' y, e o⟫) := by
      rw [Finset.sum_ite_eq' Finset.univ o, if_pos (Finset.mem_univ o)]
      rfl
    rw [← he, ← Finset.sum_add_distrib, drift, _root_.inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [F, T, x, r]
    rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, radial_inner]
    by_cases h : c = o
    · simp only [h, if_true]
      ring
    · simp only [h, if_false]
      ring
  have hrad := radial_dv hP hτ.le y
  change -(τ * m) ≤ _ at hrad
  have hcurv : 0 ≤ 2 * (S y * (1 - S y) * n * ⟪X' y, e o⟫) + curv e n o y := by
    have h4 := (abs_le.mp (hip o _ (g3 y))).1
    have h5 : 0 ≤ S y * (1 - S y) := sig_curv_nonneg _
    have h6 : 0 ≤ (S y * (1 - S y) * n) * (2 * ⟪X' y, e o⟫ + n) :=
      mul_nonneg (by positivity) (by linarith)
    have h7 : curv e n o y = n ^ 2 * (S y * (1 - S y)) := rfl
    rw [h7]
    linarith
  suffices hmain : c0 / 4 ≤ S y * dv e X' y - τ * m + ∑ c, T c by
    rw [sub_eq_add_neg, hdr, hdiv]
    linarith
  by_cases hy : y ∈ K
  · have h4 : ∑ _c : ι, -(η * (M + 2)) ≤ ∑ c, T c := Finset.sum_le_sum fun c _ => hT c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    change m * _ ≤ _ at h4
    have hy' := hy
    rw [hKe] at hy'
    have h5 : 1 / 2 ≤ S y := by
      rw [← logis_zero]
      exact logis_mono (mul_nonneg hn.le (hy' o))
    have h6 := mul_le_mul h5 (g1 y hy) hc0.le (hS0 y)
    linarith
  · obtain ⟨c, -, hc⟩ := Finset.exists_min_image Finset.univ (fun c => wall e c y)
      ⟨o, Finset.mem_univ o⟩
    have hneg : wall e c y < 0 := by
      by_contra hn'
      push Not at hn'
      apply hy
      rw [hKe]
      exact fun d => hn'.trans (hc d (Finset.mem_univ d))
    have hph : n / 2 ≤ react e n c y := by
      have : logis (n * wall e c y) ≤ 1 / 2 := by
        rw [← logis_zero]
        exact logis_mono (mul_nonpos_of_nonneg_of_nonpos hn.le hneg.le)
      rw [react]
      nlinarith
    obtain ⟨q1, q2⟩ := hgood c (by linarith)
    have hTc : n * (τ * r c) / 4 ≤ T c := term_neg hph hn.le (hS0 y) (hS1 y) q1 q2
    -- the point is a dilation of a point of `K`
    let N := 1 - wall e c y
    have hN : 1 < N := by simp only [N]; linarith
    have hyK : N⁻¹ • y ∈ K := by
      rw [hKe]
      intro d
      have h4 := hc d (Finset.mem_univ d)
      have h5 : wall e d (N⁻¹ • y) = N⁻¹ * (N + (wall e d y - 1)) := by
        rw [wall, wall, real_inner_smul_right]
        field_simp
        ring
      rw [h5]
      apply mul_nonneg (by positivity)
      simp only [N]
      linarith
    have hyR : ‖y‖ ≤ N * R := by
      have h4 := hR _ hyK
      rwa [norm_smul, norm_inv, norm_eq_abs, abs_of_pos (by linarith),
        inv_mul_le_iff₀ (by linarith)] at h4
    have hrc : (1 + R)⁻¹ ≤ r c := by
      change _ ≤ N / len y
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hl]
      have := len_le y
      nlinarith
    have hTc' : B + c0 ≤ T c := by
      refine hnB.trans (le_trans ?_ hTc)
      calc _ = n * (τ * (1 + R)⁻¹) / 4 := by field_simp
        _ ≤ _ := by gcongr
    have h4 : ∑ d ∈ Finset.univ.erase c, -(η * (M + 2)) ≤ ∑ d ∈ Finset.univ.erase c, T d :=
      Finset.sum_le_sum fun d _ => hT d
    have h5 : -(m * (η * (M + 2))) ≤ ∑ d ∈ Finset.univ.erase c, -(η * (M + 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
      have : ((Finset.univ.erase c).card : ℝ) ≤ m :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      gcongr
    have h6 := Finset.add_sum_erase Finset.univ T (Finset.mem_univ c)
    have h7 : -B ≤ S y * dv e X' y := by
      have h8 := mul_le_mul_of_nonneg_left (g2 y) (hS0 y)
      have h9 := mul_le_of_le_one_left hB (hS1 y)
      linarith
    linarith

end ReflectedFiber.SquareReflection.Weighted
