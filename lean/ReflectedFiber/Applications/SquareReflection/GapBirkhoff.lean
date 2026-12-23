/- Vector fields on the centered Birkhoff polytope that point inwards at all walls but one. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapPolytope
public import ReflectedFiber.Applications.SquareReflection.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open ReflectedFiber.SquareBridge MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace

/-! ### A scalar truncation -/

/-- A bounded concave truncation of the identity. -/
def trunc (a : ℝ) : ℝ := 40 * arctan (a / 40)

/-- The derivative of the truncation is `1 - defect`. -/
def defect (a : ℝ) : ℝ := a ^ 2 / (1600 + a ^ 2)

theorem trunc_hasDerivAt (a : ℝ) : HasDerivAt trunc (1 - defect a) a := by
  have h := (((hasDerivAt_id a).div_const 40).arctan).const_mul 40
  refine h.congr_deriv ?_
  rw [defect, id]
  field_simp
  ring

theorem trunc_contDiff : ContDiff ℝ 1 trunc :=
  contDiff_const.mul (contDiff_arctan.comp (contDiff_id.div_const 40))

theorem defect_nonneg (a : ℝ) : 0 ≤ defect a := by rw [defect]; positivity

theorem defect_le_one (a : ℝ) : defect a ≤ 1 := by
  rw [defect, div_le_one (by positivity)]
  linarith

theorem trunc_mono : Monotone trunc :=
  monotone_of_hasDerivAt_nonneg trunc_hasDerivAt fun a => sub_nonneg.mpr (defect_le_one a)

theorem trunc_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ trunc a := by
  have h := trunc_mono ha
  simpa [trunc] using h

theorem trunc_le (a : ℝ) : trunc a ≤ 80 := by
  have h1 := arctan_lt_pi_div_two (a / 40)
  have h2 := pi_le_four
  rw [trunc]
  linarith

theorem arctan_cubic {s : ℝ} (hs : 0 ≤ s) : arctan s ≤ s - s ^ 3 / (3 * (1 + s ^ 2)) := by
  let f := fun s : ℝ => s - s ^ 3 / (3 * (1 + s ^ 2)) - arctan s
  have hf (s : ℝ) : HasDerivAt f (1 - (3 * s ^ 2 * (3 * (1 + s ^ 2)) - s ^ 3 * (3 * (2 * s))) /
      (3 * (1 + s ^ 2)) ^ 2 - 1 / (1 + s ^ 2)) s := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have h2 : HasDerivAt (fun s : ℝ => 3 * (1 + s ^ 2)) (3 * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add 1).const_mul 3
    exact ((hasDerivAt_id s).sub (h1.div h2 (by positivity))).sub (hasDerivAt_arctan s)
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hf fun s => by
    have : 1 - (3 * s ^ 2 * (3 * (1 + s ^ 2)) - s ^ 3 * (3 * (2 * s))) /
        (3 * (1 + s ^ 2)) ^ 2 - 1 / (1 + s ^ 2) = 2 * s ^ 4 / (3 * (1 + s ^ 2) ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  have h := hm hs
  simp only [f, arctan_zero] at h
  norm_num at h
  linarith

theorem trunc_le_mul {a : ℝ} (ha : 0 ≤ a) : trunc a ≤ a * (1 - defect a / 3) := by
  have h := arctan_cubic (show 0 ≤ a / 40 by positivity)
  have h2 : a * (1 - defect a / 3) =
      40 * (a / 40 - (a / 40) ^ 3 / (3 * (1 + (a / 40) ^ 2))) := by
    rw [defect]
    field_simp
    ring
  rw [h2, trunc]
  linarith

theorem trunc_le_self {a : ℝ} (ha : 0 ≤ a) : trunc a ≤ a :=
  (trunc_le_mul ha).trans (mul_le_of_le_one_right ha (by linarith [defect_nonneg a]))

theorem defect_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : defect a ≤ defect b := by
  rw [defect, defect, div_le_div_iff₀ (by positivity) (by positivity)]
  have := pow_le_pow_left₀ ha h 2
  nlinarith

/-- The gain at one row or column. -/
def gain (a : ℝ) : ℝ := (1 - defect a) * (trunc a + 13 / 2)

theorem gain_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ gain a :=
  mul_nonneg (by linarith [defect_le_one a]) (by linarith [trunc_nonneg ha])

theorem gain_le {a : ℝ} (ha : 0 ≤ a) : gain a ≤ 87 := by
  have h1 := trunc_nonneg ha
  have h2 := trunc_le a
  have h3 : gain a ≤ 1 * (trunc a + 13 / 2) := by
    rw [gain]
    gcongr
    linarith [defect_nonneg a]
  linarith

theorem gain_ge {a : ℝ} (ha : 0 ≤ a) : 25 / 4 - 6 * a ≤ gain a - 7 * trunc a := by
  have h0 := defect_nonneg a
  have h1 := mul_le_mul_of_nonneg_right (trunc_le_mul ha) (show 0 ≤ 6 + defect a by linarith)
  have h2 : defect a * (13 / 2 - a) ≤ 1 / 4 := by
    rcases le_total (13 / 2) a with h | h
    · nlinarith
    · have h3 : defect a ≤ a ^ 2 / 1600 := by
        rw [defect]
        exact div_le_div_of_nonneg_left (sq_nonneg a) (by norm_num) (by nlinarith [sq_nonneg a])
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 13 / 2 - a by linarith)
      have h5 : a ^ 2 * (13 / 2 - a) ≤ (13 / 2) ^ 2 * (13 / 2) := by gcongr; linarith
      linarith
  have h3 : 0 ≤ a * defect a ^ 2 := by positivity
  rw [gain]
  nlinarith

theorem gain_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain a + gain b ≤ (1 - defect a) * (trunc b + 13 / 2) + (1 - defect b) * (trunc a + 13 / 2) := by
  have h : 0 ≤ (defect b - defect a) * (trunc b - trunc a) := by
    rcases le_total a b with h | h
    · exact mul_nonneg (sub_nonneg.mpr (defect_mono ha h)) (sub_nonneg.mpr (trunc_mono h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (defect_mono hb h))
        (sub_nonpos.mpr (trunc_mono h))
  rw [gain, gain]
  linarith

/-- The weight of a switch. -/
def weight (a b : ℝ) : ℝ := trunc a * trunc b + 13 / 2 * (trunc a + trunc b)

theorem weight_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ weight a b := by
  have := trunc_nonneg ha
  have := trunc_nonneg hb
  rw [weight]
  positivity

theorem weight_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : weight a b ≤ 7440 := by
  have h1 := trunc_nonneg ha
  have h2 := trunc_nonneg hb
  have h3 := trunc_le a
  have h4 := trunc_le b
  have h5 : trunc a * trunc b ≤ 80 * 80 := by gcongr
  rw [weight]
  linarith

/-! ### The combinatorial estimate -/

theorem line_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι) {k : ℝ} (hk : 0 ≤ k)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = k) (hc : (Fintype.card ι : ℝ) = k) :
    k ^ 2 / 4 - 94 * k + 7 * k * ∑ i ∈ Finset.univ.erase o, trunc (a i) ≤
      ∑ i ∈ Finset.univ.erase o, (k - a i) * gain (a i) := by
  have h1 : ∑ i ∈ Finset.univ.erase o, (k * (25 / 4) - (6 * k + 87) * a i + 7 * k * trunc (a i)) ≤
      ∑ i ∈ Finset.univ.erase o, (k - a i) * gain (a i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (gain_ge (ha i)) hk
    have h3 := mul_le_mul_of_nonneg_left (gain_le (ha i)) (ha i)
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
    nsmul_eq_mul] at h1
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨o⟩
  rw [Nat.cast_sub hcard, hc, Nat.cast_one] at h1
  have h4 : ∑ i ∈ Finset.univ.erase o, a i ≤ k := by
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => ha i
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 6 * k + 87 by linarith)
  linarith

theorem switch_sum {k : ℕ} (hk : 1000 ≤ k) (x : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∑ j, x i j = k) (hc : ∀ j, ∑ i, x i j = k) (p q : Fin k) :
    (k : ℝ) ^ 2 / 4 ≤ ∑ l ∈ Finset.univ.erase p, ∑ m ∈ Finset.univ.erase q,
      (x l m * ((1 - defect (x l q)) * (trunc (x p m) + 13 / 2) +
        (1 - defect (x p m)) * (trunc (x l q) + 13 / 2)) - weight (x l q) (x p m)) := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  let L := (Finset.univ : Finset (Fin k)).erase p
  let M := (Finset.univ : Finset (Fin k)).erase q
  let α := ∑ l ∈ L, trunc (x l q)
  let β := ∑ m ∈ M, trunc (x p m)
  have h1 := line_sum p hk0 (fun l => x l q) (fun l => hx l q) (hc q) (by simp)
  have h2 := line_sum q hk0 (fun m => x p m) (fun m => hx p m) (hr p) (by simp)
  have e1 : ∑ l ∈ L, ∑ m ∈ M, x l m * gain (x l q) =
      ∑ l ∈ L, ((k : ℝ) - x l q) * gain (x l q) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← hr l, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      add_sub_cancel_left]
  have e2 : ∑ l ∈ L, ∑ m ∈ M, x l m * gain (x p m) =
      ∑ m ∈ M, ((k : ℝ) - x p m) * gain (x p m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, ← hc m, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      add_sub_cancel_left]
  have cardL : (L.card : ℝ) ≤ k := by
    have := Finset.card_le_univ L
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have cardM : (M.card : ℝ) ≤ k := by
    have := Finset.card_le_univ M
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun l _ => trunc_nonneg (hx l q)
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun m _ => trunc_nonneg (hx p m)
  have hα : α ≤ k := by
    rw [← hc q]
    exact (Finset.sum_le_sum fun l _ => trunc_le_self (hx l q)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hx i q)
  have hβ : β ≤ k := by
    rw [← hr p]
    exact (Finset.sum_le_sum fun m _ => trunc_le_self (hx p m)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hx p i)
  have e3 : ∑ l ∈ L, ∑ m ∈ M, weight (x l q) (x p m) =
      α * β + 13 / 2 * (M.card * α + L.card * β) := by
    simp only [weight, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, α, β]
  have h3 : ∑ l ∈ L, ∑ m ∈ M, (x l m * gain (x l q) + x l m * gain (x p m) -
      weight (x l q) (x p m)) ≤ ∑ l ∈ L, ∑ m ∈ M,
      (x l m * ((1 - defect (x l q)) * (trunc (x p m) + 13 / 2) +
        (1 - defect (x p m)) * (trunc (x l q) + 13 / 2)) - weight (x l q) (x p m)) := by
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
    have := mul_le_mul_of_nonneg_left (gain_pair (hx l q) (hx p m)) (hx l m)
    linarith
  refine le_trans ?_ h3
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2, e3]
  change _ + 7 * (k : ℝ) * α ≤ _ at h1
  change _ + 7 * (k : ℝ) * β ≤ _ at h2
  have h4 := mul_le_mul_of_nonneg_right cardM hα0
  have h5 := mul_le_mul_of_nonneg_right cardL hβ0
  have h6 := mul_le_mul_of_nonneg_left hβ hα0
  have h7 := mul_le_mul_of_nonneg_right hα hβ0
  nlinarith

/-! ### Geometry of the switches -/

variable {k : ℕ}

/-- The projected coordinate vectors. -/
def frame (k : ℕ) (c : Cell k) : V k := ⟨«Π» k (EuclideanSpace.single c 1), proj_mem _⟩

theorem frame_inner (c : Cell k) (y : V k) : ⟪frame k c, y⟫ = y.val c := by
  change ⟪«Π» k (EuclideanSpace.single c 1), y.val⟫ = _
  have hy : «Π» k y.val = y.val := Submodule.starProjection_eq_self_iff.mpr y.property
  rw [proj_symmetric, hy, EuclideanSpace.inner_single_left]
  simp

theorem frame_parseval : Parseval (frame k) := fun w => by
  refine ext_inner_right ℝ fun v => ?_
  rw [_root_.sum_inner]
  simp_rw [real_inner_smul_left, frame_inner]
  change _ = ⟪w.val, v.val⟫
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem frame_wall (c : Cell k) (y : V k) : wall (frame k) c y = 1 + y.val c := by
  rw [wall, frame_inner]

theorem body_eq (hk : 0 < k) : relativeBody k k = {y | ∀ c, 0 ≤ wall (frame k) c y} := by
  ext y
  have : (k : ℝ) ≠ 0 := by positivity
  rw [mem_relativeBody, mem_setOf_eq]
  simp_rw [frame_wall, div_self this]

/-- A signed pair of indicators. -/
def pairing (a b i : Fin k) : ℝ := (if i = a then 1 else 0) - if i = b then 1 else 0

theorem pairing_sum (a b : Fin k) : ∑ i, pairing a b i = 0 := by
  simp [pairing, Finset.sum_sub_distrib]

theorem pairing_sq (a b : Fin k) : ∑ i, pairing a b i ^ 2 ≤ 2 := by
  calc _ ≤ ∑ i : Fin k, ((if i = a then 1 else 0) + if i = b then 1 else 0 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [pairing]
        split_ifs <;> norm_num
    _ = 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        norm_num

/-- The elementary switch on two rows and two columns. -/
def switch (p q l m : Fin k) : V k :=
  ⟨WithLp.toLp 2 fun c => pairing p l c.1 * pairing q m c.2, by
    constructor
    · intro i
      change ∑ j, pairing p l i * pairing q m j = 0
      rw [← Finset.mul_sum, pairing_sum, mul_zero]
    · intro j
      change ∑ i, pairing p l i * pairing q m j = 0
      rw [← Finset.sum_mul, pairing_sum, zero_mul]⟩

theorem switch_apply (p q l m i j : Fin k) :
    (switch p q l m).val (i, j) = pairing p l i * pairing q m j := rfl

theorem switch_norm (p q l m : Fin k) : ‖switch p q l m‖ ≤ 2 := by
  have h : ‖switch p q l m‖ ^ 2 ≤ 2 ^ 2 := by
    change ‖(switch p q l m).val‖ ^ 2 ≤ _
    rw [norm_sq, Fintype.sum_prod_type]
    simp_rw [switch_apply, mul_pow]
    rw [← Finset.sum_mul_sum]
    calc _ ≤ (2 : ℝ) * 2 := mul_le_mul (pairing_sq p l) (pairing_sq q m)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = _ := by norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp h

theorem dv_sum {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {e : ι → W} (hP : Parseval e) (r : κ → W → ℝ) (r' : κ → W →L[ℝ] ℝ) (A : κ → W)
    (y : W) (h : ∀ i, HasFDerivAt (r i) (r' i) y) :
    dv e (fun y => ∑ i, r i y • A i) y = ∑ i, r' i (A i) := by
  have hd : HasFDerivAt (fun y => ∑ i, r i y • A i) (∑ i, (r' i).smulRight (A i)) y :=
    HasFDerivAt.fun_sum fun i _ => (h i).smul_const (A i)
  rw [dv, hd.fderiv]
  simp_rw [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.inner_sum,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← hP (A i), map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- The coefficient of one switch. -/
def coef (p q : Fin k) (c : Cell k) (y : V k) : ℝ :=
  -((k : ℝ) ^ 2)⁻¹ * (wall (frame k) c y *
    weight (wall (frame k) (c.1, q) y) (wall (frame k) (p, c.2) y))

/-- The field that is free on the wall `(p,q)` and inward on every other wall. -/
def field (p q : Fin k) (y : V k) : V k := ∑ c : Cell k, coef p q c y • switch p q c.1 c.2

theorem wall_diff (c : Cell k) (y : V k) :
    HasFDerivAt (wall (frame k) c) (innerSL ℝ (frame k c)) y :=
  ((innerSL ℝ (frame k c)).hasFDerivAt).const_add 1

theorem wall_smooth (c : Cell k) : ContDiff ℝ 1 (wall (frame k) c) :=
  contDiff_const.add (innerSL ℝ (frame k c)).contDiff

theorem field_contDiff (p q : Fin k) : ContDiff ℝ 1 (field p q) := by
  refine ContDiff.sum fun c _ => ?_
  have h1 := trunc_contDiff.comp (wall_smooth (c.1, q))
  have h2 := trunc_contDiff.comp (wall_smooth (p, c.2))
  have h3 : ContDiff ℝ 1 (coef p q c) :=
    contDiff_const.mul ((wall_smooth c).mul ((h1.mul h2).add (contDiff_const.mul (h1.add h2))))
  exact h3.smul contDiff_const

theorem coef_deriv (p q : Fin k) (c : Cell k) (y : V k) :
    ∃ D : V k →L[ℝ] ℝ, HasFDerivAt (coef p q c) D y ∧ ∀ v : V k, D v =
      -((k : ℝ) ^ 2)⁻¹ * (v.val c * weight (wall (frame k) (c.1, q) y) (wall (frame k) (p, c.2) y) +
        wall (frame k) c y *
          ((1 - defect (wall (frame k) (c.1, q) y)) * v.val (c.1, q) *
              (trunc (wall (frame k) (p, c.2) y) + 13 / 2) +
            (1 - defect (wall (frame k) (p, c.2) y)) * v.val (p, c.2) *
              (trunc (wall (frame k) (c.1, q) y) + 13 / 2))) := by
  have h1 := (trunc_hasDerivAt (wall (frame k) (c.1, q) y)).comp_hasFDerivAt y (wall_diff (c.1, q) y)
  have h2 := (trunc_hasDerivAt (wall (frame k) (p, c.2) y)).comp_hasFDerivAt y (wall_diff (p, c.2) y)
  refine ⟨_, ((wall_diff c y).mul ((h1.mul h2).add ((h1.add h2).const_mul (13 / 2)))).const_mul
    (-((k : ℝ) ^ 2)⁻¹), fun v => ?_⟩
  simp only [_root_.smul_apply, _root_.add_apply, innerSL_apply_apply, frame_inner, smul_eq_mul,
    Function.comp_apply, weight, Pi.add_apply, Pi.mul_apply]
  ring

theorem field_dv (hk : 1000 ≤ k) (p q : Fin k) {y : V k} (hy : y ∈ relativeBody k k) :
    1 / 4 ≤ dv (frame k) (field p q) y := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by positivity
  choose D hD hv using fun c : Cell k => coef_deriv p q c y
  change _ ≤ dv (frame k) (fun y => ∑ c : Cell k, coef p q c y • switch p q c.1 c.2) y
  rw [dv_sum frame_parseval _ D _ y hD]
  rw [body_eq hk0] at hy
  have hr (i : Fin k) : ∑ j, wall (frame k) (i, j) y = k := by
    simp_rw [frame_wall]
    rw [Finset.sum_add_distrib, y.property.1 i]
    simp
  have hc (j : Fin k) : ∑ i, wall (frame k) (i, j) y = k := by
    simp_rw [frame_wall]
    rw [Finset.sum_add_distrib, y.property.2 j]
    simp
  have h := switch_sum hk (fun i j => wall (frame k) (i, j) y) (fun i j => hy (i, j)) hr hc p q
  have h0 (l m : Fin k) (hlm : l = p ∨ m = q) : D (l, m) (switch p q l m) = 0 := by
    have : switch p q l m = 0 := by
      ext c
      obtain ⟨i, j⟩ := c
      rw [switch_apply]
      rcases hlm with rfl | rfl <;> simp [pairing]
    rw [this, map_zero]
  have h1 (l m : Fin k) (hl : l ≠ p) (hm : m ≠ q) : D (l, m) (switch p q l m) = ((k : ℝ) ^ 2)⁻¹ *
      (wall (frame k) (l, m) y * ((1 - defect (wall (frame k) (l, q) y)) *
        (trunc (wall (frame k) (p, m) y) + 13 / 2) + (1 - defect (wall (frame k) (p, m) y)) *
          (trunc (wall (frame k) (l, q) y) + 13 / 2)) -
        weight (wall (frame k) (l, q) y) (wall (frame k) (p, m) y)) := by
    rw [hv]
    simp only [switch_apply, pairing, hl, hm, hl.symm, hm.symm, if_true, if_false]
    ring
  have h2 : ∑ c : Cell k, D c (switch p q c.1 c.2) = ∑ l ∈ Finset.univ.erase p,
      ∑ m ∈ Finset.univ.erase q, D (l, m) (switch p q l m) := by
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      Finset.sum_eq_zero fun m _ => h0 p m (Or.inl rfl), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), h0 l q (Or.inr rfl), zero_add]
  rw [h2, Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun m hm =>
    h1 l m (Finset.ne_of_mem_erase hl) (Finset.ne_of_mem_erase hm)]
  simp_rw [← Finset.mul_sum]
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem field_norm (hk : 0 < k) (p q : Fin k) {y : V k} (hy : y ∈ relativeBody k k) :
    ‖field p q y‖ ≤ 14880 := by
  have hkR : (0 : ℝ) < k := by positivity
  rw [body_eq hk] at hy
  have hs : ∑ c : Cell k, wall (frame k) c y = (k : ℝ) ^ 2 := by
    simp_rw [frame_wall]
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type (fun c : Cell k => y.val c),
      Finset.sum_eq_zero fun i _ => y.property.1 i]
    simp [sq]
  calc _ ≤ ∑ c : Cell k, ((k : ℝ) ^ 2)⁻¹ * 14880 * wall (frame k) c y := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        have h1 := weight_nonneg (hy (c.1, q)) (hy (p, c.2))
        have h2 := weight_le (hy (c.1, q)) (hy (p, c.2))
        have h3 := hy c
        rw [norm_smul, coef, norm_mul, norm_neg, norm_inv, norm_eq_abs, norm_eq_abs,
          abs_of_nonneg (sq_nonneg (k : ℝ)), abs_of_nonneg (mul_nonneg h3 h1)]
        calc _ ≤ ((k : ℝ) ^ 2)⁻¹ * (wall (frame k) c y * 7440) * 2 := by
              gcongr
              exact switch_norm _ _ _ _
          _ = _ := by ring
    _ = 14880 := by
        rw [← Finset.mul_sum, hs]
        field_simp

theorem field_wall (hk : 0 < k) (p q : Fin k) {y : V k} (hy : y ∈ relativeBody k k) (c : Cell k)
    (hc : c ≠ (p, q)) (h0 : wall (frame k) c y = 0) : 0 ≤ ⟪field p q y, frame k c⟫ := by
  rw [body_eq hk] at hy
  obtain ⟨i, j⟩ := c
  rw [field, _root_.sum_inner]
  refine Finset.sum_nonneg fun c _ => ?_
  obtain ⟨l, m⟩ := c
  have hw := weight_nonneg (hy (l, q)) (hy (p, m))
  have hr : 0 ≤ ((k : ℝ) ^ 2)⁻¹ := by positivity
  have h2 : ⟪coef p q (l, m) y • switch p q l m, frame k (i, j)⟫ =
      coef p q (l, m) y * ⟪frame k (i, j), switch p q l m⟫ := by
    change ⟪coef p q (l, m) y • (switch p q l m).val, (frame k (i, j)).val⟫ =
      coef p q (l, m) y * ⟪(frame k (i, j)).val, (switch p q l m).val⟫
    rw [real_inner_smul_left, real_inner_comm]
  change 0 ≤ ⟪coef p q (l, m) y • switch p q l m, frame k (i, j)⟫
  rw [h2, frame_inner, switch_apply, coef]
  by_cases hlm : (i, j) = (l, m)
  · rw [← hlm, h0]
    simp
  · have hE : pairing p l i * pairing q m j ≤ 0 := by
      simp only [pairing]
      by_cases a1 : i = p <;> by_cases a2 : j = q <;> by_cases a3 : i = l <;> by_cases a4 : j = m <;>
        simp_all
    have h1 := mul_nonneg (mul_nonneg hr (mul_nonneg (hy (l, m)) hw)) (neg_nonneg.mpr hE)
    linarith

end ReflectedFiber.SquareReflection.Weighted
