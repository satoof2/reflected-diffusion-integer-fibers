import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Folding a product of circles onto the cube

`paper/special.tex`, "Independent coordinate directions", second half.

* `circle u v = 1 + 2 ∑_{l ≥ 1} exp (-π² l² u) cos (π l v)`: the heat density on the circle of length
  two. `K u x y` is the Neumann kernel of the unit interval, `K_u(x, y)` in the paper.
* `K_eq_fold`: `K u` is the average of `circle u` over the two points folded onto the same point.
* `fold_le`: the `L¹` distance of the product kernel to one is largest from the corner `0`. The
  coordinates are folded one after the other, which only uses Fubini's theorem.
* `fold_corner`: every corner has the same distance.
-/

namespace ReflectedFiber.Applications.BoxHeat

open MeasureTheory Set
open scoped Real

/-! ### The kernels in one dimension -/

/-- The term of frequency `l + 1`. -/
noncomputable def term (u v : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-(π ^ 2 * ((l : ℝ) + 1) ^ 2 * u)) * Real.cos (π * ((l : ℝ) + 1) * v)

/-- The heat density on the circle of length two, relative to the uniform law. -/
noncomputable def circle (u v : ℝ) : ℝ := 1 + 2 * ∑' l : ℕ, term u v l

/-- `K_u(x, y) = 1 + 2 ∑_{l ≥ 1} exp (-π² l² u) cos (π l x) cos (π l y)`. -/
noncomputable def K (u x y : ℝ) : ℝ :=
  1 + 2 * ∑' l : ℕ, Real.exp (-(π ^ 2 * ((l : ℝ) + 1) ^ 2 * u)) *
    Real.cos (π * ((l : ℝ) + 1) * x) * Real.cos (π * ((l : ℝ) + 1) * y)

theorem exp_le_geometric {u : ℝ} (hu : 0 < u) (l : ℕ) :
    Real.exp (-(π ^ 2 * ((l : ℝ) + 1) ^ 2 * u)) ≤ Real.exp (-(π ^ 2 * u)) ^ l := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h1 : (l : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ π ^ 2 * u by positivity)]

theorem summable_geometric {u : ℝ} (hu : 0 < u) :
    Summable fun l : ℕ => Real.exp (-(π ^ 2 * u)) ^ l :=
  summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity)))

theorem norm_term_le {u : ℝ} (hu : 0 < u) (v : ℝ) (l : ℕ) :
    ‖term u v l‖ ≤ Real.exp (-(π ^ 2 * u)) ^ l := by
  rw [term, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    (exp_le_geometric hu l)

theorem summable_term {u : ℝ} (hu : 0 < u) (v : ℝ) : Summable (term u v) :=
  Summable.of_norm_bounded (g := fun l : ℕ => Real.exp (-(π ^ 2 * u)) ^ l)
    (summable_geometric hu) (norm_term_le hu v)

theorem continuous_circle {u : ℝ} (hu : 0 < u) : Continuous (circle u) :=
  continuous_const.add (continuous_const.mul (continuous_tsum
    (fun l => by unfold term; fun_prop) (summable_geometric hu) fun l v => norm_term_le hu v l))

theorem circle_neg (u v : ℝ) : circle u (-v) = circle u v := by simp [circle, term]

theorem circle_add_two (u v : ℝ) : circle u (v + 2) = circle u v := by
  refine congrArg (fun s => 1 + 2 * s) (tsum_congr fun l => ?_)
  rw [term, term, show π * ((l : ℝ) + 1) * (v + 2) = π * ((l : ℝ) + 1) * v + ((l + 1 : ℕ) : ℝ) * (2 * π) by
    push_cast; ring, Real.cos_add_nat_mul_two_pi]

/-- Folding the circle: the two preimages of a point have equal weight. -/
theorem K_eq_fold {u : ℝ} (hu : 0 < u) (x y : ℝ) :
    K u x y = (circle u (x - y) + circle u (x + y)) / 2 := by
  have h := (summable_term hu (x - y)).tsum_add (summable_term hu (x + y))
  have e : ∑' l : ℕ, Real.exp (-(π ^ 2 * ((l : ℝ) + 1) ^ 2 * u)) *
      Real.cos (π * ((l : ℝ) + 1) * x) * Real.cos (π * ((l : ℝ) + 1) * y) =
      (∑' l, (term u (x - y) l + term u (x + y) l)) / 2 := by
    rw [← tsum_div_const]
    refine tsum_congr fun l => ?_
    simp only [term, mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    ring
  rw [K, e, h, circle, circle]
  generalize ∑' l, term u (x - y) l = s
  generalize ∑' l, term u (x + y) l = s'
  ring

theorem K_zero (u y : ℝ) : K u 0 y = circle u y := by simp [K, circle, term]

theorem cos_one_sub (l : ℕ) (v : ℝ) : Real.cos (π * ((l : ℝ) + 1) * (1 - v)) =
    (-1) ^ (l + 1) * Real.cos (π * ((l : ℝ) + 1) * v) := by
  rw [show π * ((l : ℝ) + 1) * (1 - v) = ((l + 1 : ℕ) : ℝ) * π - π * ((l : ℝ) + 1) * v by
    push_cast; ring, Real.cos_nat_mul_pi_sub]

/-- The reflection of the interval. -/
theorem K_one_sub (u x y : ℝ) : K u (1 - x) (1 - y) = K u x y := by
  unfold K
  refine congrArg (fun s => 1 + 2 * s) (tsum_congr fun l => ?_)
  rw [cos_one_sub, cos_one_sub]
  have h1 : ((-1 : ℝ) ^ (l + 1)) * (-1) ^ (l + 1) = 1 := by rw [← mul_pow]; simp
  generalize (-1 : ℝ) ^ (l + 1) = s at h1
  generalize Real.exp _ = e
  generalize Real.cos _ = a
  generalize Real.cos _ = b
  linear_combination e * a * b * h1

theorem continuous_K {u : ℝ} (hu : 0 < u) : Continuous fun p : ℝ × ℝ => K u p.1 p.2 := by
  simp only [K_eq_fold hu]
  have := continuous_circle hu
  fun_prop

attribute [irreducible] K circle

theorem continuous_K_right {u : ℝ} (hu : 0 < u) (x : ℝ) : Continuous (K u x) :=
  (continuous_K hu).comp (Continuous.prodMk_right x)

/-- **Folding contracts total variation, and the origin gives equality.** The constant `c` stands
for the factors of the other coordinates. -/
theorem fold_one {u : ℝ} (hu : 0 < u) (c x : ℝ) :
    ∫ y in Icc (0 : ℝ) 1, |c * K u x y - 1| ≤ ∫ y in Icc (0 : ℝ) 1, |c * K u 0 y - 1| := by
  let f := fun v => |c * circle u v - 1|
  have hf : Continuous f := by have := continuous_circle hu; fun_prop
  have hp : Function.Periodic f 2 := fun v => by simp only [f, circle_add_two]
  have hn (v) : f (-v) = f v := by simp only [f, circle_neg]
  have hs (a : ℝ) :
      (∫ y in (0 : ℝ)..1, (f (a - y) + f (a + y)) / 2) = (∫ y in a - 1..a - 1 + 2, f y) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_left, sub_zero,
      add_zero, intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _), show a - 1 + 2 = a + 1 by ring]
  have hK : Continuous fun y => K u x y := continuous_K_right hu x
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ y in (0 : ℝ)..1, (f (x - y) + f (x + y)) / 2 := by
      refine intervalIntegral.integral_mono (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun y => ?_
      have e : c * K u x y - 1 =
          ((c * circle u (x - y) - 1) + (c * circle u (x + y) - 1)) / 2 := by
        rw [K_eq_fold hu]; ring
      simp only [f]
      rw [e, abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ = ∫ y in (0 : ℝ)..1, (f (0 - y) + f (0 + y)) / 2 := by
      rw [hs, hs, hp.intervalIntegral_add_eq (x - 1) (0 - 1)]
    _ = _ := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [zero_sub, zero_add, hn, f, K_zero]
      ring

/-! ### The cube -/

/-- Uniform probability on the unit cube. -/
noncomputable abbrev cube (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

theorem cube_eq (ι : Type*) [Fintype ι] :
    cube ι = volume.restrict (Icc (0 : ι → ℝ) 1) := by
  rw [cube, ← Measure.restrict_pi_pi, ← Set.pi_univ_Icc]
  rfl

theorem integrable_cube {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (cube ι) := by
  rw [cube_eq]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

theorem integral_cube_succ {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂cube (Fin (n + 1)) =
      ∫ a in Icc (0 : ℝ) 1, ∫ y, f (Fin.cons a y) ∂cube (Fin n) := by
  have hm := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) 1)) 0).symm
  have e (p : ℝ × (Fin n → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hg := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (integrable_cube hf)
  simp only [Function.comp_def, e] at hg
  rw [← integral_prod _ hg, ← hm.integral_comp']
  simp only [e]

/-- The product kernel is farthest from equilibrium when started at the origin. The constant `c`
is needed for the induction over the coordinates. -/
theorem fold_le_mul {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (x : Fin n → ℝ) (c : ℝ) :
    ∫ y, |c * ∏ i, K (u i) (x i) (y i) - 1| ∂cube (Fin n) ≤
      ∫ y, |c * ∏ i, K (u i) 0 (y i) - 1| ∂cube (Fin n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hc (v : ℝ) (i) : Continuous (K (u i) v) := continuous_K_right (hu i) v
    have hc0 (x : Fin (n + 1) → ℝ) :
        Continuous fun y : Fin (n + 1) → ℝ => |c * ∏ i, K (u i) (x i) (y i) - 1| := by
      have := fun i => hc (x i) i
      fun_prop
    let g (v : ℝ) (p : ℝ × (Fin n → ℝ)) :=
      |c * K (u 0) v p.1 * ∏ i : Fin n, K (u i.succ) 0 (p.2 i) - 1|
    have hg (v : ℝ) : Continuous (g v) := by
      have h1 := hc v 0
      have h2 := fun i : Fin n => hc 0 i.succ
      simp only [g]
      fun_prop
    have hgi (v : ℝ) : Integrable (g v)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (cube (Fin n))) := by
      rw [cube_eq, Measure.prod_restrict]
      exact (hg v).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have swap (v : ℝ) : ∫ a in Icc (0 : ℝ) 1, ∫ y, g v (a, y) ∂cube (Fin n) =
        ∫ y, (∫ a in Icc (0 : ℝ) 1, g v (a, y)) ∂cube (Fin n) :=
      integral_integral_swap (f := fun a y => g v (a, y)) (hgi v)
    rw [integral_cube_succ (hc0 x), integral_cube_succ (hc0 fun _ => 0)]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
    calc
      _ ≤ ∫ a in Icc (0 : ℝ) 1, ∫ y, g (x 0) (a, y) ∂cube (Fin n) := by
        refine integral_mono_of_nonneg (.of_forall fun a => integral_nonneg fun y => abs_nonneg _)
          (hgi _).integral_prod_left (.of_forall fun a => ?_)
        exact ih (fun i => hu i.succ) (fun i => x i.succ) (c * K (u 0) (x 0) a)
      _ = ∫ y, (∫ a in Icc (0 : ℝ) 1, g (x 0) (a, y)) ∂cube (Fin n) :=
        swap _
      _ ≤ ∫ y, (∫ a in Icc (0 : ℝ) 1, g 0 (a, y)) ∂cube (Fin n) := by
        refine integral_mono (hgi _).integral_prod_right (hgi _).integral_prod_right fun y => ?_
        have h := fold_one (hu 0) (c * ∏ i : Fin n, K (u i.succ) 0 (y i)) (x 0)
        simp only [g]
        simpa only [mul_right_comm c] using h
      _ = _ := (swap 0).symm

/-- **The corner is worst**, for a general finite index set. -/
theorem fold_le {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∀ i, 0 < u i) (x : ι → ℝ) :
    ∫ y, |∏ i, K (u i) (x i) (y i) - 1| ∂cube ι ≤ ∫ y, |∏ i, K (u i) 0 (y i) - 1| ∂cube ι := by
  let e := (Fintype.equivFin ι).symm
  have hm := measurePreserving_piCongrLeft (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) e
  have h (x : ι → ℝ) : ∫ y, |∏ i, K (u i) (x i) (y i) - 1| ∂cube ι =
      ∫ y, |1 * ∏ i, K (u (e i)) (x (e i)) (y i) - 1| ∂cube (Fin (Fintype.card ι)) := by
    rw [cube, ← hm.integral_comp']
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [one_mul]
    rw [← e.prod_comp]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [h, h fun _ => 0]
  exact fold_le_mul (fun i => hu (e i)) _ 1

/-- All corners have the same distance to equilibrium. -/
theorem fold_corner {ι : Type*} [Fintype ι] (u : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∫ y, |∏ i, K (u i) (x i) (y i) - 1| ∂cube ι = ∫ y, |∏ i, K (u i) 0 (y i) - 1| ∂cube ι := by
  classical
  let r (i : ι) : ℝ ≃ᵐ ℝ := if x i = 0 then MeasurableEquiv.refl ℝ else MeasurableEquiv.subLeft 1
  have hr (i : ι) : MeasurePreserving (r i) (volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    by_cases h : x i = 0
    · simp only [r, h, ite_true]
      exact MeasurePreserving.id _
    · simp only [r, h, ite_false]
      have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      have h2 : (fun y : ℝ => 1 - y) ⁻¹' Icc 0 1 = Icc 0 1 := by
        ext y; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;>
          constructor <;> linarith
      rw [h2] at h1
      exact h1
  have hm := measurePreserving_pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1))
    (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) hr
  have he : MeasurableEmbedding fun (y : ι → ℝ) i => r i (y i) :=
    (MeasurableEquiv.piCongrRight r).measurableEmbedding
  rw [← hm.integral_comp he]
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine congrArg (fun p => |p - 1|) (Finset.prod_congr rfl fun i _ => ?_)
  change K (u i) (x i) (r i (y i)) = _
  rcases hx i with h | h
  · have hy : r i (y i) = y i := by simp [r, h]
    rw [hy, h]
  · have hy : r i (y i) = 1 - y i := by simp only [r, h, one_ne_zero, ite_false]; rfl
    have h0 := K_one_sub (u i) 0 (y i)
    rw [sub_zero] at h0
    rw [hy, h, h0]

end ReflectedFiber.Applications.BoxHeat
