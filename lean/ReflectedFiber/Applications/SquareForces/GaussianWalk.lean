/- Optional stopping for the exponential of a Gaussian walk, with a second moment bound. It
replaces the continuous stopping argument for `lem:grid`. -/
module
public import ReflectedFiber.Applications.SquareReflection.Noise
import ReflectedFiber.Applications.SquareReflection.Doob
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareForces
open MeasureTheory ProbabilityTheory Set Filter Real Topology
open scoped ENNReal NNReal NNRat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Walk
variable (D : ℕ → Ω → ℝ) (v x : ℝ)

/-- Exponential of a walk, compensated for steps of variance `v`. -/
def walkExp (l : ℝ) (n : ℕ) (ω : Ω) : ℝ := exp (l * ∑ i ∈ Finset.range n, D i ω - n * (l ^ 2 * v / 2))

/-- The walk has not reached the level `x` against the drift `d` by step `n`. -/
def walkRun (d : ℝ) (n : ℕ) : Set Ω := {ω | ∀ j ≤ n, ∑ i ∈ Finset.range j, D i ω - j * d < x}

/-- The exponential frozen at the first step reaching the level. -/
def walkStop (d l : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  1 + ∑ i ∈ Finset.range n,
    (walkRun D x d i).indicator (fun ω => walkExp D v l (i + 1) ω - walkExp D v l i ω) ω

omit [MeasurableSpace Ω] in
theorem walkStop_spec (d : ℝ) (n : ℕ) (ω : Ω) :
    ∃ j ≤ n, (∀ l, walkStop D v x d l n ω = walkExp D v l j ω) ∧
      (∀ i < j, ∑ a ∈ Finset.range i, D a ω - i * d < x) ∧
      (j = n ∨ x ≤ ∑ a ∈ Finset.range j, D a ω - j * d) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun l => by simp [walkStop, walkExp], by simp, .inl rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, he, hb, hs⟩ := ih
    by_cases hr : ω ∈ walkRun D x d n
    · have hjn : j = n := hs.resolve_right (not_le.mpr (hr j hj))
      subst hjn
      refine ⟨j + 1, le_rfl, fun l => ?_, fun i hi => hr i (Nat.lt_succ_iff.mp hi), .inl rfl⟩
      have := he l
      rw [walkStop] at this ⊢
      rw [Finset.sum_range_succ, ← add_assoc, this, indicator_of_mem hr]
      ring
    · have hx : x ≤ ∑ a ∈ Finset.range j, D a ω - j * d := by
        rcases hs with rfl | h
        · by_contra! hc
          refine hr fun i hi => ?_
          rcases hi.lt_or_eq with h | rfl
          exacts [hb i h, hc]
        · exact h
      refine ⟨j, hj.trans (Nat.le_succ n), fun l => ?_, hb, .inr hx⟩
      rw [← he l, walkStop, walkStop, Finset.sum_range_succ, indicator_of_notMem hr, add_zero]

variable {D v}

theorem walkExp_measurable (hm : ∀ i, Measurable (D i)) (l : ℝ) (n : ℕ) :
    Measurable (walkExp D v l n) := by
  unfold walkExp
  exact (((Finset.measurable_fun_sum _ fun i _ => hm i).const_mul l).sub_const _).exp

theorem walkRun_measurable (hm : ∀ i, Measurable (D i)) (d : ℝ) (n : ℕ) :
    MeasurableSet (walkRun D x d n) := by
  have : walkRun D x d n = ⋂ j ∈ Finset.range (n + 1),
      {ω | ∑ i ∈ Finset.range j, D i ω - j * d < x} := by
    ext ω; simp [walkRun]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt
    ((Finset.measurable_fun_sum _ fun i _ => hm i).sub_const _) measurable_const

theorem walkStop_measurable (hm : ∀ i, Measurable (D i)) (d l : ℝ) (n : ℕ) :
    Measurable (walkStop D v x d l n) := by
  unfold walkStop
  exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    ((walkExp_measurable hm l _).sub (walkExp_measurable hm l _)).indicator
      (walkRun_measurable x hm d i))

/-- Optional stopping for the exponential of a Gaussian walk. -/
theorem walkStop_mean [IsProbabilityMeasure P] (hm : ∀ i, Measurable (D i)) (hi : iIndepFun D P)
    (hv : 0 ≤ v) (hl : ∀ i, P.map (D i) = gaussianReal 0 v.toNNReal) (d l : ℝ) (n : ℕ) :
    Integrable (walkStop D v x d l n) P ∧ ∫ ω, walkStop D v x d l n ω ∂P = 1 := by
  have hstep (i : ℕ) : Integrable (fun ω => exp (l * D i ω - l ^ 2 * v / 2)) P ∧
      ∫ ω, exp (l * D i ω - l ^ 2 * v / 2) ∂P = 1 := by
    have hL : HasLaw (D i) (gaussianReal 0 v.toNNReal) P := ⟨(hm i).aemeasurable, hl i⟩
    have h1 : Integrable (fun ω => exp (l * D i ω)) P := by
      have := integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) l
      rw [← hl i] at this
      exact this.comp_aemeasurable (hm i).aemeasurable
    have h2 := mgf_gaussianReal hL l
    simp only [mgf, zero_mul, zero_add] at h2
    rw [Real.coe_toNNReal _ hv] at h2
    simp only [Real.exp_sub]
    refine ⟨h1.div_const _, ?_⟩
    rw [integral_div, h2, ← Real.exp_sub, exp_eq_one_iff]
    ring
  -- a functional of the steps before `i` is independent of step `i`
  have hind (i : ℕ) (g : (Finset.range i → ℝ) → ℝ) (hg : Measurable g) :
      IndepFun (fun ω => g fun j => D j ω) (fun ω => exp (l * D i ω - l ^ 2 * v / 2)) P := by
    have h := hi.indepFun_finset (Finset.range i) {i} (by simp) hm
    exact h.comp (φ := g) (ψ := fun f : (({i} : Finset ℕ) → ℝ) =>
      exp (l * f ⟨i, by simp⟩ - l ^ 2 * v / 2)) hg (by fun_prop)
  have hsum (i j : ℕ) (hj : j ≤ i) : ∃ f : (Finset.range i → ℝ) → ℝ, Measurable f ∧
      ∀ ω, ∑ a ∈ Finset.range j, D a ω = f fun a => D a ω := by
    refine ⟨fun f => ∑ a ∈ (Finset.range j).attach,
      f ⟨a, Finset.mem_range.mpr ((Finset.mem_range.mp a.2).trans_le hj)⟩, by fun_prop, fun ω => ?_⟩
    exact (Finset.sum_attach (Finset.range j) fun a => D a ω).symm
  have hsucc (i : ℕ) (ω : Ω) : walkExp D v l (i + 1) ω =
      walkExp D v l i ω * exp (l * D i ω - l ^ 2 * v / 2) := by
    rw [walkExp, walkExp, ← exp_add, Finset.sum_range_succ]
    push_cast
    ring_nf
  have hE (i : ℕ) : Integrable (walkExp D v l i) P := by
    induction i with
    | zero => exact (integrable_const (1 : ℝ)).congr (ae_of_all _ fun ω => by simp [walkExp])
    | succ i ih =>
      obtain ⟨f, hf, he⟩ := hsum i i le_rfl
      have := (hind i (fun z => exp (l * f z - i * (l ^ 2 * v / 2))) (by fun_prop))
      have e : (fun ω => (fun z => exp (l * f z - i * (l ^ 2 * v / 2)))
          fun j : Finset.range i => D j ω) = walkExp D v l i := by
        funext ω
        simp only [walkExp, he]
      rw [e] at this
      refine (this.integrable_mul ih (hstep i).1).congr (ae_of_all _ fun ω => ?_)
      exact (hsucc i ω).symm
  have hterm (i : ℕ) : Integrable ((walkRun D x d i).indicator
        (fun ω => walkExp D v l (i + 1) ω - walkExp D v l i ω)) P ∧
      ∫ ω, (walkRun D x d i).indicator
        (fun ω => walkExp D v l (i + 1) ω - walkExp D v l i ω) ω ∂P = 0 := by
    have hR := walkRun_measurable x hm d i
    refine ⟨((hE _).sub (hE _)).indicator hR, ?_⟩
    choose f hf he using fun j : Finset.range (i + 1) => hsum i j (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp j.2))
    let A : Set (Finset.range i → ℝ) := ⋂ j : Finset.range (i + 1), {z | f j z - (j : ℕ) * d < x}
    have hA : MeasurableSet A := MeasurableSet.iInter fun j =>
      measurableSet_lt ((hf j).sub_const _) measurable_const
    have hmem (ω : Ω) : (fun a : Finset.range i => D a ω) ∈ A ↔ ω ∈ walkRun D x d i := by
      simp only [A, mem_iInter, mem_ofPred_eq, ← he, walkRun, Subtype.forall, Finset.mem_range,
        Nat.lt_succ_iff]
    let g : (Finset.range i → ℝ) → ℝ := A.indicator fun z =>
      exp (l * f ⟨i, by simp⟩ z - i * (l ^ 2 * v / 2))
    have hg : Measurable g := (by have := hf ⟨i, by simp⟩; fun_prop : Measurable fun z =>
      exp (l * f ⟨i, by simp⟩ z - i * (l ^ 2 * v / 2))).indicator hA
    have hgE (ω : Ω) : g (fun a => D a ω) = (walkRun D x d i).indicator (walkExp D v l i) ω := by
      by_cases h : ω ∈ walkRun D x d i
      · rw [indicator_of_mem h]
        simp only [g]
        rw [indicator_of_mem ((hmem ω).mpr h), ← he]
        rfl
      · rw [indicator_of_notMem h]
        exact indicator_of_notMem (mt (hmem ω).mp h) _
    have hI := hind i g hg
    simp only [hgE] at hI
    have h1 := hI.integral_fun_mul_eq_mul_integral ((hE i).indicator hR).aestronglyMeasurable
      (hstep i).1.aestronglyMeasurable
    rw [(hstep i).2, mul_one] at h1
    have h2 : Integrable (fun ω => (walkRun D x d i).indicator (walkExp D v l i) ω *
        exp (l * D i ω - l ^ 2 * v / 2)) P := hI.integrable_mul ((hE i).indicator hR) (hstep i).1
    have e : (fun ω => (walkRun D x d i).indicator
        (fun ω => walkExp D v l (i + 1) ω - walkExp D v l i ω) ω) = fun ω =>
        (walkRun D x d i).indicator (walkExp D v l i) ω * exp (l * D i ω - l ^ 2 * v / 2) -
          (walkRun D x d i).indicator (walkExp D v l i) ω := by
      funext ω
      by_cases h : ω ∈ walkRun D x d i <;> simp [h, hsucc]
    rw [e, integral_sub h2 ((hE i).indicator hR), h1, sub_self]
  constructor
  · exact (integrable_const 1).add (integrable_finsetSum _ fun i _ => (hterm i).1)
  · unfold walkStop
    rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun i _ => (hterm i).1),
      integral_finsetSum _ fun i _ => (hterm i).1]
    simp [(hterm _).2]

/-- Freezing keeps the second moment below that of the terminal exponential. -/
theorem walkStop_sq [IsProbabilityMeasure P] (hm : ∀ i, Measurable (D i)) (hi : iIndepFun D P)
    (hv : 0 ≤ v) (hl : ∀ i, P.map (D i) = gaussianReal 0 v.toNNReal) (d l : ℝ) (n : ℕ) :
    MemLp (walkStop D v x d l n) 2 P ∧
      ∫ ω, walkStop D v x d l n ω ^ 2 ∂P ≤ exp (n * (l ^ 2 * v)) := by
  obtain ⟨h1, h2⟩ := walkStop_mean x hm hi hv hl d (2 * l) n
  have hb (ω : Ω) : walkStop D v x d l n ω ^ 2 ≤
      exp (n * (l ^ 2 * v)) * walkStop D v x d (2 * l) n ω := by
    obtain ⟨j, hj, he, -⟩ := walkStop_spec D v x d n ω
    rw [he, he, walkExp, walkExp, ← exp_nat_mul, ← exp_add, exp_le_exp]
    have : (j : ℝ) * (l ^ 2 * v) ≤ n * (l ^ 2 * v) := by gcongr
    push_cast
    nlinarith
  have hs : Integrable (fun ω => walkStop D v x d l n ω ^ 2) P :=
    (h1.const_mul _).mono' ((walkStop_measurable x hm d l n).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨(memLp_two_iff_integrable_sq
    (walkStop_measurable x hm d l n).aestronglyMeasurable).mpr hs, ?_⟩
  refine (integral_mono hs (h1.const_mul _) hb).trans_eq ?_
  rw [integral_const_mul, h2, mul_one]

end Walk
end ReflectedFiber.SquareForces
