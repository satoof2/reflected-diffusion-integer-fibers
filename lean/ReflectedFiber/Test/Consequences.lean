import ReflectedFiber.Consequences
import ReflectedFiber.Main
import ReflectedFiber.Test.Cell

/-!
# Audit of the consequences of Chapter 6

Types and axioms of the statements collected in `ReflectedFiber.Consequences`, and their combination
with Theorems A, B and C.
-/

open Filter Topology
open ReflectedFiber ReflectedFiber.Contract
open scoped RealInnerProductSpace

/-! ### Collected statements -/

#check @Consequences.onLimit
#check @Consequences.exists_onLimit
#check @Consequences.prescribed_fails
#print axioms Consequences.onLimit
#print axioms Consequences.exists_onLimit
#print axioms Consequences.prescribed_fails
#check @Consequences.onFamily
#check @Consequences.varying_accuracy
#check @Consequences.period_realized
#print axioms Consequences.onFamily
#print axioms Consequences.varying_accuracy
#print axioms Consequences.period_realized

/-! ### Sources, Formulas-Prescribed -/

#print axioms Consequences.nondegenerateFormula
#print axioms Consequences.nondegenerateFormula_of_positive
#print axioms Consequences.mem_V_iff_of_positive
#print axioms Consequences.faceFormula
#print axioms Consequences.face_H_eq
#print axioms Consequences.face_Y_eq
#print axioms Consequences.face_move_mem_V
#print axioms Consequences.relaxTime_eq
#print axioms Consequences.relaxationLimit
#print axioms Consequences.vanishingPrecision
#print axioms NoCutoff.noCutoff
#print axioms NoCutoff.one_lt_ratio
#print axioms NoCutoff.eventually_mixTime_pos
#print axioms NoCutoff.not_tendsto_one
#print axioms Prescribed.prescribedStart
#print axioms Prescribed.mixTimeFrom_spec
#print axioms Prescribed.not_tendsto_ratio
#print axioms Prescribed.exists_counterexample

/-! ### Sources, Collapse-Reflection -/

#print axioms Collapse.pointCollapse
#print axioms Collapse.tendsto_hausdorffEDist_iff
#print axioms Collapse.Collapses.tendsto_width
#print axioms Collapse.mixTime_eq_zero_of_subsingleton
#print axioms Collapse.projLaw_eq_dirac
#print axioms Collapse.not_tendsto_ratio
#print axioms Collapse.mixTime_sqrtFamily_isTheta
#print axioms Collapse.varying_accuracy
#print axioms Scaling.bodyScaling
#print axioms Scaling.scaleChange
#print axioms Scaling.rescaled_problem
#print axioms Scaling.tendsto_mixTime_real
#print axioms Scaling.accumulationValues
#print axioms Scaling.mapClusterPt_iff
#print axioms Scaling.exists_limit
#print axioms Consequences.process
#print axioms Consequences.law_covariance
#print axioms Consequences.law_direction
#print axioms Consequences.weak_conormal
#print axioms Period.affinePeriod
#print axioms Period.exists_coefficients
#print axioms Period.periodRealized
#print axioms Period.dvd_of_eventual_period

namespace ReflectedFiber.Test.Consequences

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

-- No arguments beyond the data of Chapter 4.
example (S : ScalingLimit F) (Λ : BoundedLabels F) : Consequences.OnLimit S Λ :=
  Consequences.onLimit S Λ

-- Theorems A, B, C and the consequences hold together on one subsequence of every family.
example (S : ScalingLimit F) : ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Λ : BoundedLabels (F.subseq φ hφ)), TheoremA (S.subseq φ hφ) Λ ∧ TheoremB (S.subseq φ hφ) Λ ∧
      TheoremC (S.subseq φ hφ) Λ ∧ Consequences.OnLimit (S.subseq φ hφ) Λ := by
  obtain ⟨φ, hφ, ⟨Λ⟩⟩ := Cell.subsequenceExists F
  have h := (Main.mainTheorem D _ (S.subseq φ hφ)).2 Λ
  exact ⟨φ, hφ, Λ, h.1, h.2.1, h.2.2, Consequences.onLimit _ Λ⟩

-- Lines 18-23 and 25 with the definitions of the contracts unfolded.
example (S : ScalingLimit F) (Λ : BoundedLabels F) :
    ∃ (β : ℝ) (q : ℝ → S.V → S.V → ℝ), 0 < β ∧
      Tendsto (fun k => (F.scale k : ℝ) ^ 2 / F.eigenvalue k 1 / ((F.scale k : ℝ) ^ 2 / β)) atTop
        (𝓝 1) ∧
      (∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
        Tendsto (fun k => (F.mixTime k (ε k) : ℝ) /
          ((F.scale k : ℝ) ^ 2 / β * Real.log (1 / ε k))) atTop (𝓝 1)) ∧
      (∀ ε ε', 0 < ε → ε < ε' → ε' < 1 →
        0 < Body.mixTime S.body q ε' ∧ Body.mixTime S.body q ε' < Body.mixTime S.body q ε ∧
          Tendsto (fun k => (F.mixTime k ε : ℝ) / F.mixTime k ε') atTop
            (𝓝 (Body.mixTime S.body q ε / Body.mixTime S.body q ε'))) ∧
      ∀ (z : ∀ k, F.State k) (x : S.V), Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x) →
        ∀ ε, 0 < ε → ε < 1 →
          Tendsto (fun k => (F.mixTimeFrom k (z k) ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop
            (𝓝 (Body.mixTimeFrom S.body q x ε)) := by
  obtain ⟨C, β, u, q, -, -, -, -, h1, h2, h3, h4⟩ := Consequences.exists_onLimit S Λ
  exact ⟨β 1, q, h1.1, h1.2, h2.2, h3, h4⟩

-- The hypotheses are satisfied by the segments `x + y = L`.
example : Consequences.OnLimit segLimit segLabels := Consequences.onLimit _ _

-- No arguments beyond the family.
example (F : FiberFamily D) : Consequences.OnFamily F := Consequences.onFamily F

-- The hypothesis of `PointCollapse` is satisfied by the intervals of width `⌊√L⌋`.
example (ε : ℝ) (h : 0 < ε) : Tendsto (fun k => (Collapse.sqrtFamily.mixTime k ε : ℝ) /
    (Collapse.sqrtFamily.scale k : ℝ) ^ 2) atTop (𝓝 0) :=
  (Consequences.onFamily _).collapse ⟨fun _ => Classical.arbitrary _,
    Collapse.collapses_of_width Collapse.tendsto_width_sqrtFamily _⟩ ε h

end ReflectedFiber.Test.Consequences
