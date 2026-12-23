import ReflectedFiber.Applications.StripSpeed.TableTime
import ReflectedFiber.Applications.StripSpeed.Effective
import ReflectedFiber.Consequences.Period
import ReflectedFiber.Main

namespace ReflectedFiber.Applications.StripSpeed
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section

def segment : Set axis := {v | (v : E 4) ∈ pt 0 '' Set.Icc 0 1}

theorem unitHeat : ∃ q, Body.IsHeatKernel segment unitOp q := by
  let S := limit (fun _ => 0) (by simp [Thin])
  obtain ⟨q,hq,_⟩ := NeumannKernel.exists_heatKernel S.isCompact_body
    (Profile.convex_body S) (Columns.interior_nonempty S) unitPos
  exact ⟨q,hq⟩

/-- The unit-speed interval time. In the embedding t ↦ (0,0,t,-t) the
squared metric factor is two, hence the operator 2 I. -/
def H := Body.mixTime segment unitHeat.choose (1/4)

variable {w φ : ℕ → ℕ} (hw : Thin w) (hφ : StrictMono φ)

def ratio (w : ℕ → ℕ) (k : ℕ) :=
  ((family w).mixTime k (1/4) : ℝ) / ((k+1 : ℕ) : ℝ)^2

theorem fixedEffective {m : ℕ} (h : ∀ k, w (φ k) = m) :
    IsEffective ((limit w hw).subseq φ hφ) (fixedLabels hφ h) (speed m • unitOp) where
  toIsPosDef := positive (speed_pos m)
  formula v := by
    change IsLeast (D.cellValues axis short (layers m) v) ⟪speed m • unitOp v,v⟫
    exact (congrArg (IsLeast (D.cellValues axis short (layers m) v))
      (real_inner_smul_left (unitOp v) v (speed m))).mpr (leastFixed m v)

theorem wideEffective (h : Tendsto (w ∘ φ) atTop atTop) :
    IsEffective ((limit w hw).subseq φ hφ) (wideLabels hφ h) ((1/8 : ℝ) • unitOp) where
  toIsPosDef := positive (by norm_num)
  formula v := by
    change IsLeast (D.cellValues axis ∅ {0} v) ⟪(1/8 : ℝ) • unitOp v,v⟫
    exact (congrArg (IsLeast (D.cellValues axis ∅ {0} v))
      (real_inner_smul_left (unitOp v) v (1/8 : ℝ))).mpr (leastWide v)

theorem clock {a : ℝ} (ha : 0 < a) (Λ : BoundedLabels ((family w).subseq φ hφ))
    (hc : IsEffective ((limit w hw).subseq φ hφ) Λ (a • unitOp)) :
    Tendsto (ratio w ∘ φ) atTop (𝓝 (H/a)) := by
  have hq := Period.isHeatKernel_smul unitHeat.choose_spec ha
  have hk := ((Main.theoremB _ Λ _ hc).2 _ hq).1
  have hp := NoCutoff.kernelProperties (S := (limit w hw).subseq φ hφ) hc hq
  have ht := NoCutoff.tendsto_mixTime (S := (limit w hw).subseq φ hφ) hq hp hk
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)
  unfold H
  rw [← Period.mixTime_smul (K := segment) (q := unitHeat.choose) ha]
  exact ht

include hw hφ in
theorem fixedMix {m : ℕ} (h : ∀ k, w (φ k) = m) :
    Tendsto (ratio w ∘ φ) atTop (𝓝 (H / speed m)) :=
  clock hw hφ (speed_pos m) _ (fixedEffective hw hφ h)

include hw hφ in
theorem wideMix (h : Tendsto (w ∘ φ) atTop atTop) :
    Tendsto (ratio w ∘ φ) atTop (𝓝 (8 * H)) := by
  convert clock hw hφ (by norm_num : (0 : ℝ) < 1/8) _ (wideEffective hw hφ h) using 2
  ring
end
end ReflectedFiber.Applications.StripSpeed
