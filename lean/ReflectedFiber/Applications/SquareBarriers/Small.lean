/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/{Vanish,Small}.lean. Used with permission.

`prop:vanish` and `prop:small` for one path, from the comparison curves and the restart bound. -/
module
public import ReflectedFiber.Applications.SquareBarriers.Contact
public import ReflectedFiber.Applications.SquareBarriers.Restart
import all ReflectedFiber.Applications.SquareReflection.Uniform

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareBarriers.Small
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection
open Reflection Restart Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

variable {k : ℕ} {ε C : ℝ} {Y : ℝ → E k}

def late (ε : ℝ) (k : ℕ) : Set ℝ≥0 :=
  {v | (1/2+ε)*k ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*k}

/-- At the critical time `k/2` the two curves bound the maximum by the shift alone. -/
lemma half_lt {δ : ℝ} (hk : 0 < k) (h : Contact.belowBoth δ Y) :
    Increment.M Y (k/2) < δ + δ^2/2 := by
  have hh := (h.scaled hk (s := 1/2) (by norm_num)).1
  rw [← mul_div_assoc,mul_one] at hh
  have he : Contact.U δ ((↑(1/2 : ℝ≥0)) : ℝ) = δ + δ^2/2 := by
    norm_num [Contact.U,Contact.z]
  rw [he,Increment.H] at hh
  exact lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg
    (div_nonneg (energyQ_nonneg (Y ((k/2 : ℝ≥0) : ℝ))) (Nat.cast_nonneg _)) (by norm_num))) hh

lemma half_bound (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) (he : 0 < ε)
    (hv : Increment.M Y (k/2) ≤ ε/16) :
    W Y (k/2) ≤ ε*k/8 := by
  refine (W_le hk hy _).trans ?_
  unfold P
  have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  nlinarith [mul_nonneg he.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Restart at k/2. The first branch is already below the common error
term as soon as the elapsed time is at least ε k. -/
lemma late_bound (hk : 0 < k) (he : 0 < ε) (hc : 0 < C)
    (hw : W Y (k/2) ≤ ε*k/8)
    (hr : RestartBound k (W Y) (1/4) C)
    {v : ℝ≥0} (hv : v ∈ late ε k) :
    P Y v ≤ (25/16*C)*log k := by
  obtain ⟨hl,hu⟩ := hv
  have h0 : 0 ≤ ε*k := by positivity
  have ht : ((k/2:ℝ≥0):ℝ) = (k:ℝ)/2 := by push_cast; rfl
  have hstart : (k:ℝ≥0)/2 ≤ v := NNReal.coe_le_coe.mp (by linarith)
  have hend : v ≤ 3*k := by exact_mod_cast (show (v:ℝ) ≤ 3*k by linarith)
  have hlog : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast hk)
  have hE := mul_nonneg hc.le hlog
  refine (P_le_W Y v).trans ((hr _ _ hstart hend).trans (max_le ?_ ?_))
  · linarith
  · rw [beta_eq]
    exact le_of_eq (by ring)

end ReflectedFiber.SquareBarriers.Small
