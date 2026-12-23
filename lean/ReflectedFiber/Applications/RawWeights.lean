import ReflectedFiber.Applications.UniformOrder
import FiberMix.Raw
import FiberMix.Weights

/-! Chapter 8, th:raw and fixed proposal weights. -/
namespace ReflectedFiber.RawWeights
open ReflectedFiber.Gaussian (fmMoves)
open FiberMix (Between Kernel Weights)

variable {m n : ℕ} {D : MoveData m n}

/-- Absolute gap and both precision regimes, with the paper's discrete clock. -/
def Estimates (S : SingleFiber D) (Q : Kernel S.State) (c C d₀ : ℝ) : Prop :=
  (∃ r, IsGreatest (abs '' Clocks.meanZeroEigenvalues Q.mat) r ∧
    Between c C (1 - r) ((S.width : ℝ) ^ 2)⁻¹) ∧
  Between c C (S.mixTime Q.mat (1 / 4) : ℝ) ((S.width : ℝ) ^ 2) ∧
  (d₀ ≤ S.width → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    Between c C (S.mixTime Q.mat ε : ℝ) ((S.width : ℝ) ^ 2 * Real.log (1 / ε)))

private theorem transfer (S : SingleFiber D) [Nontrivial S.State] (Q : Kernel S.State)
    {c C d₀ : ℝ} (hg : Between c C (FiberMix.absGap Q) ((S.width : ℝ) ^ 2)⁻¹)
    (ht : FiberMix.Times Q S.width c C d₀) : Estimates S Q c C d₀ := by
  have time (ε Y : ℝ) (h : FiberMix.Time Q ε c C Y) :
      Between c C (S.mixTime Q.mat ε : ℝ) Y := by
    obtain ⟨t, hit, bound⟩ := h
    rw [((SingleFiber.hit_iff (S := S) Q).1 hit).2]
    exact bound
  exact ⟨⟨_, Clocks.isGreatest_rho Q, hg⟩, time _ _ ht.1,
    fun hw ε hp hq => time _ _ (ht.2 hw ε hp hq)⟩

theorem raw (D : MoveData m n) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ S : SingleFiber D, 1 < S.card → Estimates S S.kernelK c C d₀ := by
  obtain ⟨c, C, d₀, hc, hC, hd, H⟩ := FiberMix.raw D.A (fmMoves D)
  refine ⟨c, C, d₀, hc, hC, hd, fun S h => ?_⟩
  have := S.one_lt_card_iff.1 h
  have b := H (S.slice h)
  rw [SingleFiber.kernelK_slice] at b
  exact transfer S S.kernelK b.1 b.2

/-- Both signs receive half the direction weight before rejection. -/
def Both (W : Weights (fmMoves D)) (c C d₀ : ℝ) : Prop :=
  ∀ (S : SingleFiber D) (h : 1 < S.card),
    Estimates S ((S.slice h).P_w W) c C d₀ ∧ Estimates S ((S.slice h).K_w W) c C d₀

theorem weighted (D : MoveData m n) (η : ℝ) (hη : 0 < η) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ W : Weights (fmMoves D), (∀ g, η ≤ W.w g) → Both W c C d₀ := by
  obtain ⟨c, C, d₀, hc, hC, hd, H⟩ := FiberMix.weighted D.A (fmMoves D) η hη
  refine ⟨c, C, d₀, hc, hC, hd, fun W hw S h => ?_⟩
  have := S.one_lt_card_iff.1 h
  obtain ⟨⟨gp, tp⟩, gk, tk⟩ := H W hw (S.slice h)
  rw [← FiberMix.P_w_absGap_eq_gap] at gp
  exact ⟨transfer S ((S.slice h).P_w W) gp tp, transfer S ((S.slice h).K_w W) gk tk⟩

theorem fixed (W : Weights (fmMoves D)) (hw : ∀ g, 0 < W.w g) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧ Both W c C d₀ := by
  have : Nonempty ↥(fmMoves D).val := (fmMoves D).property.1.to_subtype
  obtain ⟨g, -, hg⟩ := Finset.exists_min_image Finset.univ W.w Finset.univ_nonempty
  obtain ⟨c, C, d₀, hc, hC, hd, H⟩ := weighted D _ (hw g)
  exact ⟨c, C, d₀, hc, hC, hd, H W fun i => hg i (Finset.mem_univ i)⟩

end ReflectedFiber.RawWeights
