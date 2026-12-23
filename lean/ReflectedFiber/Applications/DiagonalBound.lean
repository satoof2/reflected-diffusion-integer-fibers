import ReflectedFiber.Applications.DiagonalBound.Distance
import ReflectedFiber.Consequences.Collapse.Width

/-!
# A lower bound when the dimension grows

The finite-size bound of `paper/tables.tex`, chapter "A lower bound when the dimension grows", with
the proof of `paper/diagonal.tex`.

An `R × S` table with `R, S ≥ 2` has `k` rows and `k` columns of sum `k`, and the other margins have
total `B` on each side (`Diagonal k B r c`). The remaining margins are arbitrary nonnegative
integers, they may be unequal and they may vanish. With `p = 1 / (R (R - 1) S (S - 1))`:

* `Diagonal.tv_lower`: from any start whose `k` distinguished diagonal entries equal `k`,
  `TV(j) ≥ 1 - 2 / k - 2 (k + B) / k² ((1 + p k)^j - 1)` for every `j`.
* `Diagonal.worstTV_lower`: the same bound for the worst start. The start exists.
* `Diagonal.mixTimeFrom_lower`, `Diagonal.mixTime_lower`: the logarithmic bounds, for
  `0 < ε < 1 - 2 / k`.

The distances and mixing times are `FiberFamily.tv`, `worstTV`, `mixTimeFrom` and `mixTime` of
`Contracts` for the constant family `Diagonal.walk`. Time counts proposals, including the holding
steps and the rejected proposals. The fiber is connected (`preconnected`), so the mixing times are
attained and do not use the convention `sInf ∅ = 0`.
-/

namespace ReflectedFiber.DiagonalBound

variable {R S k B : ℕ} {r : Fin R → ℕ} {c : Fin S → ℕ}

namespace Diagonal

variable (h : Diagonal k B r c) (hR : 2 ≤ R) (hS : 2 ≤ S)
include h

/-- The distance reaches every positive accuracy. -/
theorem worstTV_mixTime_le (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (h.walk hR hS).worstTV n ((h.walk hR hS).mixTime n ε) ≤ ε :=
  Collapse.worstTV_mixTime_le _ n h0 h1

/-- **The logarithmic lower bound** for the worst-case mixing time, in proposals. -/
theorem mixTime_lower (hk : 0 < k) (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1 - 2 / (k : ℝ)) :
    Real.log (1 + (1 - ε - 2 / k) * k ^ 2 / (2 * (k + B))) / Real.log (1 + proposal R S * k) ≤
      (h.walk hR hS).mixTime n ε := by
  have h1 : ε ≤ 1 := hε.le.trans (sub_le_self _ (by positivity))
  exact log_div_log_le hR hS hk hε
    ((h.worstTV_lower hR hS hk n _).trans (h.worstTV_mixTime_le hR hS n h0 h1))

/-- The same bound for the mixing time from a start with full diagonal. -/
theorem mixTimeFrom_lower (hk : 0 < k) (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1 - 2 / (k : ℝ))
    (x : (h.walk hR hS).State n) (hx : ∀ i, entry x.1 (h.row i) (h.col i) = k) :
    Real.log (1 + (1 - ε - 2 / k) * k ^ 2 / (2 * (k + B))) / Real.log (1 + proposal R S * k) ≤
      (h.walk hR hS).mixTimeFrom n x ε := by
  have h1 : ε ≤ 1 := hε.le.trans (sub_le_self _ (by positivity))
  refine log_div_log_le hR hS hk hε ((h.tv_lower hR hS hk n _ x hx).trans ?_)
  exact Nat.sInf_mem (s := {m | (h.walk hR hS).tv n m x ≤ ε})
    ⟨_, (Profile.tv_le_worstTV' (h.walk hR hS) n _ x).trans (h.worstTV_mixTime_le hR hS n h0 h1)⟩

end Diagonal

/-! ### The square case `R = S = k` -/

/-- `T(ε) ≥ log (1 + (1 - ε - 2 / k) k / 2) / log (1 + 1 / (k (k - 1)²))` for square tables. -/
theorem square_mixTime_lower (hk : 2 ≤ k) (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1 - 2 / (k : ℝ)) :
    Real.log (1 + (1 - ε - 2 / k) * k / 2) / Real.log (1 + 1 / (k * (k - 1) ^ 2)) ≤
      ((square k).walk hk hk).mixTime n ε := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  convert (square k).mixTime_lower hk hk (by omega) n h0 hε using 4
  · rw [Nat.cast_zero, add_zero]
    field_simp
  · rw [proposal_square]
    field_simp

end ReflectedFiber.DiagonalBound
