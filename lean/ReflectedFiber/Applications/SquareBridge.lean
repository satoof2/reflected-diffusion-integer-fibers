module
public import ReflectedFiber.Applications.SquareBridge.Body
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section


/-! Algebraic clocks from `paper/square.tex`; no diffusion is postulated here. -/
namespace ReflectedFiber.SquareBridge
noncomputable def heatTime (k : ℕ) (v : ℝ) : ℝ := v / (k : ℝ)^2
noncomputable def microTime (k : ℕ) (s : ℝ) : ℝ := k * s

theorem three_clocks {k : ℕ} (hk : 0 < k) (s : ℝ) :
    heatTime k (microTime k s) = s / k := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  unfold heatTime microTime
  field_simp

theorem heat_micro_inverse {k : ℕ} (hk : 0 < k) (t : ℝ) :
    heatTime k ((k : ℝ)^2 * t) = t := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  unfold heatTime
  field_simp

noncomputable def dilatePath (k : ℕ) (X : ℝ → Fin k → Fin k → ℝ)
    (v : ℝ) (i j : Fin k) : ℝ := k * X (heatTime k v) i j

theorem dilatePath_dimensionless {k : ℕ} (hk : 0 < k)
    (X : ℝ → Fin k → Fin k → ℝ) (s : ℝ) (i j : Fin k) :
    dilatePath k X (microTime k s) i j = k * X (s / k) i j := by
  simp only [dilatePath, three_clocks hk]

theorem total_count_clock {k n : ℝ} (hk : k ≠ 0) (hn : n ≠ 0) (T : ℝ) :
    T / n^2 = k^2 * (T / (k*n)^2) := by
  field_simp

noncomputable section
variable {k : ℕ}

theorem dilated_uniform (hk : 0 < k) :
    (bodyUniform k 1).map (fun x => (k : ℝ) • x) = bodyUniform k k := by
  simpa using map_bodyUniform_smul hk zero_lt_one (Nat.cast_pos.mpr hk : (0 : ℝ) < k)

def identityTable (k : ℕ) : E k := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0

theorem identity_mem (k : ℕ) : identityTable k ∈ Body k 1 := by
  constructor
  · rintro ⟨i,j⟩
    simp [identityTable]
    split <;> norm_num
  · constructor <;> intro i <;>
      simp [rowSum, colSum, identityTable]

/-- Both choices of start are preserved under centering. -/
theorem centered_starts (F : E k → ℝ) :
    (∃ v ∈ relativeBody k 1, translate 1 v = identityTable k ∧
      F (translate 1 v) = F (identityTable k)) ∧
    sSup ((F ∘ translate 1) '' relativeBody k 1) = sSup (F '' Body k 1) := by
  constructor
  · have h := identity_mem k
    rw [← translate_image] at h
    obtain ⟨v,hv,e⟩ := h
    exact ⟨v,hv,e,congrArg F e⟩
  · rw [← translate_image k 1, Set.image_image]
    <;> rfl

theorem dim_pos (hk : 2 ≤ k) : 0 < (d k : ℝ) := by
  exact Nat.cast_pos.mpr (pow_pos (by omega : 0 < k - 1) 2)

/-- On scalar observables the time change sends the heat derivative to Δ/d. -/
theorem generator_clock (f : ℝ → ℝ) {t L : ℝ}
    (hf : HasDerivAt f L (t / d k)) :
    HasDerivAt (fun u : ℝ => f (u / d k)) (L / d k) t := by
  simpa [Function.comp_def, div_eq_mul_inv] using! hf.comp t ((hasDerivAt_id' t).div_const (d k : ℝ))

theorem threshold_clock (hk : 2 ≤ k) (t : ℝ) : (d k : ℝ) * t / d k = t := by
  have := (dim_pos hk).ne'
  field_simp

theorem attempted_steps (k n : ℕ) (c : ℝ) :
    ⌊(n : ℝ)^2 * (c * k)⌋₊ = ⌊c * k * (n : ℝ)^2⌋₊ := by rw [mul_comm]
end
end ReflectedFiber.SquareBridge
