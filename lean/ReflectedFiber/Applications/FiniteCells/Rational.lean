module

public import ReflectedFiber.Applications.FiniteCells.Effective
public import ReflectedFiber.Columns
import ReflectedFiber.Cell
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The minimum in Theorem A is rational for rational data

This is the first sentence of the section "A finite algorithm" in `paper/computation.tex`. The span
`V` has a basis of lattice vectors, and the covector is given by its pairings with that basis. The
minimum is then attained at a rational covector `λ` and a rational potential
(`exists_rat_isLeast_cellValues`). No rank condition on the remaining parameters is needed. For a
scaling limit the lattice basis exists (`exists_lattice_span`).

The proof applies a `ℚ`-linear retraction `ℝ → ℚ` to a real solution of the optimality conditions,
which are linear equations with integer coefficients.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.FiniteCells

variable {m n : ℕ} {D : MoveData m n} {H : Finset (Fin n)} {Y : Finset (H → ℤ)}

/-- A `ℚ`-linear retraction of the real numbers onto the rational numbers. -/
theorem exists_retraction : ∃ ρ : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, ρ q = q := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  exact ⟨ρ, fun q => LinearMap.congr_fun hρ q⟩

theorem retraction_mul_int (ρ : ℝ →ₗ[ℚ] ℚ) (x : ℝ) (k : ℤ) : ρ (x * k) = ρ x * k := by
  have h : x * k = k • x := by rw [zsmul_eq_mul, mul_comm]
  rw [h, map_zsmul, zsmul_eq_mul, mul_comm]

/-- The retraction commutes with sums that have integer coefficients. -/
theorem retraction_sum {β γ : Type*} (ρ : ℝ →ₗ[ℚ] ℚ) (s : Finset β) (T : β → Finset γ)
    (a : β → γ → ℝ) (k : β → γ → ℤ) :
    ((ρ (∑ g ∈ s, ∑ y ∈ T g, a g y * k g y) : ℚ) : ℝ) =
      ∑ g ∈ s, ∑ y ∈ T g, ((ρ (a g y) : ℚ) : ℝ) * k g y := by
  rw [map_sum, Rat.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_sum, Rat.cast_sum]
  exact sum_congr rfl fun y _ => by rw [retraction_mul_int, Rat.cast_mul, Rat.cast_intCast]

theorem inner_toE (l : E n) (g : Fin n → ℤ) : ⟪l, toE g⟫ = ∑ i, l i * g i := by
  simp [PiLp.inner_apply, mul_comm]

/-- It suffices to test the first conservation law against indicators of labels. -/
theorem gradPair_eq_zero {l : E n} {f : (H → ℤ) → ℝ}
    (h : ∀ w ∈ Y, gradPair D H Y l f (Pi.single w 1) = 0) (φ : (H → ℤ) → ℝ) :
    gradPair D H Y l f φ = 0 := by
  have h1 : gradPair D H Y l f φ = ∑ w ∈ Y, φ w * gradPair D H Y l f (Pi.single w 1) := by
    simp only [gradPair, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    have h2 (z) (hz : z ∈ Y) : ∑ w ∈ Y, φ w * (Pi.single w 1 : (H → ℤ) → ℝ) z = φ z := by
      simp [Pi.single_apply, hz]
    have h3 : ∑ w ∈ Y, φ w * (incr H l f g y *
        ((Pi.single w 1 : (H → ℤ) → ℝ) (y + restr H g) - (Pi.single w 1 : (H → ℤ) → ℝ) y)) =
        incr H l f g y * (∑ w ∈ Y, φ w * (Pi.single w 1 : (H → ℤ) → ℝ) (y + restr H g) -
          ∑ w ∈ Y, φ w * (Pi.single w 1 : (H → ℤ) → ℝ) y) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    rw [h3, h2 _ hy', h2 _ hy]
  rw [h1]
  exact sum_eq_zero fun w hw => by rw [h w hw, mul_zero]

theorem sum_smul_toE_apply {β : Type*} (s : Finset β) (a : β → ℝ) (b : β → Fin n → ℤ)
    (k : Fin n) : (∑ i ∈ s, a i • toE (b i)) k = ∑ i ∈ s, a i * b i k := by
  change EuclideanSpace.proj (𝕜 := ℝ) k (∑ i ∈ s, a i • toE (b i)) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem drift_apply (l : E n) (f : (H → ℤ) → ℝ) (k : Fin n) :
    drift D H Y l f k =
      ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, incr H l f g y * g k := by
  change EuclideanSpace.proj (𝕜 := ℝ) k (drift D H Y l f) = _
  rw [drift, map_sum]
  exact sum_congr rfl fun g _ => sum_smul_toE_apply _ _ (fun _ => g) k

variable (D H Y) in
/-- The sum of squares for a rational covector and a rational potential. -/
def ratCost (l : Fin n → ℚ) (f : (H → ℤ) → ℚ) : ℚ :=
  ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, (∑ i, l i * g i + f (y + restr H g) - f y) ^ 2

theorem cellCost_cast (l : Fin n → ℚ) (f : (H → ℤ) → ℚ) :
    D.cellCost H Y (WithLp.toLp 2 fun i => (l i : ℝ)) (fun y => (f y : ℝ)) =
      (ratCost D H Y l f : ℚ) := by
  rw [MoveData.cellCost, ratCost, Rat.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Rat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_toE]
  push_cast
  rfl

theorem prob_cast : D.prob / #Y = ((1 / (4 * D.s) / #Y : ℚ) : ℝ) := by
  rw [MoveData.prob]
  push_cast
  rfl

/-- **Exact arithmetic suffices.** Let `V` be spanned by lattice vectors `B i` and let the pairings
of `v` with them be rational. Then the minimum in Theorem A is attained at a rational covector and a
rational potential. In particular its value is rational. -/
theorem exists_rat_isLeast_cellValues (hY : Y.Nonempty) {V : Submodule ℝ (E n)} {κ : Type*}
    [Fintype κ] {B : κ → Fin n → ℤ} (hV : Submodule.span ℝ (Set.range fun i => toE (B i)) = V)
    {v : V} {ξ : κ → ℚ} (hv : ∀ i, ⟪(v : E n), toE (B i)⟫ = ξ i) :
    ∃ (l : Fin n → ℚ) (f : (H → ℤ) → ℚ),
      V.orthogonalProjectionOnto (WithLp.toLp 2 fun i => (l i : ℝ)) = v ∧
        IsLeast (D.cellValues V H Y v) (1 / (4 * D.s) / #Y * ratCost D H Y l f : ℚ) := by
  obtain ⟨ρ, hρ⟩ := exists_retraction
  -- a real minimizer
  obtain ⟨l₀, f₀, hl₀, hmin⟩ : ∃ l f, V.orthogonalProjectionOnto l = v ∧
      IsLeast (D.cellValues V H Y v) (D.prob / #Y * D.cellCost H Y l f) := by
    obtain ⟨C, -, hC⟩ := Cell.exists_form D V H Y
    have h := hC v
    obtain ⟨l, f, hl, he⟩ := h.1
    exact ⟨l, f, hl, he ▸ h⟩
  have hopt := (isLeast_cellValues_iff hY V (l := l₀) (f := f₀)).1 (hl₀ ▸ hmin)
  let l : Fin n → ℚ := fun i => ρ (l₀ i)
  let f : (H → ℤ) → ℚ := fun y => ρ (f₀ y)
  let L : E n := WithLp.toLp 2 fun i => (l i : ℝ)
  let F : (H → ℤ) → ℝ := fun y => (f y : ℝ)
  have hin (g : Fin n → ℤ) : ⟪L, toE g⟫ = ((ρ ⟪l₀, toE g⟫ : ℚ) : ℝ) := by
    rw [inner_toE, inner_toE, map_sum]
    push_cast
    exact sum_congr rfl fun i _ => by rw [retraction_mul_int]; push_cast; rfl
  have hincr (g : Fin n → ℤ) (y : H → ℤ) :
      incr H L F g y = ((ρ (incr H l₀ f₀ g y) : ℚ) : ℝ) := by
    simp only [incr, hin, map_add, map_sub]
    push_cast
    rfl
  have hproj : V.orthogonalProjectionOnto L = v := by
    have h1 : L - v ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal']
      intro x hx
      rw [← hV] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have h2 : ⟪l₀, toE (B i)⟫ = ξ i := by
          have hB : toE (B i) ∈ V := hV ▸ Submodule.subset_span ⟨i, rfl⟩
          rw [← hv, ← hl₀]
          exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := V)
            ⟨toE (B i), hB⟩ l₀).symm
        rw [inner_sub_left, hv, hin, h2, hρ, sub_self]
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul r x _ hx => rw [real_inner_smul_right, hx, mul_zero]
    have h2 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h1
    rwa [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_eq_zero] at h2
  have hgrad : ∀ φ, gradPair D H Y L F φ = 0 := by
    refine gradPair_eq_zero fun w _ => ?_
    let k (x : H → ℤ) : ℤ := if x = w then 1 else 0
    have h1 (l' : E n) (f' : (H → ℤ) → ℝ) : gradPair D H Y l' f' (Pi.single w 1) =
        ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y,
          incr H l' f' g y * ((k (y + restr H g) - k y : ℤ) : ℝ) := by
      refine sum_congr rfl fun g _ => sum_congr rfl fun y _ => ?_
      rw [Int.cast_sub]
      simp [Pi.single_apply, k]
    have h2 := retraction_sum ρ D.moves (fun g => Y.filter fun y => y + restr H g ∈ Y)
      (incr H l₀ f₀) fun g y => k (y + restr H g) - k y
    rw [← h1 l₀ f₀, hopt.1, map_zero, Rat.cast_zero] at h2
    rw [h1 L F, h2]
    exact sum_congr rfl fun g _ => sum_congr rfl fun y _ => by rw [hincr]
  have hdrift : drift D H Y L F ∈ V := by
    have h1 := hopt.2
    rw [← hV] at h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    have h2 : drift D H Y L F = ∑ i, ((ρ (c i) : ℚ) : ℝ) • toE (B i) := by
      ext k
      have h3 := congrArg (fun x : E n => ((ρ (x k) : ℚ) : ℝ)) hc
      dsimp only at h3
      rw [sum_smul_toE_apply, drift_apply] at h3
      simp only [map_sum, retraction_mul_int] at h3
      push_cast at h3
      rw [sum_smul_toE_apply, drift_apply, h3]
      simp only [hincr]
    rw [h2, ← hV]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := (isLeast_cellValues_iff (D := D) hY V (l := L) (f := F)).2 ⟨hgrad, hdrift⟩
  have hcost : D.cellCost H Y L F = (ratCost D H Y l f : ℚ) := cellCost_cast l f
  rw [hproj, hcost, prob_cast, ← Rat.cast_mul] at hfin
  exact ⟨l, f, hproj, hfin⟩

/-- The span of a scaling limit has a lattice basis, as the algorithm requires. -/
theorem exists_lattice_span {F : FiberFamily D} (S : ScalingLimit F) :
    ∃ (d : ℕ) (B : Fin d → Fin n → ℤ), LinearIndependent ℝ (fun i => toE (B i)) ∧
      Submodule.span ℝ (Set.range fun i => toE (B i)) = S.V := by
  obtain ⟨c⟩ := Columns.nonempty_chart S
  exact ⟨c.d, c.B, c.linearIndependent_real_B, c.span_B⟩

end ReflectedFiber.FiniteCells
