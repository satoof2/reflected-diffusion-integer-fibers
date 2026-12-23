module

public import ReflectedFiber.Cell.Abstract
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Correctors on a finite label set

The section "Projection in edge space" of `paper/cells.tex`, for one finite set `S` of labels. The
corrector `X b` is linear in the longitudinal increments `b`, has mean zero, and its residual
`b_g + X b (a + σ_g) - X b a` is orthogonal to all gradients (`IsCorrector`). The remaining facts
are consequences of the orthogonality.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.Cell

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset ι} {σ : ι → G} {S : Finset G}

/-- `X b` is a normalized potential whose corrected increments are conserved at every label. -/
structure IsCorrector (B : Finset ι) (σ : ι → G) (S : Finset G)
    (X : (ι → ℝ) →ₗ[ℝ] G → ℝ) : Prop where
  sum_eq_zero : ∀ b, ∑ a ∈ S, X b a = 0
  eq_zero : ∀ b, ∀ a ∉ S, X b a = 0
  conserved : ∀ b (φ : G → ℝ), ∑ g ∈ B, ∑ a ∈ S with a + σ g ∈ S,
    (b g + X b (a + σ g) - X b a) * (φ (a + σ g) - φ a) = 0

theorem exists_isCorrector (B : Finset ι) (σ : ι → G) (hS : S.Nonempty) :
    ∃ X, IsCorrector B σ S X := by
  classical
  let grad : (G → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (B × S) :=
    { toFun := fun φ => WithLp.toLp 2 fun e =>
        if e.2.1 + σ e.1 ∈ S then φ (e.2.1 + σ e.1) - φ e.2.1 else 0
      map_add' := fun φ ψ => by
        ext e; simp only [PiLp.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r φ => by
        ext e; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let data : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (B × S) :=
    { toFun := fun b => WithLp.toLp 2 fun e => if e.2.1 + σ e.1 ∈ S then b e.1 else 0
      map_add' := fun φ ψ => by
        ext e; simp only [PiLp.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r φ => by
        ext e; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let center : (G → ℝ) →ₗ[ℝ] G → ℝ :=
    { toFun := fun φ a => if a ∈ S then φ a - (#S : ℝ)⁻¹ * ∑ a ∈ S, φ a else 0
      map_add' := fun φ ψ => by
        funext a; simp only [Pi.add_apply, sum_add_distrib]; split_ifs <;> ring
      map_smul' := fun r φ => by
        funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
        split_ifs <;> ring }
  have hcenter (φ : G → ℝ) : grad (center φ) = grad φ := by
    ext e
    change (if _ then (if _ then _ else _) - (if _ then _ else _) else _) = if _ then _ else _
    split_ifs with h1 h2 <;> first | exact (h2 e.2.2).elim | ring
  let N := LinearMap.range grad
  obtain ⟨s, hs⟩ := grad.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict grad)
  have hs' (y : N) : grad (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  let X := center ∘ₗ (-(s ∘ₗ (N.orthogonalProjectionOnto : _ →ₗ[ℝ] N) ∘ₗ data))
  have hX (b : ι → ℝ) : data b + grad (X b) = data b - N.orthogonalProjectionOnto (data b) := by
    simp only [X, LinearMap.comp_apply, hcenter, LinearMap.neg_apply, map_neg, hs']
    exact (sub_eq_add_neg _ _).symm
  have h0 : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hS).ne'
  refine ⟨X, fun b => ?_, fun b a ha => ?_, fun b φ => ?_⟩
  · change ∑ a ∈ S, (if a ∈ S then _ else _) = 0
    rw [sum_congr rfl fun a ha => ite_eq_left ha, sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_inv_cancel_left₀ h0, sub_self]
  · change (if a ∈ S then _ else _) = 0
    exact ite_eq_right ha
  · have h1 : inner ℝ (data b + grad (X b)) (grad φ) = 0 := by
      rw [hX]
      exact N.starProjection_inner_eq_zero _ _ ⟨φ, rfl⟩
    rw [← h1, PiLp.inner_apply, Fintype.sum_prod_type, ← sum_coe_sort B]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_filter, ← sum_coe_sort S]
    refine sum_congr rfl fun a _ => ?_
    rw [PiLp.add_apply]
    change _ = inner ℝ ((if _ then _ else _) + if _ then _ else _) (if _ then _ else _)
    split_ifs
    · simp only [RCLike.inner_apply, conj_trivial]; ring
    · simp

namespace IsCorrector

variable {X : (ι → ℝ) →ₗ[ℝ] G → ℝ} (h : IsCorrector B σ S X)
include h

/-- The energy of any potential splits orthogonally. -/
theorem energy_eq (b : ι → ℝ) (φ : G → ℝ) :
    energy B σ S b φ = energy B σ S b (X b) + energy B σ S 0 (φ - X b) := by
  have h1 : energy B σ S b φ = energy B σ S b (X b) + energy B σ S 0 (φ - X b) +
      2 * ∑ g ∈ B, ∑ a ∈ S with a + σ g ∈ S,
        (b g + X b (a + σ g) - X b a) * ((φ - X b) (a + σ g) - (φ - X b) a) := by
    simp only [energy, mul_sum, ← sum_add_distrib, Pi.sub_apply, Pi.zero_apply]
    exact sum_congr rfl fun g _ => sum_congr rfl fun a _ => by ring
  rw [h1, h.conserved, mul_zero, add_zero]

/-- The corrector minimizes the energy. -/
theorem isLeast (b : ι → ℝ) :
    IsLeast (Set.range (energy B σ S b)) (energy B σ S b (X b)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨φ, rfl⟩
  rw [h.energy_eq b φ]
  exact le_add_of_nonneg_right (energy_nonneg _ _ _ _ _)

theorem iInf_energy (b : ι → ℝ) : ⨅ φ, energy B σ S b φ = energy B σ S b (X b) :=
  (h.isLeast b).csInf_eq

omit h in
/-- The energy of the zero potential. -/
theorem energy_zero_le (b : ι → ℝ) : energy B σ S b 0 ≤ #S * ∑ g ∈ B, b g ^ 2 := by
  rw [energy, mul_sum]
  refine sum_le_sum fun g _ => ?_
  simp only [Pi.zero_apply, add_zero, sub_zero, sum_const, nsmul_eq_mul]
  gcongr
  exact filter_subset _ _

/-- The Dirichlet energy of the corrector is at most `h ∑ b_g²`. -/
theorem energy_corrector_le (b : ι → ℝ) :
    energy B σ S 0 (X b) ≤ #S * ∑ g ∈ B, b g ^ 2 := by
  have h1 := h.energy_eq b 0
  have h2 := energy_nonneg B σ S b (X b)
  have h3 : energy B σ S 0 (0 - X b) = energy B σ S 0 (X b) := by
    simp only [energy, Pi.sub_apply, Pi.zero_apply]
    exact sum_congr rfl fun g _ => sum_congr rfl fun a _ => by ring
  linarith [energy_zero_le (B := B) (σ := σ) (S := S) b]

/-- The second formula for the matrix `h T`: one residual may be replaced by the increments. -/
theorem sum_mul_residual (b b' : ι → ℝ) :
    ∑ g ∈ B, ∑ a ∈ S with a + σ g ∈ S,
        (b g + X b (a + σ g) - X b a) * (b' g + X b' (a + σ g) - X b' a) =
      ∑ g ∈ B, ∑ a ∈ S with a + σ g ∈ S, (b g + X b (a + σ g) - X b a) * b' g := by
  rw [← sub_eq_zero, ← h.conserved b (X b')]
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun g _ => sum_congr rfl fun a _ => by ring

/-- The normalized minimizer is unique if only constants have zero Dirichlet energy. -/
theorem eqOn_of_isLeast (hS : S.Nonempty)
    (hconst : ∀ φ : G → ℝ, energy B σ S 0 φ = 0 → ∀ a ∈ S, ∀ a' ∈ S, φ a = φ a')
    {b : ι → ℝ} {φ : G → ℝ} (hφ : ∑ a ∈ S, φ a = 0)
    (hmin : ∀ ψ, energy B σ S b φ ≤ energy B σ S b ψ) : ∀ a ∈ S, φ a = X b a := by
  have h1 : energy B σ S 0 (φ - X b) = 0 := by
    have := h.energy_eq b φ
    have := hmin (X b)
    linarith [energy_nonneg B σ S 0 (φ - X b)]
  intro a ha
  have h2 : ∑ a' ∈ S, (φ - X b) a' = #S * (φ - X b) a := by
    rw [sum_congr rfl fun a' ha' => hconst _ h1 a' ha' a ha, sum_const, nsmul_eq_mul]
  simp only [Pi.sub_apply, sum_sub_distrib, hφ, h.sum_eq_zero, sub_zero] at h2
  have h0 : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hS).ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left h0)

end IsCorrector

end ReflectedFiber.Cell
