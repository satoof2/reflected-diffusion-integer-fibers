module

public import ReflectedFiber.Spectrum.Projection
public import ReflectedFiber.Compact

/-!
# The discrete eigenfunctions in order of rank

`probabilityMode F k i` are orthonormal in `L²(μ_L)`, and combinations of the ranks at most `i`
have energy at most `λ_{L,i}` times their squared norm. Multiplicities are kept, since the index is
the rank.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

theorem inner_probabilityMode (i j : Fin (F.card k)) :
    F.inner k (probabilityMode F k i) (probabilityMode F k j) = if i = j then 1 else 0 := by
  have h1 : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  have h2 := orthonormal_iff_ite.1 (rankBasis F k).orthonormal i j
  rw [← h2, PiLp.inner_apply, FiberFamily.inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Real.inner_apply, probabilityMode, probabilityMode, mul_mul_mul_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel_left₀ h1]

/-- The Rayleigh bound on the span of finitely many modes of rank at most `i`. -/
theorem energy_sum_probabilityMode_le {ι : Type*} [Fintype ι] {i : ℕ} (hi : i < F.card k)
    (r : ι → Fin (F.card k)) (hr : ∀ j, (r j : ℕ) ≤ i) (c : ι → ℝ) :
    F.energy k (fun z => ∑ j, c j * probabilityMode F k (r j) z) ≤ F.eigenvalue k i *
      F.inner k (fun z => ∑ j, c j * probabilityMode F k (r j) z)
        (fun z => ∑ j, c j * probabilityMode F k (r j) z) := by
  let x : EuclideanSpace ℝ (F.State k) :=
    ∑ j, (c j * Real.sqrt (F.card k : ℝ)) • rankBasis F k (r j)
  have hx : x.ofLp = fun z => ∑ j, c j * probabilityMode F k (r j) z := by
    funext z
    simp only [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      probabilityMode, mul_assoc]
  rw [← hx]
  refine energy_le_eigenvalue_of_support F k hi fun l hl => ?_
  simp only [x, _root_.inner_sum, real_inner_smul_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : l ≠ r j := fun h => by have := hr j; rw [← h] at this; omega
  rw [(rankBasis F k).orthonormal.2 h, mul_zero]

theorem energy_probabilityMode_le (i : Fin (F.card k)) :
    F.energy k (probabilityMode F k i) ≤ F.eigenvalue k i := by
  have h := energy_sum_probabilityMode_le F k i.2 (fun _ : Fin 1 => i) (fun _ => le_rfl) fun _ => 1
  simpa [inner_probabilityMode] using h

end ReflectedFiber.Spectrum
