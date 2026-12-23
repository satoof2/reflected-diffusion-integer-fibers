import ReflectedFiber.Applications.MeshMoments

/-! Uses of `ReflectedFiber.Applications.MeshMoments`, with the types and the axioms. -/

open MeasureTheory Set
open ReflectedFiber.Paths

namespace ReflectedFiber.MeshMoments.Test

variable {m n : ℕ} {D : MoveData m n}

/-- The statement of the paper: `p ≥ 4`, any initial law, mesh times `l, l' ≤ N`. -/
theorem paper_form (D : MoveData m n) (p : ℕ) (_ : 4 ≤ p) : ∃ C : ℝ,
    ∀ (F : FiberFamily D) (S : ScalingLimit F) (k : ℕ) (ν : F.State k → ℝ),
      (∀ z, 0 ≤ ν z) → ∑ z, ν z = 1 → ∀ (N : ℕ) (l l' : Fin (N + 1)),
        ∑ z, ν z * ∑ a : Fin (N + 1) → F.State k,
            F.pathWeight k z a * dist (S.pos k (a l')) (S.pos k (a l)) ^ p ≤
          C * (|(l' : ℝ) - l| / (F.scale k : ℝ) ^ 2) ^ ((p : ℝ) / 2) := by
  obtain ⟨C, -, h⟩ := mesh_moments D p
  exact ⟨C, fun F S k ν h0 h1 N l l' => h F S k ν ⟨h0, h1⟩ N l l'⟩

variable {F : FiberFamily D} {k : ℕ}

open Classical in
theorem isLaw_single (z : F.State k) : IsLaw (Pi.single z 1 : F.State k → ℝ) :=
  ⟨fun w => by by_cases h : w = z <;> simp [h], by simp⟩

theorem isLaw_uniform (F : FiberFamily D) (k : ℕ) :
    IsLaw fun _ : F.State k => (Fintype.card (F.State k) : ℝ)⁻¹ := by
  have h : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  have h' : (Fintype.card (F.State k) : ℝ) ≠ 0 := h.ne'
  refine ⟨fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h']

/-- Order four and a point mass give the contract of Paths again. -/
theorem pathMoments_again (S : ScalingLimit F) : Contract.PathMoments S := by
  classical
  obtain ⟨C, -, h⟩ := path_moments D 4
  refine fun T _ => ⟨C, fun k z s t => ?_⟩
  have := h F S k T _ (isLaw_single z) s t
  rw [pathLawFrom_single] at this
  refine this.trans_eq ?_
  rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- Order five from the uniform law: the exponent is `5 / 2`. -/
example (S : ScalingLimit F) : ∃ C : ℝ, ∀ (k N : ℕ) (l l' : Fin (N + 1)),
    lawExp (fun _ : F.State k => (Fintype.card (F.State k) : ℝ)⁻¹) N
        (fun a => dist (S.pos k (a l')) (S.pos k (a l)) ^ 5) ≤
      C * (|(l' : ℝ) - l| / (F.scale k : ℝ) ^ 2) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, -, h⟩ := mesh_moments D 5
  exact ⟨C, fun k N l l' => by simpa using h F S k _ (isLaw_uniform F k) N l l'⟩

/-- The starting state has the law `ν`. -/
example (ν f : F.State k → ℝ) (N : ℕ) : lawExp ν N (fun a => f (a 0)) = ∑ z, ν z * f z := by
  refine Finset.sum_congr rfl fun z _ => congrArg (ν z * ·) ?_
  rw [← pathExp_const z N (f z)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : F.pathWeight k z a = 0
  · simp [ha]
  · simp only [start_of_weight_ne ha]

#check @paper_form
#check @pathExp_pair
#check @lawExp_pair
#check @transition_moment
#check @mesh_moments
#check @isProbabilityMeasure_pathLawFrom
#check @pathLawFrom_single
#check @integral_pathLawFrom
#check @path_moments
#check @path_mesh_moments

#print axioms pathExp_pair
#print axioms lawExp_pair
#print axioms transition_moment
#print axioms mesh_moments
#print axioms isProbabilityMeasure_pathLawFrom
#print axioms pathLawFrom_single
#print axioms integral_pathLawFrom
#print axioms path_moments
#print axioms path_mesh_moments
#print axioms paper_form
#print axioms pathMoments_again

end ReflectedFiber.MeshMoments.Test
