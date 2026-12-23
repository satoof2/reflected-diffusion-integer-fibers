import ReflectedFiber.Applications.ThinMargins.LimitBody
import ReflectedFiber.Applications.FiniteCells.Effective
import ReflectedFiber.Cell

/-!
# Permutation invariance of the cell minimum, equivariant minimization, and rectangle frame

Implements Sections 2 and 3 of Chapter 55 (`paper/transport.tex`):
* `extendPerm`, `permBlockLI`, `permLabel`: action of `Equiv.Perm (Fin r) × Equiv.Perm (Fin s)` on
  the tangent space `V`, bounded coordinates `H`, and label set `Y`.
* `cellCost_permLI`, `cellValues_permBlockLI`: permutation invariance of the actual cell cost and
  cell minimization problem `MoveData.cellValues` without assuming symmetry of the margins.
* `effective_perm_invariant`, `effective_perm_invariant_inner`: permutation invariance of the
  effective matrix `C` of Theorem A.
* `exists_minimizer_covector_self`: equivariant linear minimization showing that for every
  `v ∈ V`, the minimum in Theorem A is attained at covector `λ = v` (with zero orthogonal
  correction).
* `tableMoves_frame_sum`, `tableMoves_sum_sq`: the weighted sum `∑ g ∈ moves, ⟪v, g⟫ • g = R S • v`
  and `∑ g ∈ moves, ⟪v, g⟫^2 = R S ‖v‖^2` on `V`, connecting `rectangleFrame` and `freeSpeed` to
  `tableMoveData` even in the presence of sublinearly diverging margins.
-/

noncomputable section

namespace ReflectedFiber.ThinMargins

open Finset Filter
open scoped RealInnerProductSpace

private theorem sum_fin_of_support {k n : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, ¬(i.1 < k) → f i = 0) :
    ∑ i : Fin n, f i = ∑ i : Fin k, f (Fin.castLE hkn i) := by
  have h1 : ∑ i : Fin n, f i =
      ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.1 < k), f i := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => i.1 < k)]
    rw [Finset.sum_eq_zero (fun i hi => hf i (mem_filter.1 hi).2), add_zero]
  rw [h1]
  refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; exact ⟨Fin.castLE hkn b, mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
  · intro _ _; rfl

/-! ### Extending surviving-block permutations to the full table -/

/-- Extend a permutation of `Fin r` to `Fin R` (`r ≤ R`) by fixing all indices `≥ r`. -/
def extendPerm {r R : ℕ} (hrR : r ≤ R) (e : Equiv.Perm (Fin r)) : Equiv.Perm (Fin R) where
  toFun i := if h : i.1 < r then Fin.castLE hrR (e ⟨i.1, h⟩) else i
  invFun i := if h : i.1 < r then Fin.castLE hrR (e.symm ⟨i.1, h⟩) else i
  left_inv i := by
    dsimp only
    by_cases h : i.1 < r
    · simp only [h, ↓reduceDIte, Fin.val_castLE, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · simp [h]
  right_inv i := by
    dsimp only
    by_cases h : i.1 < r
    · simp only [h, ↓reduceDIte, Fin.val_castLE, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · simp [h]

@[simp] theorem extendPerm_castLE {r R : ℕ} (hrR : r ≤ R) (e : Equiv.Perm (Fin r)) (i : Fin r) :
    extendPerm hrR e (Fin.castLE hrR i) = Fin.castLE hrR (e i) := by
  simp [extendPerm, i.2]

theorem extendPerm_of_ge {r R : ℕ} (hrR : r ≤ R) (e : Equiv.Perm (Fin r)) {i : Fin R}
    (hi : r ≤ i.1) : extendPerm hrR e i = i := by
  have h : ¬(i.1 < r) := by omega
  simp [extendPerm, h]

@[simp] theorem extendPerm_symm {r R : ℕ} (hrR : r ≤ R) (e : Equiv.Perm (Fin r)) :
    (extendPerm hrR e).symm = extendPerm hrR e.symm := rfl

@[simp] theorem extendPerm_one {r R : ℕ} (hrR : r ≤ R) :
    extendPerm hrR (1 : Equiv.Perm (Fin r)) = 1 := by
  ext i
  by_cases h : i.1 < r <;> simp [extendPerm]

@[simp] theorem extendPerm_refl {r R : ℕ} (hrR : r ≤ R) :
    extendPerm hrR (Equiv.refl (Fin r)) = 1 :=
  extendPerm_one hrR

theorem extendPerm_lt_iff {r R : ℕ} (hrR : r ≤ R) (e : Equiv.Perm (Fin r)) (i : Fin R) :
    (extendPerm hrR e i).1 < r ↔ i.1 < r := by
  by_cases h : i.1 < r
  · simp [extendPerm, h]
  · simp [extendPerm, h]

theorem extendPerm_ge_iff {r M R : ℕ} (hrM : r ≤ M) (hMR : M ≤ R) (e : Equiv.Perm (Fin r))
    (i : Fin R) : M ≤ (extendPerm (le_trans hrM hMR) e i).1 ↔ M ≤ i.1 := by
  by_cases h : i.1 < r
  · have h1 : ¬(M ≤ i.1) := by omega
    have h2 : ¬(M ≤ (e ⟨i.1, h⟩).1) := by have := (e ⟨i.1, h⟩).2; omega
    simp [extendPerm, h, h1, h2]
  · simp [extendPerm, h]

/-! ### Action on the tangent space `V`, bounded coordinates `H`, and label set `Y` -/

namespace ThinMarginData

variable {r M R s N S : ℕ} (d : ThinMarginData r M R s N S)

theorem permLI_mem_blockZeroSubspace (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    {v : E (R * S)} (hv : v ∈ blockZeroSubspace r R s S) :
    permLI (extendPerm d.hrR e) (extendPerm d.hsS f) v ∈ blockZeroSubspace r R s S := by
  let e' := extendPerm d.hrR e
  let f' := extendPerm d.hsS f
  refine ⟨fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · rw [permLI_apply_cell]
    apply hv.1
    intro h
    apply hij
    exact ⟨(extendPerm_lt_iff d.hrR e.symm i).1 h.1, (extendPerm_lt_iff d.hsS f.symm j).1 h.2⟩
  · simp only [permLI_apply_cell]
    rw [f'.symm.sum_comp (fun j => v (cellEquiv R S (e'.symm i, j)))]
    exact hv.2.1 (e'.symm i)
  · simp only [permLI_apply_cell]
    rw [e'.symm.sum_comp (fun i => v (cellEquiv R S (i, f'.symm j)))]
    exact hv.2.2 (f'.symm j)

theorem permLI_mem_V (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    {v : E (R * S)} (hv : v ∈ d.tailScalingLimit.V) :
    permLI (extendPerm d.hrR e) (extendPerm d.hsS f) v ∈ d.tailScalingLimit.V := by
  rw [d.tailScalingLimit_V_eq] at hv ⊢
  exact d.permLI_mem_blockZeroSubspace e f hv

/-- The orthogonal linear isometry on `d.tailScalingLimit.V` induced by `(e, f)`. -/
def permBlockLI (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) :
    d.tailScalingLimit.V ≃ₗᵢ[ℝ] d.tailScalingLimit.V where
  toFun v := ⟨permLI (extendPerm d.hrR e) (extendPerm d.hsS f) v.1, d.permLI_mem_V e f v.2⟩
  invFun v := ⟨permLI (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm) v.1,
    d.permLI_mem_V e.symm f.symm v.2⟩
  map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul _ c v.1)
  left_inv v := Subtype.ext (by
    change permLI (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm)
      (permLI (extendPerm d.hrR e) (extendPerm d.hsS f) v.1) = v.1
    rw [← extendPerm_symm, ← extendPerm_symm, ← permLI_symm]
    exact (permLI _ _).symm_apply_apply v.1)
  right_inv v := Subtype.ext (by
    change permLI (extendPerm d.hrR e) (extendPerm d.hsS f)
      (permLI (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm) v.1) = v.1
    rw [← extendPerm_symm, ← extendPerm_symm, ← permLI_symm]
    exact (permLI _ _).apply_symm_apply v.1)
  norm_map' v := (permLI (extendPerm d.hrR e) (extendPerm d.hsS f)).norm_map v.1

@[simp] theorem permBlockLI_coe (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    (v : d.tailScalingLimit.V) :
    ((d.permBlockLI e f v : d.tailScalingLimit.V) : E (R * S)) =
      permLI (extendPerm d.hrR e) (extendPerm d.hsS f) (v : E (R * S)) := rfl

@[simp] theorem permBlockLI_symm (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) :
    (d.permBlockLI e f).symm = d.permBlockLI e.symm f.symm := rfl

/-- Orthogonal projection onto `V` commutes with `permLI (extendPerm e) (extendPerm f)`. -/
theorem orthogonalProjectionOnto_permLI (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    (l : E (R * S)) :
    d.tailScalingLimit.V.orthogonalProjectionOnto
        (permLI (extendPerm d.hrR e) (extendPerm d.hsS f) l) =
      d.permBlockLI e f (d.tailScalingLimit.V.orthogonalProjectionOnto l) := by
  let U := permLI (extendPerm d.hrR e) (extendPerm d.hsS f)
  let V := d.tailScalingLimit.V
  let p := V.orthogonalProjectionOnto l
  have hsub : U l - (d.permBlockLI e f p : E (R * S)) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : U.symm w ∈ V := by
      have hsym : U.symm = permLI (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm) := by
        simp [U]
      rw [hsym]
      exact d.permLI_mem_V e.symm f.symm hw
    change ⟪w, U l - U (p : E (R * S))⟫ = 0
    have h1 : ⟪w, U l - U (p : E (R * S))⟫ = ⟪U.symm w, l - (p : E (R * S))⟫ := by
      rw [← map_sub, ← U.symm.inner_map_map, U.symm_apply_apply]
    rw [h1, inner_sub_right]
    have h2 : ⟪(p : E (R * S)), U.symm w⟫ = ⟪l, U.symm w⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := V) ⟨U.symm w, hw'⟩ l
    rw [real_inner_comm (U.symm w) l, real_inner_comm (U.symm w) (p : E (R * S))] at h2
    rw [h2, sub_self]
  have h0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hsub
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h0
  exact sub_eq_zero.1 h0

/-- The permutation induced on `thinH M R N S` by `(e, f)`. -/
def permThinH (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) :
    Equiv.Perm (thinH M R N S) where
  toFun a :=
    ⟨permCellEquiv (extendPerm d.hrR e) (extendPerm d.hsS f) a.1, by
      obtain ⟨a, ha⟩ := a
      obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
      rw [permCellEquiv_apply, mem_thinH_iff]
      rw [mem_thinH_iff] at ha
      rw [extendPerm_ge_iff d.hrM d.hMR e i, extendPerm_ge_iff d.hsN d.hNS f j]
      exact ha⟩
  invFun a :=
    ⟨permCellEquiv (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm) a.1, by
      obtain ⟨a, ha⟩ := a
      obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
      rw [permCellEquiv_apply, mem_thinH_iff]
      rw [mem_thinH_iff] at ha
      rw [extendPerm_ge_iff d.hrM d.hMR e.symm i, extendPerm_ge_iff d.hsN d.hNS f.symm j]
      exact ha⟩
  left_inv a := Subtype.ext (by
    dsimp only
    rw [← extendPerm_symm, ← extendPerm_symm, ← permCellEquiv_symm]
    exact (permCellEquiv _ _).symm_apply_apply a.1)
  right_inv a := Subtype.ext (by
    dsimp only
    rw [← extendPerm_symm, ← extendPerm_symm, ← permCellEquiv_symm]
    exact (permCellEquiv _ _).apply_symm_apply a.1)

/-- Action of `(e, f)` on bounded-coordinate configurations `thinH M R N S → ℤ`. -/
def permLabel (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) :
    Equiv.Perm (thinH M R N S → ℤ) where
  toFun y a := y ((d.permThinH e f).symm a)
  invFun y a := y (d.permThinH e f a)
  left_inv y := funext fun a => by simp
  right_inv y := funext fun a => by simp

@[simp] theorem permLabel_symm (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) :
    (d.permLabel e f).symm = d.permLabel e.symm f.symm := rfl

theorem permLabel_mem_thinY (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    {y : thinH M R N S → ℤ} (hy : y ∈ d.thinY) :
    d.permLabel e f y ∈ d.thinY := by
  rw [d.mem_thinY_iff] at hy ⊢
  obtain ⟨hnn, hrow, hcol⟩ := hy
  refine ⟨fun a => hnn _, fun i hi => ?_, fun j hj => ?_⟩
  · have hei : extendPerm d.hrR e.symm i = i :=
      extendPerm_of_ge d.hrR e.symm (le_trans d.hrM hi)
    have hsum : ∑ j : Fin S,
        d.permLabel e f y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ =
        ∑ j : Fin S,
          y ⟨cellEquiv R S (i, extendPerm d.hsS f.symm j),
            (mem_thinH_iff M R N S i _).2 (Or.inl hi)⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change y ⟨permCellEquiv (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm)
        (cellEquiv R S (i, j)), _⟩ = _
      congr 1
      apply Subtype.ext
      change permCellEquiv (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm)
        (cellEquiv R S (i, j)) = cellEquiv R S (i, extendPerm d.hsS f.symm j)
      rw [permCellEquiv_apply, hei]
    rw [hsum, Equiv.sum_comp (extendPerm d.hsS f.symm)
      (fun j => y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩)]
    exact hrow i hi
  · have hfj : extendPerm d.hsS f.symm j = j :=
      extendPerm_of_ge d.hsS f.symm (le_trans d.hsN hj)
    have hsum : ∑ i : Fin R,
        d.permLabel e f y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩ =
        ∑ i : Fin R,
          y ⟨cellEquiv R S (extendPerm d.hrR e.symm i, j),
            (mem_thinH_iff M R N S _ j).2 (Or.inr hj)⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change y ⟨permCellEquiv (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm)
        (cellEquiv R S (i, j)), _⟩ = _
      congr 1
      apply Subtype.ext
      change permCellEquiv (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm)
        (cellEquiv R S (i, j)) = cellEquiv R S (extendPerm d.hrR e.symm i, j)
      rw [permCellEquiv_apply, hfj]
    rw [hsum, Equiv.sum_comp (extendPerm d.hrR e.symm)
      (fun i => y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩)]
    exact hcol j hj

theorem permLabel_add_restr (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    (y : thinH M R N S → ℤ) (g : Fin (R * S) → ℤ) :
    d.permLabel e f (y + restr (thinH M R N S) g) =
      d.permLabel e f y +
        restr (thinH M R N S) (permVec (extendPerm d.hrR e) (extendPerm d.hsS f) g) := by
  funext a
  change y ((d.permThinH e f).symm a) + g ((d.permThinH e f).symm a).1 =
    y ((d.permThinH e f).symm a) +
      g ((permCellEquiv (extendPerm d.hrR e) (extendPerm d.hsS f)).symm a.1)
  congr 2

/-! ### Permutation invariance of `cellCost`, `cellValues`, and the effective matrix `C` -/

/-- The actual cell cost is invariant under all permutations of the `r` surviving rows and
`s` surviving columns, with no symmetry assumed on the margins. -/
theorem cellCost_permLI (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    (l : E (R * S)) (φ : (thinH M R N S → ℤ) → ℝ) :
    d.moveData.cellCost (thinH M R N S) d.thinY
        (permLI (extendPerm d.hrR e) (extendPerm d.hsS f) l)
        (fun y => φ (d.permLabel e.symm f.symm y)) =
      d.moveData.cellCost (thinH M R N S) d.thinY l φ := by
  let e' := extendPerm d.hrR e
  let f' := extendPerm d.hsS f
  let U := permLI e' f'
  let H := thinH M R N S
  unfold MoveData.cellCost
  symm
  refine Finset.sum_bij (fun g _ => permMove d.hR d.hS e' f' g)
    (fun g hg => permMove_mem d.hR d.hS e' f' hg)
    (fun g₁ hg₁ g₂ hg₂ h => by
      have := congrArg (permMove d.hR d.hS e'.symm f'.symm) h
      rwa [permMove_symm_self d.hR d.hS e' f' hg₁,
           permMove_symm_self d.hR d.hS e' f' hg₂] at this)
    (fun g' hg' => ⟨permMove d.hR d.hS e'.symm f'.symm g',
      permMove_mem d.hR d.hS e'.symm f'.symm hg', by
        have := permMove_symm_self d.hR d.hS e'.symm f'.symm hg'
        simpa using this⟩)
    (fun g hg => ?_)
  -- For each move g, either permMove g = permVec g or permMove g = -permVec g.
  by_cases hpos : permVec e' f' g ∈ d.moveData.moves
  · have hpm : permMove d.hR d.hS e' f' g = permVec e' f' g := by
      classical
      unfold permMove; exact ite_eq_left hpos
    rw [hpm]
    refine Finset.sum_bij (fun y _ => d.permLabel e f y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨d.permLabel_mem_thinY e f hy.1, ?_⟩
      rw [← d.permLabel_add_restr e f y g]
      exact d.permLabel_mem_thinY e f hy.2
    · intro y₁ _ y₂ _ h; exact (d.permLabel e f).injective h
    · intro y' hy'
      rw [mem_filter] at hy'
      refine ⟨d.permLabel e.symm f.symm y', mem_filter.2 ⟨d.permLabel_mem_thinY e.symm f.symm hy'.1, ?_⟩,
        by simp [← permLabel_symm]⟩
      have hadd := d.permLabel_add_restr e f (d.permLabel e.symm f.symm y') g
      rw [show d.permLabel e f (d.permLabel e.symm f.symm y') = y' by simp [← permLabel_symm]] at hadd
      have hinv := d.permLabel_mem_thinY e.symm f.symm hy'.2
      rw [← hadd] at hinv
      simpa [← permLabel_symm] using hinv
    · intro y _
      have hinner : ⟪U l, toE (permVec e' f' g)⟫ = ⟪l, toE g⟫ := by
        rw [← permLI_toE e' f' g]
        exact U.inner_map_map l (toE g)
      have hlab1 : d.permLabel e.symm f.symm (d.permLabel e f y + restr (thinH M R N S) (permVec e' f' g)) =
          y + restr (thinH M R N S) g := by
        rw [← d.permLabel_add_restr e f y g]
        simp [← permLabel_symm]
      have hlab2 : d.permLabel e.symm f.symm (d.permLabel e f y) = y := by
        simp [← permLabel_symm]
      dsimp only
      rw [hinner, hlab1, hlab2]
  · have hpm : permMove d.hR d.hS e' f' g = -permVec e' f' g := by
      classical
      unfold permMove; exact ite_eq_right hpos
    rw [hpm]
    -- Reverse edge orientation: map y ↦ permLabel e f (y + restr H g).
    refine Finset.sum_bij (fun y _ => d.permLabel e f (y + restr H g)) ?_ ?_ ?_ ?_
    · intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨d.permLabel_mem_thinY e f hy.2, ?_⟩
      have hback : d.permLabel e f (y + restr H g) + restr H (-permVec e' f' g) =
          d.permLabel e f y := by
        rw [d.permLabel_add_restr e f y g]
        funext a
        change d.permLabel e f y a + permVec e' f' g a.1 + -(permVec e' f' g a.1) = _
        ring
      rw [hback]
      exact d.permLabel_mem_thinY e f hy.1
    · intro y₁ _ y₂ _ h
      have h1 := (d.permLabel e f).injective h
      exact add_right_cancel h1
    · intro y' hy'
      rw [mem_filter] at hy'
      let y := d.permLabel e.symm f.symm (y' + restr H (-permVec e' f' g))
      have hy_mem : y ∈ d.thinY := d.permLabel_mem_thinY e.symm f.symm hy'.2
      have hy_add : y + restr H g = d.permLabel e.symm f.symm y' := by
        apply (d.permLabel e f).injective
        rw [d.permLabel_add_restr e f y g]
        have h1 : d.permLabel e f y = y' + restr H (-permVec e' f' g) := by
          simp [y, ← permLabel_symm]
        have h2 : d.permLabel e f (d.permLabel e.symm f.symm y') = y' := by
          simp [← permLabel_symm]
        rw [h1, h2]
        funext a
        change y' a + -(permVec e' f' g a.1) + permVec e' f' g a.1 = y' a
        ring
      refine ⟨y, mem_filter.2 ⟨hy_mem, hy_add ▸ d.permLabel_mem_thinY e.symm f.symm hy'.1⟩, ?_⟩
      rw [hy_add]
      simp [← permLabel_symm]
    · intro y _
      have hinner : ⟪U l, toE (-permVec e' f' g)⟫ = -⟪l, toE g⟫ := by
        have hneg : toE (-permVec e' f' g) = -toE (permVec e' f' g) := by
          ext a; simp [toE]
        rw [hneg, inner_neg_right, ← permLI_toE e' f' g, U.inner_map_map]
      have hback : d.permLabel e f (y + restr (thinH M R N S) g) +
          restr (thinH M R N S) (-permVec e' f' g) = d.permLabel e f y := by
        rw [d.permLabel_add_restr e f y g]
        funext a
        change d.permLabel e f y a + permVec e' f' g a.1 + -(permVec e' f' g a.1) = _
        ring
      dsimp only
      rw [hback, hinner]
      have h1 : d.permLabel e.symm f.symm (d.permLabel e f y) = y := by simp [← permLabel_symm]
      have h2 : d.permLabel e.symm f.symm (d.permLabel e f (y + restr (thinH M R N S) g)) =
          y + restr (thinH M R N S) g := by
        simp [← permLabel_symm]
      rw [h1, h2]
      ring

/-- The feasible value set `MoveData.cellValues` of Theorem A is invariant under permutations of the
`r` surviving rows and `s` surviving columns. -/
theorem cellValues_permBlockLI (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s))
    (v : d.tailScalingLimit.V) :
    d.moveData.cellValues d.tailScalingLimit.V d.tailBoundedLabels.H d.tailBoundedLabels.Y
        (d.permBlockLI e f v) =
      d.moveData.cellValues d.tailScalingLimit.V d.tailBoundedLabels.H d.tailBoundedLabels.Y v := by
  ext val
  constructor
  · rintro ⟨l, φ, hl, rfl⟩
    refine ⟨permLI (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm) l,
      fun y => φ (d.permLabel e f y), ?_, ?_⟩
    · rw [d.orthogonalProjectionOnto_permLI e.symm f.symm l, hl]
      exact (d.permBlockLI e f).symm_apply_apply v
    · congr 1
      change d.moveData.cellCost (thinH M R N S) d.thinY l φ =
        d.moveData.cellCost (thinH M R N S) d.thinY
          (permLI (extendPerm d.hrR e.symm) (extendPerm d.hsS f.symm) l)
          (fun y => φ (d.permLabel e f y))
      have := d.cellCost_permLI e.symm f.symm l φ
      simpa only [Equiv.symm_symm] using this.symm
  · rintro ⟨l, φ, hl, rfl⟩
    refine ⟨permLI (extendPerm d.hrR e) (extendPerm d.hsS f) l,
      fun y => φ (d.permLabel e.symm f.symm y), ?_, ?_⟩
    · rw [d.orthogonalProjectionOnto_permLI e f l, hl]
    · congr 1
      exact (d.cellCost_permLI e f l φ).symm

/-- Any effective matrix `C` of Theorem A is invariant under surviving-block row and column
permutations. -/
theorem effective_perm_invariant {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C)
    (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) (v : d.tailScalingLimit.V) :
    ⟪C (d.permBlockLI e f v), d.permBlockLI e f v⟫ = ⟪C v, v⟫ := by
  have h1 := hC.formula (d.permBlockLI e f v)
  rw [d.cellValues_permBlockLI e f v] at h1
  exact h1.unique (hC.formula v)

/-- Polarized permutation invariance of the effective matrix `C`. -/
theorem effective_perm_invariant_inner {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C)
    (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) (v w : d.tailScalingLimit.V) :
    ⟪C (d.permBlockLI e f v), d.permBlockLI e f w⟫ = ⟪C v, w⟫ := by
  have hsum := d.effective_perm_invariant hC e f (v + w)
  have hv := d.effective_perm_invariant hC e f v
  have hw := d.effective_perm_invariant hC e f w
  simp only [map_add, inner_add_left, inner_add_right] at hsum
  have hsym1 : ⟪C (d.permBlockLI e f w), d.permBlockLI e f v⟫ =
      ⟪C (d.permBlockLI e f v), d.permBlockLI e f w⟫ := by
    rw [hC.symm, real_inner_comm]
  have hsym2 : ⟪C w, v⟫ = ⟪C v, w⟫ := by
    rw [hC.symm, real_inner_comm]
  linarith

/-! ### Equivariant linear minimization: `λ = v` attains the minimum -/

private theorem sum_perm_apply {X : Type*} [Fintype X] [DecidableEq X] (g : X → ℝ) (x : X) :
    ∑ e : Equiv.Perm X, g (e.symm x) = ((Fintype.card X - 1).factorial : ℝ) * ∑ y : X, g y := by
  have h1 : ∑ e : Equiv.Perm X, g (e.symm x) = ∑ e : Equiv.Perm X, g (e x) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm X)) (fun e => g (e x))
  rw [h1]
  have h2 : ∑ e : Equiv.Perm X, g (e x) =
      ∑ y : X, ∑ e ∈ (univ : Finset (Equiv.Perm X)).filter (fun e => e x = y), g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Equiv.Perm X => e x)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e he => ?_
    rw [(mem_filter.1 he).2]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- All fibers `{e : Perm X | e x = y}` have the same cardinality `(card X - 1)!`.
  have hcard_eq (y₁ y₂ : X) :
      ((univ : Finset (Equiv.Perm X)).filter (fun e => e x = y₁)).card =
      ((univ : Finset (Equiv.Perm X)).filter (fun e => e x = y₂)).card := by
    refine Finset.card_bij (fun e _ => e.trans (Equiv.swap y₁ y₂)) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at he ⊢
      rw [he, Equiv.swap_apply_left]
    · intro e₁ _ e₂ _ h
      ext z
      have hz := congrArg (fun p : Equiv.Perm X => p z) h
      exact (Equiv.swap y₁ y₂).injective hz
    · intro e he
      refine ⟨e.trans (Equiv.swap y₁ y₂), ?_, ?_⟩
      · simp only [mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at he ⊢
        rw [he, Equiv.swap_apply_right]
      · ext z; simp
  have htot : (Fintype.card (Equiv.Perm X)) =
      Fintype.card X * ((univ : Finset (Equiv.Perm X)).filter (fun e => e x = y)).card := by
    have hsum_card := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset (Equiv.Perm X))) (t := (univ : Finset X))
      (f := fun e : Equiv.Perm X => e x) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hsum_card
    rw [hsum_card]
    simp_rw [hcard_eq _ y, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
  rw [Fintype.card_perm] at htot
  have hfact : (Fintype.card X).factorial = Fintype.card X * (Fintype.card X - 1).factorial := by
    cases h : Fintype.card X with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfact] at htot
  exact_mod_cast (Nat.eq_of_mul_eq_mul_left hpos htot).symm

/-- **Equivariant minimization (`paper/transport.tex` §2).**
For every `v ∈ V`, the minimum in Theorem A is attained with covector `λ = v` (no orthogonal
correction outside `V`). -/
theorem exists_minimizer_covector_self {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C) (v : d.tailScalingLimit.V) :
    ∃ f : (d.tailBoundedLabels.H → ℤ) → ℝ,
      IsLeast (d.moveData.cellValues d.tailScalingLimit.V d.tailBoundedLabels.H
        d.tailBoundedLabels.Y v)
        (d.moveData.prob / #d.tailBoundedLabels.Y *
          d.moveData.cellCost d.tailBoundedLabels.H d.tailBoundedLabels.Y (v : E (R * S)) f) := by
  let V := d.tailScalingLimit.V
  let H := d.tailBoundedLabels.H
  let Y := d.tailBoundedLabels.Y
  have hYne : Y.Nonempty := d.tailBoundedLabels.Y_nonempty
  -- Step 1: Choose a linear minimizer (L, F) by solving on a basis of V.
  let b := Module.finBasis ℝ V
  have hex_basis (t) : ∃ l : E (R * S), ∃ f : (H → ℤ) → ℝ,
      V.orthogonalProjectionOnto l = b t ∧
      (∀ φ, FiniteCells.gradPair d.moveData H Y l f φ = 0) ∧
      FiniteCells.drift d.moveData H Y l f ∈ V := by
    obtain ⟨l, f, hl, hval⟩ := (hC.formula (b t)).1
    have hleast : IsLeast (d.moveData.cellValues V H Y (V.orthogonalProjectionOnto l))
        (d.moveData.prob / #Y * d.moveData.cellCost H Y l f) := by
      rw [hl, ← hval]; exact hC.formula (b t)
    obtain ⟨hgrad, hdrift⟩ := (FiniteCells.isLeast_cellValues_iff hYne V).1 hleast
    exact ⟨l, f, hl, hgrad, hdrift⟩
  choose lB fB hlB hgradB hdriftB using hex_basis
  let L : V →ₗ[ℝ] E (R * S) :=
    { toFun := fun u => ∑ t, b.repr u t • lB t
      map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_smul, Finset.smul_sum] }
  let F : V → (H → ℤ) → ℝ := fun u y => ∑ t, b.repr u t * fB t y
  have hL_proj (u : V) : V.orthogonalProjectionOnto (L u) = u := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hlB]
    exact b.sum_repr u
  have hLF_grad (u : V) (φ : (H → ℤ) → ℝ) :
      FiniteCells.gradPair d.moveData H Y (L u) (F u) φ = 0 := by
    have hlin : FiniteCells.gradPair d.moveData H Y (L u) (F u) φ =
        ∑ t, b.repr u t * FiniteCells.gradPair d.moveData H Y (lB t) (fB t) φ := by
      unfold FiniteCells.gradPair FiniteCells.incr
      simp only [L, F, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, real_inner_smul_left,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hlin]
    exact Finset.sum_eq_zero fun t _ => by rw [hgradB t φ, mul_zero]
  have hLF_drift (u : V) : FiniteCells.drift d.moveData H Y (L u) (F u) ∈ V := by
    have hlin : FiniteCells.drift d.moveData H Y (L u) (F u) =
        ∑ t, b.repr u t • FiniteCells.drift d.moveData H Y (lB t) (fB t) := by
      unfold FiniteCells.drift FiniteCells.incr
      simp only [L, F, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, real_inner_smul_left,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_smul]
      refine Finset.sum_congr rfl fun t _ => by rw [smul_smul]; congr 1; ring
    rw [hlin]
    exact Submodule.sum_mem V fun t _ => V.smul_mem _ (hdriftB t)
  -- Step 2: Average over G = Perm (Fin r) × Perm (Fin s).
  let G := Equiv.Perm (Fin r) × Equiv.Perm (Fin s)
  let cG : ℝ := (Fintype.card G : ℝ)⁻¹
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let Lbar : V →ₗ[ℝ] E (R * S) :=
    { toFun := fun u => cG • ∑ g : G,
        permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm) (L (d.permBlockLI g.1 g.2 u))
      map_add' := fun u₁ u₂ => by simp [map_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a u => by
        simp [map_smul, ← Finset.smul_sum, smul_comm cG a] }
  let Fbar : V → (H → ℤ) → ℝ := fun u y =>
    cG * ∑ g : G, F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1 g.2 y)
  -- Each summand g minimizes cellValues at u, hence satisfies proj = u, gradPair = 0, drift ∈ V.
  have hterm (u : V) (g : G) :
      V.orthogonalProjectionOnto
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 u))) = u ∧
      (∀ φ, FiniteCells.gradPair d.moveData H Y
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 u)))
          (fun y => F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1 g.2 y)) φ = 0) ∧
      FiniteCells.drift d.moveData H Y
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 u)))
          (fun y => F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1 g.2 y)) ∈ V := by
    have hproj : V.orthogonalProjectionOnto
        (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
          (L (d.permBlockLI g.1 g.2 u))) = u := by
      rw [d.orthogonalProjectionOnto_permLI g.1.symm g.2.symm, hL_proj]
      exact (d.permBlockLI g.1 g.2).symm_apply_apply u
    have hmin_g : IsLeast (d.moveData.cellValues V H Y (d.permBlockLI g.1 g.2 u))
        (d.moveData.prob / #Y * d.moveData.cellCost H Y
          (L (d.permBlockLI g.1 g.2 u)) (F (d.permBlockLI g.1 g.2 u))) := by
      have := (FiniteCells.isLeast_cellValues_iff hYne V).2
        ⟨hLF_grad (d.permBlockLI g.1 g.2 u), hLF_drift (d.permBlockLI g.1 g.2 u)⟩
      rwa [hL_proj] at this
    have hmin_u : IsLeast (d.moveData.cellValues V H Y
          (V.orthogonalProjectionOnto
            (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
              (L (d.permBlockLI g.1 g.2 u)))))
        (d.moveData.prob / #Y * d.moveData.cellCost H Y
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 u)))
          (fun y => F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1 g.2 y))) := by
      rw [hproj]
      have hcost : d.moveData.cellCost H Y
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 u)))
          (fun y => F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1 g.2 y)) =
          d.moveData.cellCost H Y (L (d.permBlockLI g.1 g.2 u)) (F (d.permBlockLI g.1 g.2 u)) := by
        have h1 := d.cellCost_permLI g.1.symm g.2.symm
          (L (d.permBlockLI g.1 g.2 u)) (F (d.permBlockLI g.1 g.2 u))
        have hf : (fun y => F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1.symm.symm g.2.symm.symm y)) =
            (fun y => F (d.permBlockLI g.1 g.2 u) (d.permLabel g.1 g.2 y)) := by
          funext y; simp [Equiv.symm_symm]
        rw [hf] at h1
        exact h1
      rw [hcost, ← d.cellValues_permBlockLI g.1 g.2 u]
      exact hmin_g
    obtain ⟨h1, h2⟩ := (FiniteCells.isLeast_cellValues_iff hYne V).1 hmin_u
    exact ⟨hproj, h1, h2⟩
  -- Therefore (Lbar v, Fbar v) minimizes cellValues at v!
  have hLbar_proj : V.orthogonalProjectionOnto (Lbar v) = v := by
    simp only [Lbar, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
    simp_rw [(hterm v _).1]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hGpos.ne', one_smul]
  have hLbar_grad (φ : (H → ℤ) → ℝ) :
      FiniteCells.gradPair d.moveData H Y (Lbar v) (Fbar v) φ = 0 := by
    have hlin : FiniteCells.gradPair d.moveData H Y (Lbar v) (Fbar v) φ =
        cG * ∑ g : G, FiniteCells.gradPair d.moveData H Y
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 v)))
          (fun y => F (d.permBlockLI g.1 g.2 v) (d.permLabel g.1 g.2 y)) φ := by
      unfold FiniteCells.gradPair FiniteCells.incr
      simp only [Lbar, Fbar, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, sum_inner,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hlin, Finset.sum_eq_zero fun g _ => (hterm v g).2.1 φ, mul_zero]
  have hLbar_drift : FiniteCells.drift d.moveData H Y (Lbar v) (Fbar v) ∈ V := by
    have hlin : FiniteCells.drift d.moveData H Y (Lbar v) (Fbar v) =
        cG • ∑ g : G, FiniteCells.drift d.moveData H Y
          (permLI (extendPerm d.hrR g.1.symm) (extendPerm d.hsS g.2.symm)
            (L (d.permBlockLI g.1 g.2 v)))
          (fun y => F (d.permBlockLI g.1 g.2 v) (d.permLabel g.1 g.2 y)) := by
      unfold FiniteCells.drift FiniteCells.incr
      simp only [Lbar, Fbar, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, sum_inner,
        Finset.smul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ => by rw [smul_smul]; congr 1; ring
    rw [hlin]
    exact V.smul_mem _ (Submodule.sum_mem V fun g _ => (hterm v g).2.2)
  -- Step 3: Equivariance of Lbar forces Lbar v ∈ V, hence Lbar v = v!
  have hLbar_equiv (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) (u : V) :
      Lbar (d.permBlockLI e f u) =
        permLI (extendPerm d.hrR e) (extendPerm d.hsS f) (Lbar u) := by
    simp only [Lbar, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun g _ => (e.trans g.1, f.trans g.2))
      (fun _ _ => Finset.mem_univ _)
      (fun g₁ _ g₂ _ h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Equiv.ext fun x => by
          have := congrArg (fun p : Equiv.Perm (Fin r) => p (e.symm x)) h1
          simpa using this) (Equiv.ext fun x => by
          have := congrArg (fun p : Equiv.Perm (Fin s) => p (f.symm x)) h2
          simpa using this))
      (fun g _ => ⟨(e.symm.trans g.1, f.symm.trans g.2), Finset.mem_univ _,
        Prod.ext (by ext x; simp) (by ext x; simp)⟩)
      (fun g _ => ?_)
    have hblock : d.permBlockLI g.1 g.2 (d.permBlockLI e f u) =
        d.permBlockLI (e.trans g.1) (f.trans g.2) u := by
      apply Subtype.ext
      ext a
      obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
      simp only [permBlockLI_coe, permLI_apply_cell, extendPerm_symm]
      have he : extendPerm d.hrR e.symm (extendPerm d.hrR g.1.symm i) =
          extendPerm d.hrR (e.trans g.1).symm i := by
        by_cases hi : i.1 < r
        · simp [extendPerm, hi]
        · simp [extendPerm, hi]
      have hf : extendPerm d.hsS f.symm (extendPerm d.hsS g.2.symm j) =
          extendPerm d.hsS (f.trans g.2).symm j := by
        by_cases hj : j.1 < s
        · simp [extendPerm, hj]
        · simp [extendPerm, hj]
      rw [he, hf]
    rw [hblock]
    ext a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    simp only [permLI_apply_cell, extendPerm_symm, Equiv.symm_symm]
    have he : extendPerm d.hrR (e.trans g.1) (extendPerm d.hrR e.symm i) =
        extendPerm d.hrR g.1 i := by
      by_cases hi : i.1 < r
      · simp [extendPerm, hi]
      · simp [extendPerm, hi]
    have hf : extendPerm d.hsS (f.trans g.2) (extendPerm d.hsS f.symm j) =
        extendPerm d.hsS g.2 j := by
      by_cases hj : j.1 < s
      · simp [extendPerm, hj]
      · simp [extendPerm, hj]
    rw [he, hf]
  have hv_mem : (v : E (R * S)) ∈ blockZeroSubspace r R s S := d.tailScalingLimit_V_eq ▸ v.2
  have hsum_row_v : ∑ e : Equiv.Perm (Fin r), d.permBlockLI e 1 v = 0 := by
    apply Subtype.ext
    ext a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_zero, PiLp.zero_apply]
    simp only [permBlockLI_coe, permLI_apply_cell, extendPerm_symm, Equiv.Perm.one_def,
      Equiv.refl_symm, extendPerm_refl, Equiv.refl_apply]
    by_cases hi : i.1 < r
    · have h1 : ∑ e : Equiv.Perm (Fin r), (v : E (R * S)) (cellEquiv R S (extendPerm d.hrR e.symm i, j)) =
          ∑ e : Equiv.Perm (Fin r), (v : E (R * S)) (cellEquiv R S (Fin.castLE d.hrR (e.symm ⟨i.1, hi⟩), j)) :=
        Finset.sum_congr rfl fun e _ => by simp [extendPerm, hi]
      rw [h1, sum_perm_apply (fun i' : Fin r => (v : E (R * S)) (cellEquiv R S (Fin.castLE d.hrR i', j))) ⟨i.1, hi⟩]
      have hcol0 : ∑ i' : Fin r, (v : E (R * S)) (cellEquiv R S (Fin.castLE d.hrR i', j)) = 0 := by
        rw [← sum_fin_of_support d.hrR (fun i' => (v : E (R * S)) (cellEquiv R S (i', j)))
          (fun i' hi' => hv_mem.1 i' j (fun h => hi' h.1))]
        exact hv_mem.2.2 j
      rw [hcol0, mul_zero]
    · exact Finset.sum_eq_zero fun e _ => by
        rw [extendPerm_of_ge d.hrR e.symm (by omega)]
        exact hv_mem.1 i j (fun h => hi h.1)
  have hsum_col_v : ∑ f : Equiv.Perm (Fin s), d.permBlockLI 1 f v = 0 := by
    apply Subtype.ext
    ext a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_zero, PiLp.zero_apply]
    simp only [permBlockLI_coe, permLI_apply_cell, extendPerm_symm, Equiv.Perm.one_def,
      Equiv.refl_symm, extendPerm_refl, Equiv.refl_apply]
    by_cases hj : j.1 < s
    · have h1 : ∑ f : Equiv.Perm (Fin s), (v : E (R * S)) (cellEquiv R S (i, extendPerm d.hsS f.symm j)) =
          ∑ f : Equiv.Perm (Fin s), (v : E (R * S)) (cellEquiv R S (i, Fin.castLE d.hsS (f.symm ⟨j.1, hj⟩))) :=
        Finset.sum_congr rfl fun f _ => by simp [extendPerm, hj]
      rw [h1, sum_perm_apply (fun j' : Fin s => (v : E (R * S)) (cellEquiv R S (i, Fin.castLE d.hsS j'))) ⟨j.1, hj⟩]
      have hrow0 : ∑ j' : Fin s, (v : E (R * S)) (cellEquiv R S (i, Fin.castLE d.hsS j')) = 0 := by
        rw [← sum_fin_of_support d.hsS (fun j' => (v : E (R * S)) (cellEquiv R S (i, j')))
          (fun j' hj' => hv_mem.1 i j' (fun h => hj' h.2))]
        exact hv_mem.2.1 i
      rw [hrow0, mul_zero]
    · exact Finset.sum_eq_zero fun f _ => by
        rw [extendPerm_of_ge d.hsS f.symm (by omega)]
        exact hv_mem.1 i j (fun h => hj h.2)
  have hrow_avg : ∑ e : Equiv.Perm (Fin r), permLI (extendPerm d.hrR e) 1 (Lbar v) = 0 := by
    have h1 : ∑ e : Equiv.Perm (Fin r), permLI (extendPerm d.hrR e) 1 (Lbar v) =
        Lbar (∑ e : Equiv.Perm (Fin r), d.permBlockLI e 1 v) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hLbar_equiv e 1 v, extendPerm_one]
    rw [h1, hsum_row_v, map_zero]
  have hcol_avg : ∑ f : Equiv.Perm (Fin s), permLI 1 (extendPerm d.hsS f) (Lbar v) = 0 := by
    have h1 : ∑ f : Equiv.Perm (Fin s), permLI 1 (extendPerm d.hsS f) (Lbar v) =
        Lbar (∑ f : Equiv.Perm (Fin s), d.permBlockLI 1 f v) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hLbar_equiv 1 f v, extendPerm_one]
    rw [h1, hsum_col_v, map_zero]
  have hLbar_supp : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) →
      Lbar v (cellEquiv R S (i, j)) = 0 := by
    intro i j hij
    by_cases hi : i.1 < r
    · have hj : ¬(j.1 < s) := fun hj => hij ⟨hi, hj⟩
      have h0 := congrArg (fun x : E (R * S) => x (cellEquiv R S (i, j))) hcol_avg
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at h0
      simp only [permLI_apply_cell, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
        extendPerm_symm, extendPerm_of_ge d.hsS _ (by omega : s ≤ j.1), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    · have h0 := congrArg (fun x : E (R * S) => x (cellEquiv R S (i, j))) hrow_avg
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at h0
      simp only [permLI_apply_cell, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
        extendPerm_symm, extendPerm_of_ge d.hrR _ (by omega : r ≤ i.1), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hLbar_mem_V : Lbar v ∈ V := by
    suffices Lbar v ∈ blockZeroSubspace r R s S by rwa [← d.tailScalingLimit_V_eq] at this
    refine ⟨hLbar_supp, fun i => ?_, fun j => ?_⟩
    · rw [sum_fin_of_support d.hsS (fun j => Lbar v (cellEquiv R S (i, j)))
        (fun j hj => hLbar_supp i j (fun h => hj h.2))]
      let j₀ : Fin s := ⟨0, by have := d.hs; omega⟩
      have h0 := congrArg (fun x : E (R * S) => x (cellEquiv R S (i, Fin.castLE d.hsS j₀))) hcol_avg
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at h0
      simp only [permLI_apply_cell, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
        extendPerm_symm, extendPerm_castLE] at h0
      rw [sum_perm_apply (fun j' : Fin s => Lbar v (cellEquiv R S (i, Fin.castLE d.hsS j'))) j₀] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    · rw [sum_fin_of_support d.hrR (fun i => Lbar v (cellEquiv R S (i, j)))
        (fun i hi => hLbar_supp i j (fun h => hi h.1))]
      let i₀ : Fin r := ⟨0, by have := d.hr; omega⟩
      have h0 := congrArg (fun x : E (R * S) => x (cellEquiv R S (Fin.castLE d.hrR i₀, j))) hrow_avg
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at h0
      simp only [permLI_apply_cell, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
        extendPerm_symm, extendPerm_castLE] at h0
      rw [sum_perm_apply (fun i' : Fin r => Lbar v (cellEquiv R S (Fin.castLE d.hrR i', j))) i₀] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hLbar_eq : Lbar v = (v : E (R * S)) := by
    have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨Lbar v, hLbar_mem_V⟩ : V)
    exact congrArg Subtype.val (h1.symm.trans hLbar_proj)
  refine ⟨Fbar v, ?_⟩
  have hopt := (FiniteCells.isLeast_cellValues_iff hYne V).2 ⟨hLbar_grad, hLbar_drift⟩
  rw [hLbar_proj, hLbar_eq] at hopt
  exact hopt

end ThinMarginData

/-! ### Rectangle move frame on `tableMoveData` -/

theorem inner_toE_rectVec {R S : ℕ} (v : E (R * S)) (i₁ i₂ : Fin R) (j₁ j₂ : Fin S) :
    ⟪v, toE (rectVec i₁ i₂ j₁ j₂)⟫ =
      (v (cellEquiv R S (i₁, j₁)) - v (cellEquiv R S (i₂, j₁))) -
      (v (cellEquiv R S (i₁, j₂)) - v (cellEquiv R S (i₂, j₂))) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, toE_apply]
  rw [← (cellEquiv R S).sum_comp, Fintype.sum_prod_type]
  simp only [rectVec, vecOfTable_apply, FiberMix.Rect.rect, FiberMix.Rect.ind,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, mul_sub, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- For any function `f` on `Fin R × Fin R × Fin S × Fin S` that vanishes on diagonals and is
symmetric under swapping `i₁ ↔ i₂` or `j₁ ↔ j₂`, summing over `tableMoveData.moves` equals `1/4`
of the full four-fold sum. -/
theorem sum_tableMoves_eq_quarter {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    (F : (Fin (R * S) → ℤ) → ℝ) (hneg : ∀ g, F (-g) = F g) (hzero : F 0 = 0) :
    ∑ g ∈ (tableMoveData R S hR hS).moves, F g =
      (1 / 4 : ℝ) * ∑ i₁ : Fin R, ∑ i₂ : Fin R, ∑ j₁ : Fin S, ∑ j₂ : Fin S,
        F (rectVec i₁ i₂ j₁ j₂) := by
  have : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.2 hR
  have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
  classical
  have hmoves : ∑ g ∈ (tableMoveData R S hR hS).moves, F g =
      ∑ p ∈ (univ : Finset (Fin R × Fin R)).filter (fun p => p.1 < p.2),
        ∑ q ∈ (univ : Finset (Fin S × Fin S)).filter (fun q => q.1 < q.2),
          F (rectVec p.1 p.2 q.1 q.2) := by
    change ∑ g ∈ (FiberMix.Rect.rectSet (Fin R) (Fin S)).image vecOfTable, F g = _
    rw [Finset.sum_image (fun x _ y _ h => vecOfTable_injective R S h)]
    rw [FiberMix.Rect.rectSet, Finset.sum_image (fun x hx y hy h => FiberMix.rect_injOn_quads hx hy h)]
    have hquad : FiberMix.Rect.quads (Fin R) (Fin S) =
        ((univ : Finset (Fin R × Fin R)).filter (fun p => p.1 < p.2)) ×ˢ
        ((univ : Finset (Fin S × Fin S)).filter (fun q => q.1 < q.2)) := by
      ext ⟨p, q⟩; simp [FiberMix.Rect.quads]
    rw [hquad, Finset.sum_product]
    rfl
  rw [hmoves]
  have hpair {α : Type} [Fintype α] [LinearOrder α] (h : α → α → ℝ)
      (hdiag : ∀ a, h a a = 0) (hsym : ∀ a b, h b a = h a b) :
      ∑ a : α, ∑ b : α, h a b =
        2 * ∑ p ∈ (univ : Finset (α × α)).filter (fun p => p.1 < p.2), h p.1 p.2 := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not univ (fun p : α × α => p.1 < p.2)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun p : α × α => ¬(p.1 < p.2))
      (fun p : α × α => p.2 < p.1)]
    have hdiag_sum : ∑ p ∈ (univ.filter fun p : α × α => ¬(p.1 < p.2)).filter
        (fun p : α × α => ¬(p.2 < p.1)), h p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp only [mem_filter, Finset.mem_univ, true_and] at hp
        have heq : p.1 = p.2 := le_antisymm (not_lt.1 hp.2) (not_lt.1 hp.1)
        rw [heq, hdiag]
    have hgt : ∑ p ∈ (univ.filter fun p : α × α => ¬(p.1 < p.2)).filter
        (fun p : α × α => p.2 < p.1), h p.1 p.2 =
        ∑ p ∈ univ.filter (fun p : α × α => p.1 < p.2), h p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p₁ _ p₂ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · intro p hp
        simp only [mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), mem_filter.2 ⟨mem_filter.2 ⟨Finset.mem_univ _, not_lt.2 hp.le⟩, hp⟩, rfl⟩
      · intro p _; exact hsym p.2 p.1
    rw [hdiag_sum, add_zero, hgt, two_mul]
  have hrect_diag_r (i : Fin R) (j₁ j₂ : Fin S) : rectVec i i j₁ j₂ = 0 := by
    funext a
    obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
    simp [rectVec, FiberMix.Rect.rect]
  have hrect_diag_c (i₁ i₂ : Fin R) (j : Fin S) : rectVec i₁ i₂ j j = 0 := by
    funext a
    obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
    simp [rectVec, FiberMix.Rect.rect]
  have hinner (i₁ i₂ : Fin R) :
      ∑ j₁ : Fin S, ∑ j₂ : Fin S, F (rectVec i₁ i₂ j₁ j₂) =
        2 * ∑ q ∈ (univ : Finset (Fin S × Fin S)).filter (fun q => q.1 < q.2),
          F (rectVec i₁ i₂ q.1 q.2) :=
    hpair (α := Fin S) (fun j₁ j₂ => F (rectVec i₁ i₂ j₁ j₂))
      (fun j => by rw [hrect_diag_c, hzero])
      (fun j₁ j₂ => by rw [rectVec_swap_cols, hneg])
  simp_rw [hinner, ← Finset.mul_sum]
  have houter := hpair (α := Fin R)
    (fun i₁ i₂ => ∑ q ∈ (univ : Finset (Fin S × Fin S)).filter (fun q => q.1 < q.2),
      F (rectVec i₁ i₂ q.1 q.2))
    (fun i => Finset.sum_eq_zero fun q _ => by rw [hrect_diag_r, hzero])
    (fun i₁ i₂ => Finset.sum_congr rfl fun q _ => by rw [rectVec_swap_rows, hneg])
  rw [houter]
  ring

/-- The weighted sum of rectangle moves on a zero-row-sum, zero-column-sum matrix equals `R * S`
times the matrix itself. This supplies the membership premise of `loopFormula` even when there are
sublinearly diverging margins. -/
theorem tableMoves_frame_sum {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S) (v : E (R * S))
    (hrow : ∀ i : Fin R, ∑ j : Fin S, v (cellEquiv R S (i, j)) = 0)
    (hcol : ∀ j : Fin S, ∑ i : Fin R, v (cellEquiv R S (i, j)) = 0) :
    ∑ g ∈ (tableMoveData R S hR hS).moves, ⟪v, toE g⟫ • toE g =
      ((R : ℝ) * S) • v := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hquarter := sum_tableMoves_eq_quarter hR hS
    (fun g => ⟪v, toE g⟫ * toE g (cellEquiv R S (i, j)))
    (fun g => by
      have hneg : toE (-g) = -toE g := by ext u; simp [toE]
      rw [hneg, inner_neg_right, PiLp.neg_apply]; ring)
    (by simp [toE])
  rw [hquarter]
  let A : Fin R → Fin S → ℝ := fun u w => v (cellEquiv R S (u, w))
  have hterm (i₁ i₂ : Fin R) (j₁ j₂ : Fin S) :
      ⟪v, toE (rectVec i₁ i₂ j₁ j₂)⟫ * toE (rectVec i₁ i₂ j₁ j₂) (cellEquiv R S (i, j)) =
      ((A i₁ j₁ - A i₂ j₁) - (A i₁ j₂ - A i₂ j₂)) *
        ((if (i, j) = (i₁, j₁) then (1 : ℝ) else 0) +
         (if (i, j) = (i₂, j₂) then (1 : ℝ) else 0) -
         (if (i, j) = (i₁, j₂) then (1 : ℝ) else 0) -
         (if (i, j) = (i₂, j₁) then (1 : ℝ) else 0)) := by
    rw [inner_toE_rectVec]
    simp only [A, toE_apply, rectVec, vecOfTable_apply, FiberMix.Rect.rect, FiberMix.Rect.ind,
      Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Prod.mk.injEq]
    congr 1
    have hmul (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : ℝ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul]
    ring
  simp_rw [hterm]
  have h4 :
      (∑ i₁ : Fin R, ∑ i₂ : Fin R, ∑ j₁ : Fin S, ∑ j₂ : Fin S,
        ((A i₁ j₁ - A i₂ j₁) - (A i₁ j₂ - A i₂ j₂)) *
          ((if (i, j) = (i₁, j₁) then (1 : ℝ) else 0) +
           (if (i, j) = (i₂, j₂) then (1 : ℝ) else 0) -
           (if (i, j) = (i₁, j₂) then (1 : ℝ) else 0) -
           (if (i, j) = (i₂, j₁) then (1 : ℝ) else 0))) =
      4 * ∑ i₂ : Fin R, ∑ j₂ : Fin S, (A i j - A i₂ j - (A i j₂ - A i₂ j₂)) := by
    simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero, Prod.mk.injEq, ite_and,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : (∑ i₁ : Fin R, ∑ i₂ : Fin R, ∑ j₁ : Fin S, ∑ j₂ : Fin S,
        if i = i₁ then if j = j₁ then ((A i₁ j₁ - A i₂ j₁) - (A i₁ j₂ - A i₂ j₂)) else 0 else 0) =
        ∑ i₂ : Fin R, ∑ j₂ : Fin S, (A i j - A i₂ j - (A i j₂ - A i₂ j₂)) := by
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    have s2 : (∑ i₁ : Fin R, ∑ i₂ : Fin R, ∑ j₁ : Fin S, ∑ j₂ : Fin S,
        if i = i₂ then if j = j₂ then ((A i₁ j₁ - A i₂ j₁) - (A i₁ j₂ - A i₂ j₂)) else 0 else 0) =
        ∑ i₁ : Fin R, ∑ j₁ : Fin S, (A i j - A i₁ j - (A i j₁ - A i₁ j₁)) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.ite_sum_zero]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => by ring
    have s3 : (∑ i₁ : Fin R, ∑ i₂ : Fin R, ∑ j₁ : Fin S, ∑ j₂ : Fin S,
        if i = i₁ then if j = j₂ then ((A i₁ j₁ - A i₂ j₁) - (A i₁ j₂ - A i₂ j₂)) else 0 else 0) =
        -(∑ i₂ : Fin R, ∑ j₁ : Fin S, (A i j - A i₂ j - (A i j₁ - A i₂ j₁))) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.ite_sum_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j₁ _ => by ring
    have s4 : (∑ i₁ : Fin R, ∑ i₂ : Fin R, ∑ j₁ : Fin S, ∑ j₂ : Fin S,
        if i = i₂ then if j = j₁ then ((A i₁ j₁ - A i₂ j₁) - (A i₁ j₂ - A i₂ j₂)) else 0 else 0) =
        -(∑ i₁ : Fin R, ∑ j₂ : Fin S, (A i j - A i₁ j - (A i j₂ - A i₁ j₂))) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.ite_sum_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    rw [s1, s2, s3, s4]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [h4]
  have hrect : ∑ i₂ : Fin R, ∑ j₂ : Fin S, (A i j - A i₂ j - (A i j₂ - A i₂ j₂)) =
      (R : ℝ) * S * A i j := by
    have hrowA (u : Fin R) : ∑ w : Fin S, A u w = 0 := hrow u
    have hcolA (w : Fin S) : ∑ u : Fin R, A u w = 0 := hcol w
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hrowA, hcolA, sub_zero, ← Finset.mul_sum]
    ring
  rw [hrect]
  ring

/-- Sum of squared pairings over `tableMoveData.moves` on zero-margin matrices. -/
theorem tableMoves_sum_sq {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S) (v : E (R * S))
    (hrow : ∀ i : Fin R, ∑ j : Fin S, v (cellEquiv R S (i, j)) = 0)
    (hcol : ∀ j : Fin S, ∑ i : Fin R, v (cellEquiv R S (i, j)) = 0) :
    ∑ g ∈ (tableMoveData R S hR hS).moves, ⟪v, toE g⟫ ^ 2 =
      ((R : ℝ) * S) * ‖v‖ ^ 2 := by
  have h := congrArg (fun w => ⟪v, w⟫) (tableMoves_frame_sum hR hS v hrow hcol)
  rw [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hlhs : ∑ g ∈ (tableMoveData R S hR hS).moves, ⟪v, ⟪v, toE g⟫ • toE g⟫ =
      ∑ g ∈ (tableMoveData R S hR hS).moves, ⟪v, toE g⟫ ^ 2 :=
    Finset.sum_congr rfl fun g _ => by rw [real_inner_smul_right, sq]
  rw [← hlhs, h]

end ReflectedFiber.ThinMargins
