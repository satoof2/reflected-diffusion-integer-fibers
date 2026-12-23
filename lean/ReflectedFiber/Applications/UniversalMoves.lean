import ReflectedFiber.Reuse.FiberGeometry
import ReflectedFiber.Applications.WidthObstructions.Graver

/-!
# One finite move list for every right hand side

Chapter 20 of the paper, `paper/geometry.tex`, "A universal connecting list". The Graver moves of a
fixed integer matrix, one from each sign pair, connect every fiber. The list depends on the matrix
only and connectivity is a conclusion.

The Graver set and its conformal decomposition come from FiberMix (commit `570a7f57`), through
`ReflectedFiber.Reuse.FiberGeometry`. The `MoveData` built from it is
`WidthObstructions.universalMoves`.

* `exists_graver_list`, `prefix_mem`: a displacement inside a fiber is a sum of Graver moves, and
  in every order the partial sums stay in the fiber and in the coordinate box of the endpoints.
* `exists_universal_list`: the connecting list, for every matrix. The path is spelled out.
* `exists_moveData`, `exists_moveData_iff`, `subsingleton_fiber`: the same for `MoveData`, which
  requires a nonempty list. If the kernel is zero there is no move and a fiber has at most one point.
* `smallest_pair`: `(g⁻, g⁺)` is the smallest nonnegative pair with displacement `g`.
-/

namespace ReflectedFiber.UniversalMoves

open FiberMix (graver Conformal conformal_iff_box l1)
open WidthObstructions (universalMoves universalMoves_preconnected)

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}

/-! ### Conformal lists -/

/-- A kernel vector `w` is a sum of at most `‖w‖₁` Graver moves conformal to `w`. -/
theorem exists_graver_list (A : Matrix (Fin m) (Fin n) ℤ) {w : Fin n → ℤ}
    (hw : A.mulVec w = 0) :
    ∃ l : List (Fin n → ℤ), (∀ g ∈ l, g ∈ graver A ∧ Conformal g w) ∧ l.sum = w ∧
      l.length ≤ l1 w := by
  induction h : l1 w using Nat.strong_induction_on generalizing w with
  | _ k ih =>
  by_cases h0 : w = 0
  · exact ⟨[], by simp, by simp [h0], by simp⟩
  obtain ⟨g, hg, hgw⟩ := FiberMix.exists_graver_conformal h0 hw
  obtain ⟨hg0, hgA⟩ := FiberMix.graver_kernel hg
  have hlt : l1 (w - g) < k := h ▸ FiberMix.l1_sub_lt hgw hg0
  obtain ⟨l, hl, hs, hk⟩ := ih _ hlt (by rw [Matrix.mulVec_sub, hw, hgA, sub_zero]) rfl
  refine ⟨g :: l, ?_, by simp [hs], by simp only [List.length_cons]; omega⟩
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact ⟨hg, hgw⟩
  · exact ⟨(hl v hv).1, (hl v hv).2.trans hgw.sub⟩

/-- Partial sums of a conformal list are conformal to the total. -/
theorem conformal_prefix {w : Fin n → ℤ} {p q : List (Fin n → ℤ)}
    (hl : ∀ g ∈ p ++ q, Conformal g w) (hs : (p ++ q).sum = w) : Conformal p.sum w := by
  rw [conformal_iff_box]
  intro i
  have hsum (l : List (Fin n → ℤ)) : l.sum i = (l.map (· i)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hneg (l : List ℤ) (h : ∀ a ∈ l, a ≤ 0) : l.sum ≤ 0 := by
    simpa using l.sum_le_length_nsmul 0 h
  have hi : p.sum i + q.sum i = w i := by rw [← hs, List.sum_append, Pi.add_apply]
  have hp g (hg : g ∈ p) := conformal_iff_box.1 (hl g (List.mem_append_left _ hg)) i
  have hq g (hg : g ∈ q) := conformal_iff_box.1 (hl g (List.mem_append_right _ hg)) i
  constructor
  · intro h
    have h1 : 0 ≤ p.sum i := by
      rw [hsum]; exact List.sum_nonneg (by simpa using fun g hg => ((hp g hg).1 h).1)
    have h2 : 0 ≤ q.sum i := by
      rw [hsum]; exact List.sum_nonneg (by simpa using fun g hg => ((hq g hg).1 h).1)
    omega
  · intro h
    have h1 : p.sum i ≤ 0 := by
      rw [hsum]; exact hneg _ (by simpa using fun g hg => ((hp g hg).2 h).2)
    have h2 : q.sum i ≤ 0 := by
      rw [hsum]; exact hneg _ (by simpa using fun g hg => ((hq g hg).2 h).2)
    omega

/-- Take the moves of a conformal list in any order `l'`. Every partial sum added to `x` is
nonnegative, satisfies the equations and lies in the coordinate box of `x` and `y`. -/
theorem prefix_mem {b : Fin m → ℤ} {x y : Fin n → ℤ} (hx : 0 ≤ x) (hxb : A.mulVec x = b)
    (hy : 0 ≤ y) {l l' : List (Fin n → ℤ)}
    (hl : ∀ g ∈ l, g ∈ graver A ∧ Conformal g (y - x)) (hs : l.sum = y - x) (hp : l'.Perm l)
    (i : ℕ) :
    0 ≤ x + (l'.take i).sum ∧ A.mulVec (x + (l'.take i).sum) = b ∧
      x ⊓ y ≤ x + (l'.take i).sum ∧ x + (l'.take i).sum ≤ x ⊔ y := by
  have hc : Conformal (l'.take i).sum (y - x) :=
    conformal_prefix (q := l'.drop i)
      (fun g hg => (hl g (hp.mem_iff.1 (by simpa using hg))).2)
      (by rw [List.take_append_drop, hp.sum_eq, hs])
  have hker (p : List (Fin n → ℤ)) (h : ∀ g ∈ p, A.mulVec g = 0) : A.mulVec p.sum = 0 := by
    induction p with
    | nil => simp
    | cons a p ih =>
      rw [List.sum_cons, Matrix.mulVec_add, h a (by simp), ih fun g hg => h g (by simp [hg]),
        add_zero]
  refine ⟨FiberMix.add_nonneg_of_conformal hx hy hc, ?_, fun j => ?_, fun j => ?_⟩
  · rw [Matrix.mulVec_add, hxb, hker, add_zero]
    exact fun g hg => (FiberMix.graver_kernel (hl g (hp.mem_iff.1 (List.mem_of_mem_take hg))).1).2
  all_goals
    have h := conformal_iff_box.1 hc j
    simp only [Pi.sub_apply] at h
    simp only [Pi.inf_apply, Pi.sup_apply, Pi.add_apply]
    omega

/-! ### The universal list -/

/-- **A universal connecting list.** For every integer matrix `A` there is a finite list `G` of
nonzero kernel vectors, one from each sign pair, which connects the fiber of every right hand side
`b`: any two points `x, y` of it are joined by at most `‖y - x‖₁` signed steps from `G`, through
points of the same fiber in the coordinate box of `x` and `y`. -/
theorem exists_universal_list (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ G : Finset (Fin n → ℤ), (∀ g ∈ G, g ≠ 0 ∧ A.mulVec g = 0 ∧ -g ∉ G) ∧
      ∀ (b : Fin m → ℤ) (x y : Fin n → ℤ), 0 ≤ x → A.mulVec x = b → 0 ≤ y → A.mulVec y = b →
        ∃ (k : ℕ) (z : ℕ → Fin n → ℤ), k ≤ ∑ i, (y i - x i).natAbs ∧ z 0 = x ∧ z k = y ∧
          (∀ i, 0 ≤ z i ∧ A.mulVec (z i) = b ∧ x ⊓ y ≤ z i ∧ z i ≤ x ⊔ y) ∧
          ∀ i < k, z (i + 1) - z i ∈ G ∨ z i - z (i + 1) ∈ G := by
  classical
  refine ⟨(graver A).filter fun g => 0 < toLex g, fun g hg => ?_, fun b x y hx hxb hy hyb => ?_⟩
  · obtain ⟨hg, hpos⟩ := Finset.mem_filter.1 hg
    refine ⟨(FiberMix.graver_kernel hg).1, (FiberMix.graver_kernel hg).2, fun hn => ?_⟩
    have h2 := (Finset.mem_filter.1 hn).2
    rw [toLex_neg] at h2
    exact lt_asymm hpos (neg_pos.1 h2)
  · obtain ⟨l, hl, hs, hk⟩ := exists_graver_list A (w := y - x)
      (by rw [Matrix.mulVec_sub, hxb, hyb, sub_self])
    refine ⟨l.length, fun i => x + (l.take i).sum, hk, by simp, by simp [hs],
      prefix_mem hx hxb hy hl hs (List.Perm.refl l), fun i hi => ?_⟩
    have hg := (hl _ (List.getElem_mem hi)).1
    have hstep : x + (l.take (i + 1)).sum - (x + (l.take i).sum) = l[i] := by
      rw [List.sum_take_succ _ _ hi]; abel
    have hstep' : x + (l.take i).sum - (x + (l.take (i + 1)).sum) = -l[i] := by
      rw [← hstep]; abel
    simp only [hstep, hstep', Finset.mem_filter]
    have hne : toLex l[i] ≠ 0 := fun e => (FiberMix.graver_kernel hg).1 (toLex.injective e)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨FiberMix.neg_mem_graver hg, by rw [toLex_neg]; exact neg_pos.2 h⟩
    · exact Or.inl ⟨hg, h⟩

/-- If `A` has a nonzero integer kernel vector, a fixed `MoveData` with matrix `A` connects every
fiber. No finiteness of the fibers is needed. -/
theorem exists_moveData (h : ∃ w, w ≠ 0 ∧ A.mulVec w = 0) :
    ∃ D : MoveData m n, D.A = A ∧ ∀ b, (D.fiberGraph b).Preconnected :=
  ⟨universalMoves A h, rfl, universalMoves_preconnected A h⟩

/-- `MoveData` requires a move, so the hypothesis of `exists_moveData` is necessary. -/
theorem exists_moveData_iff :
    (∃ D : MoveData m n, D.A = A ∧ ∀ b, (D.fiberGraph b).Preconnected) ↔
      ∃ w, w ≠ 0 ∧ A.mulVec w = 0 := by
  refine ⟨?_, exists_moveData⟩
  rintro ⟨D, rfl, -⟩
  obtain ⟨g, hg⟩ := D.moves_nonempty
  exact ⟨g, D.ne_zero g hg, D.mulVec_eq_zero g hg⟩

/-- If the integer kernel is zero, every fiber has at most one point. -/
theorem subsingleton_fiber (h : ¬ ∃ w, w ≠ 0 ∧ A.mulVec w = 0) (b : Fin m → ℤ) :
    {x : Fin n → ℤ | 0 ≤ x ∧ A.mulVec x = b}.Subsingleton := fun x hx y hy => by
  by_contra hne
  exact h ⟨x - y, sub_ne_zero.2 hne, by rw [Matrix.mulVec_sub, hx.2, hy.2, sub_self]⟩

/-! ### Positive and negative parts -/

/-- For a kernel vector `g`, the parts `g⁻` and `g⁺` lie in one fiber and differ by `g`. Every
nonnegative pair with displacement `g` is a translate of `(g⁻, g⁺)` by a nonnegative vector. -/
theorem smallest_pair {g : Fin n → ℤ} (hg : A.mulVec g = 0) :
    0 ≤ FiberMix.negPart g ∧ 0 ≤ FiberMix.posPart g ∧
      A.mulVec (FiberMix.posPart g) = A.mulVec (FiberMix.negPart g) ∧
      FiberMix.posPart g - FiberMix.negPart g = g ∧
      ∀ x, 0 ≤ x → 0 ≤ x + g →
        ∃ v, 0 ≤ v ∧ x = FiberMix.negPart g + v ∧ x + g = FiberMix.posPart g + v := by
  refine ⟨fun i => le_max_right _ _, fun i => le_max_right _ _, FiberMix.mulVec_posPart_eq hg,
    FiberMix.posPart_sub_negPart g, fun x hx hxg => ⟨x - FiberMix.negPart g, ?_, by abel, ?_⟩⟩
  · exact sub_nonneg.2 ((FiberMix.negPart_le_iff hx).2 hxg)
  · nth_rw 1 [← FiberMix.posPart_sub_negPart g]
    abel

end ReflectedFiber.UniversalMoves
