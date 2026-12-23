module

public import ReflectedFiber.Applications.FiniteCells.UnitMargins
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The number of unit-margin labels

`length_labels` is the count of `paper/computation.tex`,
`|Y| = ∑_l C(b, l)² l! (M N)^(b - l)`, for all `M`, `N` and `b`. Here `l` is the number of units in
the intersection of the extra rows and columns.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.FiniteCells

variable {M N b : ℕ}

/-- The locations as functions: `inl` is a free index, `inr` an extra one. -/
def Matched (r : Fin b → Fin N ⊕ Fin b) (c : Fin b → Fin M ⊕ Fin b) : Prop :=
  ∀ i j, r i = Sum.inr j ↔ c j = Sum.inr i

instance (r : Fin b → Fin N ⊕ Fin b) (c : Fin b → Fin M ⊕ Fin b) : Decidable (Matched r c) :=
  inferInstanceAs (Decidable (∀ _ _, _ ↔ _))

/-- The extra rows whose unit lies in an extra column. -/
def innerRows (r : Fin b → Fin N ⊕ Fin b) : Finset (Fin b) := univ.filter fun i => (r i).isRight

/-- No two extra rows use the same extra column. -/
def InnerInj (r : Fin b → Fin N ⊕ Fin b) : Prop := ∀ i i' j, r i = Sum.inr j → r i' = Sum.inr j →
  i = i'

instance (r : Fin b → Fin N ⊕ Fin b) : Decidable (InnerInj r) :=
  inferInstanceAs (Decidable (∀ _ _ _, _ → _ → _))

theorem mem_innerRows {r : Fin b → Fin N ⊕ Fin b} {i : Fin b} :
    i ∈ innerRows r ↔ ∃ j, r i = Sum.inr j := by
  simp [innerRows, Sum.isRight_iff]

/-- The columns are determined at the matched places and free elsewhere. -/
theorem card_matched (r : Fin b → Fin N ⊕ Fin b) :
    #(univ.filter fun c : Fin b → Fin M ⊕ Fin b => Matched r c) =
      if InnerInj r then M ^ (b - #(innerRows r)) else 0 := by
  classical
  split_ifs with h
  · let A (j : Fin b) : Finset (Fin M ⊕ Fin b) :=
      univ.filter fun x => ∀ i, r i = Sum.inr j ↔ x = Sum.inr i
    have h1 : (univ.filter fun c : Fin b → Fin M ⊕ Fin b => Matched r c) =
        Fintype.piFinset A := by
      ext c
      rw [mem_filter, Fintype.mem_piFinset]
      simp only [mem_filter, mem_univ, true_and, A, Matched]
      exact forall_comm
    let T : Finset (Fin b) := univ.filter fun j => ∃ i, r i = Sum.inr j
    have h2 (j : Fin b) : #(A j) = if j ∈ T then 1 else M := by
      split_ifs with hj
      · obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
        refine card_eq_one.2 ⟨Sum.inr i, ?_⟩
        ext x
        simp only [A, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · exact fun hx => (hx i).1 hi
        · rintro rfl i'
          rw [Sum.inr.injEq]
          exact ⟨fun hi' => h i i' j hi hi', fun e => e ▸ hi⟩
      · have hj' : ∀ i, r i ≠ Sum.inr j := fun i hi => hj (mem_filter.2 ⟨mem_univ _, i, hi⟩)
        have : A j = univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext x
          simp only [A, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
            hj', false_iff]
          rcases x with x | x
          · simp
          · simp only [Sum.inr.injEq, reduceCtorEq, exists_false, iff_false, not_forall, not_not]
            exact ⟨x, rfl⟩
        rw [this, card_map, card_univ, Fintype.card_fin]
    have h3 : #T = #(innerRows r) := by
      symm
      refine card_bij (fun i hi => (mem_innerRows.1 hi).choose) (fun i hi => ?_)
        (fun i hi i' hi' e => ?_) fun j hj => ?_
      · exact mem_filter.2 ⟨mem_univ _, i, (mem_innerRows.1 hi).choose_spec⟩
      · exact h i i' _ (mem_innerRows.1 hi).choose_spec
          (e ▸ (mem_innerRows.1 hi').choose_spec)
      · obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
        have hi' := mem_innerRows.2 ⟨j, hi⟩
        exact ⟨i, hi', Sum.inr.inj ((mem_innerRows.1 hi').choose_spec.symm.trans hi)⟩
    rw [h1, Fintype.card_piFinset, prod_congr rfl fun j _ => h2 j, prod_ite, prod_const_one,
      one_mul, prod_const, ← h3]
    congr 1
    rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ hc => h fun i i' j hi hi' => ?_)
    exact Sum.inr.inj (((hc i j).1 hi).symm.trans ((hc i' j).1 hi'))

/-- The rows with a given set of matched places. -/
theorem card_innerRows (I : Finset (Fin b)) :
    #(univ.filter fun r : Fin b → Fin N ⊕ Fin b => innerRows r = I ∧ InnerInj r) =
      b.descFactorial #I * N ^ (b - #I) := by
  classical
  let g (p : (I ↪ Fin b) × ({i // i ∉ I} → Fin N)) (i : Fin b) : Fin N ⊕ Fin b :=
    if h : i ∈ I then Sum.inr (p.1 ⟨i, h⟩) else Sum.inl (p.2 ⟨i, h⟩)
  have h1 (p) (i : Fin b) (h : i ∈ I) : g p i = Sum.inr (p.1 ⟨i, h⟩) := dite_eq_left h
  have h2 (p) (i : Fin b) (h : i ∉ I) : g p i = Sum.inl (p.2 ⟨i, h⟩) := dite_eq_right h
  have hg : Function.Injective g := by
    intro p p' e
    refine Prod.ext (Function.Embedding.ext fun i => ?_) (funext fun i => ?_)
    · have := congrFun e i
      rw [h1 _ _ i.2, h1 _ _ i.2] at this
      exact Sum.inr.inj this
    · have := congrFun e i
      rw [h2 _ _ i.2, h2 _ _ i.2] at this
      exact Sum.inl.inj this
  have h3 : (univ.filter fun r : Fin b → Fin N ⊕ Fin b => innerRows r = I ∧ InnerInj r) =
      univ.map ⟨g, hg⟩ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨rfl, hr⟩
      have hl (i : {i // i ∉ innerRows r}) : ∃ x, r i = Sum.inl x := by
        rcases hx : r i with x | x
        · exact ⟨x, rfl⟩
        · exact absurd (mem_innerRows.2 ⟨x, hx⟩) i.2
      have hrr (i : innerRows r) : ∃ x, r i = Sum.inr x := mem_innerRows.1 i.2
      choose x hx using hrr
      choose y hy using hl
      refine ⟨(⟨x, fun i i' e => Subtype.ext (hr _ _ _ (hx i) (e ▸ hx i'))⟩, y), funext fun i => ?_⟩
      by_cases h : i ∈ innerRows r
      · rw [h1 _ i h]; exact (hx ⟨i, h⟩).symm
      · rw [h2 _ i h]; exact (hy ⟨i, h⟩).symm
    · rintro ⟨p, rfl⟩
      constructor
      · ext i
        rw [mem_innerRows]
        by_cases h : i ∈ I
        · simp [h1 p i h, h]
        · simp [h2 p i h, h]
      · intro i i' j hi hi'
        by_cases h : i ∈ I
        · by_cases h' : i' ∈ I
          · rw [h1 p i h] at hi
            rw [h1 p i' h'] at hi'
            exact congrArg Subtype.val (p.1.injective (Sum.inr.inj (hi.trans hi'.symm)))
          · rw [h2 p i' h'] at hi'
            cases hi'
        · rw [h2 p i h] at hi
          cases hi
  rw [h3, card_map, card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

theorem card_matched_pairs :
    #(univ.filter fun q : (Fin b → Fin N ⊕ Fin b) × (Fin b → Fin M ⊕ Fin b) => Matched q.1 q.2) =
      ∑ l ∈ range (b + 1), b.choose l ^ 2 * l.factorial * (M * N) ^ (b - l) := by
  classical
  rw [card_filter, ← univ_product_univ, sum_product]
  simp only [← card_filter, card_matched]
  rw [← sum_fiberwise univ innerRows]
  have h1 (I : Finset (Fin b)) :
      ∑ r : Fin b → Fin N ⊕ Fin b with innerRows r = I,
        (if InnerInj r then M ^ (b - #(innerRows r)) else 0) =
          b.descFactorial #I * (M * N) ^ (b - #I) := by
    rw [← sum_filter, filter_filter, sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2.1],
      sum_const, card_innerRows, smul_eq_mul, mul_pow]
    ring
  rw [sum_congr rfl fun I _ => h1 I, ← powerset_univ,
    sum_powerset_apply_card fun l => b.descFactorial l * (M * N) ^ (b - l)]
  rw [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun l _ => ?_
  rw [smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- The position of an index: the free ones come first. -/
def pos {K b : ℕ} (x : Fin K ⊕ Fin b) : ℕ := Sum.elim (fun i => i.1) (fun j => K + j.1) x

theorem pos_lt {K b : ℕ} (x : Fin K ⊕ Fin b) : pos x < K + b := by
  rcases x with x | x <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem pos_eq_iff {K b : ℕ} {x : Fin K ⊕ Fin b} {j : Fin b} : pos x = K + j ↔ x = Sum.inr j := by
  rcases x with x | x
  · have := x.2
    simp only [pos, Sum.elim_inl, reduceCtorEq, iff_false]
    omega
  · simp only [pos, Sum.elim_inr, Sum.inr.injEq, Fin.ext_iff]
    omega

theorem pos_injective {K b : ℕ} : Function.Injective (pos : Fin K ⊕ Fin b → ℕ) := by
  rintro (x | x) (y | y) h <;> have hx := x.2 <;> have hy := y.2 <;>
    simp only [pos, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
      Fin.ext_iff] at h ⊢ <;> omega

theorem exists_pos {K b k : ℕ} (h : k < K + b) : ∃ x : Fin K ⊕ Fin b, pos x = k := by
  by_cases hk : k < K
  · exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
  · exact ⟨Sum.inr ⟨k - K, by omega⟩, by simp only [pos, Sum.elim_inr]; omega⟩

theorem getD_ofFn (u : Fin b → ℕ) (i : Fin b) : (List.ofFn u).getD i 0 = u i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

theorem ofFn_mem {K : ℕ} (r : Fin b → Fin K ⊕ Fin b) :
    List.ofFn (fun i => pos (r i)) ∈ lists (List.range (K + b)) b := by
  refine mem_lists.2 ⟨List.length_ofFn, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact List.mem_range.2 (pos_lt _)

theorem exists_ofFn {K : ℕ} {l : List ℕ} (h : l ∈ lists (List.range (K + b)) b) :
    ∃ r : Fin b → Fin K ⊕ Fin b, List.ofFn (fun i => pos (r i)) = l := by
  choose r hr using fun i : Fin b => exists_pos (getD_lt h i.2)
  refine ⟨r, ext_getD (ofFn_mem r) h fun i hi => ?_⟩
  rw [getD_ofFn (fun i => pos (r i)) ⟨i, hi⟩, hr]

/-- **The number of labels** for `b` unit rows and `b` unit columns. -/
theorem length_labels (M N b : ℕ) : (labels M N b).length =
    ∑ l ∈ range (b + 1), b.choose l ^ 2 * l.factorial * (M * N) ^ (b - l) := by
  rw [labels, List.length_map, ← List.toFinset_card_of_nodup (nodup_places M N b),
    ← card_matched_pairs]
  symm
  refine card_nbij (fun q => (List.ofFn fun i => pos (q.1 i), List.ofFn fun i => pos (q.2 i)))
    (fun q hq => ?_) (fun q _ q' _ e => ?_) fun q hq => ?_
  · refine List.mem_toFinset.2 (mem_places.2 ⟨⟨ofFn_mem _, ofFn_mem _⟩, fun i hi j hj => ?_⟩)
    have h := (mem_filter.1 hq).2 ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only
    rw [getD_ofFn (fun i => pos (q.1 i)) ⟨i, hi⟩, getD_ofFn (fun i => pos (q.2 i)) ⟨j, hj⟩]
    exact pos_eq_iff.trans (h.trans pos_eq_iff.symm)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (funext fun i => pos_injective (congrFun (List.ofFn_injective e1) i))
      (funext fun i => pos_injective (congrFun (List.ofFn_injective e2) i))
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_places.1 (List.mem_toFinset.1 hq)
    obtain ⟨r, hr⟩ := exists_ofFn h1
    obtain ⟨c, hc⟩ := exists_ofFn h2
    refine ⟨(r, c), mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩, Prod.ext hr hc⟩
    have h := h3 i i.2 j j.2
    rw [← hr, ← hc, getD_ofFn (fun i => pos (r i)) i, getD_ofFn (fun i => pos (c i)) j] at h
    exact pos_eq_iff.symm.trans (h.trans pos_eq_iff)

/-- One unit margin on each side: the central label and `M N` others. -/
theorem length_labels_one (M N : ℕ) : (labels M N 1).length = M * N + 1 := by
  rw [length_labels]; simp [sum_range_succ]

end ReflectedFiber.FiniteCells
