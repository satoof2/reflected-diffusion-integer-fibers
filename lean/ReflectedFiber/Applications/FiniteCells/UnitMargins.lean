module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Enumerating unit margins

The section "Enumerating unit margins" of `paper/computation.tex`. There are `M` free rows, `N` free
columns and `b` extra unit rows and columns. The free rows and columns come first.

* `labels M N b`: the enumeration of `paper/check_cells.py`. It runs over the locations of the units
  and keeps the consistent ones.
* `mem_labels_iff`: the consistency test is necessary and sufficient. The enumeration consists of
  the restrictions to `H` of nonnegative integers whose extra rows and columns have sum one.
* `nodup_labels`: every label has a unique description.
-/

@[expose] public section

namespace ReflectedFiber.FiniteCells

/-- The lists of length `b` with entries in `S`. -/
def lists (S : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | b + 1 => S.flatMap fun s => (lists S b).map (s :: ·)

theorem mem_lists {S : List ℕ} {b : ℕ} {l : List ℕ} :
    l ∈ lists S b ↔ l.length = b ∧ ∀ x ∈ l, x ∈ S := by
  induction b generalizing l with
  | zero => simp only [lists, List.mem_singleton, List.length_eq_zero_iff]; aesop
  | succ b ih =>
    simp only [lists, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨s, hs, l, ⟨rfl, hl⟩, rfl⟩
      simpa [hs] using hl
    · rintro ⟨h1, h2⟩
      match l, h1 with
      | s :: l, h1 =>
        exact ⟨s, h2 _ (by simp), l, ⟨by simpa using h1, fun x hx => h2 _ (by simp [hx])⟩, rfl⟩

theorem nodup_lists {S : List ℕ} (hS : S.Nodup) (b : ℕ) : (lists S b).Nodup := by
  induction b with
  | zero => simp [lists]
  | succ b ih =>
    refine List.nodup_flatMap.2 ⟨fun s _ => ih.map (List.cons_injective), ?_⟩
    refine hS.imp fun {s t} hst => ?_
    rw [Function.onFun, List.disjoint_left]
    intro l h1 h2
    obtain ⟨l1, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨l2, -, h⟩ := List.mem_map.1 h2
    exact hst (List.cons.inj h).1.symm

/-- The cells `H` in an extra row or an extra column, in reading order. -/
def cells (M N b : ℕ) : List (ℕ × ℕ) :=
  ((List.range ((M + b) * (N + b))).map fun k => (k / (N + b), k % (N + b))).filter
    fun p => M ≤ p.1 ∨ N ≤ p.2

theorem mem_cells {M N b : ℕ} {p : ℕ × ℕ} :
    p ∈ cells M N b ↔ (p.1 < M + b ∧ p.2 < N + b) ∧ (M ≤ p.1 ∨ N ≤ p.2) := by
  simp only [cells, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq,
    and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h : 0 < N + b := Nat.pos_of_ne_zero fun h => by simp [h] at hk
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.1 * (N + b) + p.2, ?_, ?_⟩
    · nlinarith
    · have h : 0 < N + b := by omega
      ext
      · simp only
        rw [mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt h2, add_zero]
      · simp only
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

/-- A specified extra row and extra column agree on the presence of their common unit. -/
def consistent (M N b : ℕ) (q : List ℕ × List ℕ) : Bool :=
  (List.range b).all fun i => (List.range b).all fun j =>
    (q.1.getD i 0 == N + j) == (q.2.getD j 0 == M + i)

theorem consistent_iff {M N b : ℕ} {q : List ℕ × List ℕ} : consistent M N b q = true ↔
    ∀ i < b, ∀ j < b, (q.1.getD i 0 = N + j ↔ q.2.getD j 0 = M + i) := by
  simp only [consistent, List.all_eq_true, List.mem_range, Bool.beq_eq_decide_eq, decide_eq_true_eq,
    decide_eq_decide]

/-- The entry determined by the locations of the units. -/
def entry (M N : ℕ) (q : List ℕ × List ℕ) (p : ℕ × ℕ) : ℤ :=
  if M ≤ p.1 then (if q.1.getD (p.1 - M) 0 = p.2 then 1 else 0)
  else if q.2.getD (p.2 - N) 0 = p.1 then 1 else 0

/-- The possible locations of the units in the extra rows and columns. -/
def places (M N b : ℕ) : List (List ℕ × List ℕ) :=
  ((lists (List.range (N + b)) b) ×ˢ (lists (List.range (M + b)) b)).filter (consistent M N b)

/-- The labels, as lists of the entries on `cells M N b`. -/
def labels (M N b : ℕ) : List (List ℤ) :=
  (places M N b).map fun q => (cells M N b).map (entry M N q)

theorem getD_lt {b k : ℕ} {l : List ℕ} (h : l ∈ lists (List.range k) b) {i : ℕ} (hi : i < b) :
    l.getD i 0 < k := by
  obtain ⟨h1, h2⟩ := mem_lists.1 h
  rw [List.getD_eq_getElem _ _ (h1 ▸ hi)]
  exact List.mem_range.1 (h2 _ (List.getElem_mem _))

theorem mem_places {M N b : ℕ} {q : List ℕ × List ℕ} : q ∈ places M N b ↔
    (q.1 ∈ lists (List.range (N + b)) b ∧ q.2 ∈ lists (List.range (M + b)) b) ∧
      ∀ i < b, ∀ j < b, (q.1.getD i 0 = N + j ↔ q.2.getD j 0 = M + i) := by
  obtain ⟨r, c⟩ := q
  rw [places, List.mem_filter, consistent_iff]
  exact and_congr_left' List.pair_mem_product

theorem entry_row {M N : ℕ} (q : List ℕ × List ℕ) (i j : ℕ) :
    entry M N q (M + i, j) = if q.1.getD i 0 = j then 1 else 0 := by
  simp [entry]

theorem entry_col {M N b : ℕ} {q : List ℕ × List ℕ} (hq : q ∈ places M N b) {i j : ℕ}
    (hi : i < M + b) (hj : j < b) :
    entry M N q (i, N + j) = if q.2.getD j 0 = i then 1 else 0 := by
  by_cases h : M ≤ i
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [entry_row]
    simp only [(mem_places.1 hq).2 i (by omega) j hj]
  · simp [entry, h]

/-- Nonnegative integers with sum one: one of them is one and the others vanish. -/
theorem exists_unit {k : ℕ} {z : ℕ → ℤ} (h0 : ∀ j < k, 0 ≤ z j)
    (h1 : ∑ j ∈ Finset.range k, z j = 1) : ∃ r < k, ∀ j < k, z j = if r = j then 1 else 0 := by
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Finset.range k, z r ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
  have hr' := Finset.mem_range.1 hr
  have h2 := Finset.add_sum_erase _ z hr
  have h3 : ∀ j ∈ (Finset.range k).erase r, 0 ≤ z j := fun j hj =>
    h0 j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
  have h4 := Finset.sum_nonneg h3
  have h5 := h0 r hr'
  have h6 : ∑ j ∈ (Finset.range k).erase r, z j = 0 := by omega
  refine ⟨r, hr', fun j hj => ?_⟩
  split_ifs with h
  · subst h; omega
  · exact (Finset.sum_eq_zero_iff_of_nonneg h3).1 h6 j
      (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_range.2 hj⟩)

/-- **The Boolean test is necessary and sufficient.** The enumeration contains exactly the
restrictions to `H` of the nonnegative fillings with unit sums in the extra rows and columns. -/
theorem mem_labels_iff {M N b : ℕ} (z : ℕ × ℕ → ℤ) :
    (cells M N b).map z ∈ labels M N b ↔ (∀ p ∈ cells M N b, 0 ≤ z p) ∧
      (∀ i < b, ∑ j ∈ Finset.range (N + b), z (M + i, j) = 1) ∧
        ∀ j < b, ∑ i ∈ Finset.range (M + b), z (i, N + j) = 1 := by
  constructor
  · intro h
    obtain ⟨q, hq, h⟩ := List.mem_map.1 h
    have hz : ∀ p ∈ cells M N b, z p = entry M N q p := fun p hp =>
      (List.map_inj_left.1 h p hp).symm
    obtain ⟨⟨hr, hc⟩, -⟩ := mem_places.1 hq
    refine ⟨fun p hp => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · rw [hz p hp, entry]; split_ifs <;> norm_num
    · rw [Finset.sum_congr rfl fun j hj => (hz _ (mem_cells.2 ⟨⟨by simpa using hi,
        Finset.mem_range.1 hj⟩, Or.inl (by simp)⟩)).trans (entry_row q i j)]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (getD_lt hr hi))]
    · rw [Finset.sum_congr rfl fun i hi => (hz _ (mem_cells.2 ⟨⟨Finset.mem_range.1 hi,
        by simpa using hj⟩, Or.inr (by simp)⟩)).trans
          (entry_col hq (Finset.mem_range.1 hi) hj)]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (getD_lt hc hj))]
  · rintro ⟨h0, h1, h2⟩
    have hr (i : ℕ) : ∃ r, i < b → r < N + b ∧ ∀ j < N + b, z (M + i, j) =
        if r = j then 1 else 0 := by
      by_cases hi : i < b
      · obtain ⟨r, h⟩ := exists_unit (z := fun j => z (M + i, j)) (fun j hj => h0 _ (mem_cells.2
          ⟨⟨by simpa using hi, hj⟩, Or.inl (by simp)⟩)) (h1 i hi)
        exact ⟨r, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hi⟩
    have hc (j : ℕ) : ∃ c, j < b → c < M + b ∧ ∀ i < M + b, z (i, N + j) =
        if c = i then 1 else 0 := by
      by_cases hj : j < b
      · obtain ⟨r, h⟩ := exists_unit (z := fun i => z (i, N + j)) (fun i hi => h0 _ (mem_cells.2
          ⟨⟨hi, by simpa using hj⟩, Or.inr (by simp)⟩)) (h2 j hj)
        exact ⟨r, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose r hr using hr
    choose c hc using hc
    have er (i : ℕ) (hi : i < b) : ((List.range b).map r).getD i 0 = r i := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    have ec (i : ℕ) (hi : i < b) : ((List.range b).map c).getD i 0 = c i := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    have hq : ((List.range b).map r, (List.range b).map c) ∈ places M N b := by
      refine mem_places.2 ⟨⟨mem_lists.2 ⟨by simp, ?_⟩, mem_lists.2 ⟨by simp, ?_⟩⟩, ?_⟩
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact List.mem_range.2 (hr i (List.mem_range.1 hi)).1
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact List.mem_range.2 (hc i (List.mem_range.1 hi)).1
      · intro i hi j hj
        simp only [er i hi, ec j hj]
        have h3 := (hr i hi).2 (N + j) (by omega)
        have h4 := (hc j hj).2 (M + i) (by omega)
        rw [h3] at h4
        by_cases h5 : r i = N + j <;> by_cases h6 : c j = M + i <;> simp_all
    refine List.mem_map.2 ⟨_, hq, List.map_congr_left fun p hp => ?_⟩
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := mem_cells.1 hp
    obtain ⟨i, j⟩ := p
    dsimp only at hp1 hp2 hp3
    by_cases h : M ≤ i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [entry_row, er i (by omega), (hr i (by omega)).2 j hp2]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hp3.resolve_left h)
      rw [entry_col hq hp1 (by omega), ec j (by omega), (hc j (by omega)).2 i hp1]

theorem ext_getD {b k : ℕ} {l l' : List ℕ} (h : l ∈ lists (List.range k) b)
    (h' : l' ∈ lists (List.range k) b) (e : ∀ i < b, l.getD i 0 = l'.getD i 0) : l = l' := by
  have h1 := (mem_lists.1 h).1
  have h2 := (mem_lists.1 h').1
  refine List.ext_getElem (h1.trans h2.symm) fun i hi hi' => ?_
  have := e i (h1 ▸ hi)
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this

theorem nodup_places (M N b : ℕ) : (places M N b).Nodup :=
  ((nodup_lists List.nodup_range b).product (nodup_lists List.nodup_range b)).filter _

/-- **Every label has a unique description** by the locations of its units. -/
theorem nodup_labels (M N b : ℕ) : (labels M N b).Nodup := by
  refine (nodup_places M N b).map_on fun q hq q' hq' h => ?_
  have h1 := List.map_inj_left.1 h
  obtain ⟨⟨hr, hc⟩, -⟩ := mem_places.1 hq
  obtain ⟨⟨hr', hc'⟩, -⟩ := mem_places.1 hq'
  refine Prod.ext (ext_getD hr hr' fun i hi => ?_) (ext_getD hc hc' fun j hj => ?_)
  · have hlt := getD_lt hr hi
    have := h1 (M + i, q.1.getD i 0) (mem_cells.2 ⟨⟨by simpa using hi, hlt⟩, Or.inl (by simp)⟩)
    rw [entry_row, entry_row, ite_eq_left rfl] at this
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at this
    exact one_ne_zero this
  · have hlt := getD_lt hc hj
    have := h1 (q.2.getD j 0, N + j) (mem_cells.2 ⟨⟨hlt, by simpa using hj⟩, Or.inr (by simp)⟩)
    rw [entry_col hq hlt hj, entry_col hq' hlt hj, ite_eq_left rfl] at this
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at this
    exact one_ne_zero this

end ReflectedFiber.FiniteCells
