import ReflectedFiber.Applications.Rectangles

/-!
# The two-by-three table check of `check_small.py`: `tables`

`paper/interval.tex`, "Testing the cell formula".

* `entries B`: the first enumeration, all `2 × 3` tables with total at most `B`. The program uses
  `B = 4`.
* `groups B`: the ordered margin pairs which occur. `firstRows B p`: the first rows grouped at `p`.
* `columnRows p`: the second enumeration, first rows bounded by the column margins with the given
  sum.
* `mem_groups`, `card_groups_total`, `card_groups_four`: every compatible margin pair occurs, their
  number at total `j` is `(j + 1) * (j + 2).choose 2`, and there are 140 of them for `B = 4`.
* `firstRows_eq_columnRows`: the two enumerations agree. `card_firstRows`: they count each table of
  Rectangles exactly once.
* `isLeast_entry`, `isGreatest_entry`, `entry_range`: the range of each entry of the first row is
  `min (r₀, r₁, c_j, N - c_j)`. `sup_range_eq_twoWidth`: the largest of the three is the width in
  Corollary `co:two`.

All statements are proved for every bound `B`; `B = 4` is the finite check. The margins may vanish.
-/

open Finset

namespace ReflectedFiber.SmallChecks

open FiberMix

/-! ### The program -/

/-- An ordered pair of row and column margins. -/
abbrev MarginPair := (Fin 2 → ℕ) × (Fin 3 → ℕ)

/-- The tables with six entries in `range (B + 1)` and total at most `B`. -/
def entries (B : ℕ) : Finset (Fin 2 × Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ => range (B + 1)).filter fun z => ∑ p, z p ≤ B

/-- The margins of a table. -/
def pairOf (z : Fin 2 × Fin 3 → ℕ) : MarginPair := (fun i => ∑ j, z (i, j), fun j => ∑ i, z (i, j))

/-- The first row of a table. -/
def firstRow (z : Fin 2 × Fin 3 → ℕ) : Fin 3 → ℕ := fun j => z (0, j)

/-- The keys of the dictionary `groups`. -/
def groups (B : ℕ) : Finset MarginPair := (entries B).image pairOf

/-- The value of the dictionary `groups` at `p`. -/
def firstRows (B : ℕ) (p : MarginPair) : Finset (Fin 3 → ℕ) :=
  ((entries B).filter fun z => pairOf z = p).image firstRow

/-- The second enumeration, from the margins alone. -/
def columnRows (p : MarginPair) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun j => range (p.2 j + 1)).filter fun x => ∑ j, x j = p.1 0

/-! ### Completeness and multiplicity -/

theorem mem_entries {B : ℕ} {z : Fin 2 × Fin 3 → ℕ} : z ∈ entries B ↔ ∑ p, z p ≤ B := by
  rw [entries, mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  exact fun h p => mem_range.2 (Nat.lt_succ_of_le
    ((single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ p)).trans h))

theorem sum_rows (z : Fin 2 × Fin 3 → ℕ) : ∑ i, (pairOf z).1 i = ∑ p, z p :=
  (Fintype.sum_prod_type z).symm

theorem sum_cols (z : Fin 2 × Fin 3 → ℕ) : ∑ j, (pairOf z).2 j = ∑ p, z p :=
  (Fintype.sum_prod_type_right z).symm

/-- The tables with margins `p` found by the first enumeration are the tables of Rectangles. -/
noncomputable def tableEquiv {B : ℕ} {p : MarginPair} (hB : ∑ i, p.1 i ≤ B) :
    {z // z ∈ (entries B).filter fun z => pairOf z = p} ≃ Rect.Table p.1 p.2 where
  toFun z := ⟨fun q => (z.1 q : ℤ), (Rect.mem_fiber_iff _ _ _).2 ⟨fun _ => Int.natCast_nonneg _, by
    have h := (mem_filter.1 z.2).2
    exact ⟨fun i => by exact_mod_cast congrFun (congrArg Prod.fst h) i,
      fun j => by exact_mod_cast congrFun (congrArg Prod.snd h) j⟩⟩⟩
  invFun x := ⟨fun q => (x.1 q).toNat, by
    have h0 : ∀ q, ((x.1 q).toNat : ℤ) = x.1 q := fun q => Int.toNat_of_nonneg (x.nonneg q)
    have h : pairOf (fun q => (x.1 q).toNat) = p := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · have := x.row i
        simp only [pairOf]
        zify
        simpa only [h0] using this
      · have := x.col j
        simp only [pairOf]
        zify
        simpa only [h0] using this
    refine mem_filter.2 ⟨mem_entries.2 ?_, h⟩
    rw [← sum_rows, h]
    exact hB⟩
  left_inv z := Subtype.ext (funext fun q => Int.toNat_natCast _)
  right_inv x := Subtype.ext (funext fun q => Int.toNat_of_nonneg (x.nonneg q))

/-- **Completeness of the keys.** A pair of margins occurs exactly if the totals agree and are at
most `B`. Zero margins are included. -/
theorem mem_groups {B : ℕ} {p : MarginPair} :
    p ∈ groups B ↔ ∑ i, p.1 i = ∑ j, p.2 j ∧ ∑ i, p.1 i ≤ B := by
  rw [groups, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [sum_rows, sum_cols]
    exact ⟨rfl, mem_entries.1 hz⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x⟩ := two_nonempty (r := p.1) (c := p.2) rfl h1.symm
    have h := ((tableEquiv h2).symm x).2
    exact ⟨_, (mem_filter.1 h).1, (mem_filter.1 h).2⟩

theorem card_compositions (n k : ℕ) :
    (piAntidiag (univ : Finset (Fin (n + 1))) k).card = (n + k).choose n := by
  rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin, show n + 1 + k - 1 = n + k by omega, ← Nat.choose_symm_add]

/-- The number of margin pairs at total `j`. -/
theorem card_groups_total {B j : ℕ} (hj : j ≤ B) :
    ((groups B).filter fun p => ∑ i, p.1 i = j).card = (j + 1) * (j + 2).choose 2 := by
  have h : (groups B).filter (fun p => ∑ i, p.1 i = j) =
      piAntidiag univ j ×ˢ piAntidiag univ j := by
    ext p
    simp only [mem_filter, mem_groups, mem_product, mem_piAntidiag, mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h3, h1 ▸ h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans h2.symm, h1.trans_le hj⟩, h1⟩
  rw [h, card_product, card_compositions 1 j, card_compositions 2 j, Nat.choose_one_right,
    add_comm 1 j, add_comm 2 j]

/-- **The counts of the program**: `1, 6, 18, 40, 75` margin pairs at the totals `0, …, 4`, and
140 pairs altogether. -/
theorem card_groups_four :
    (∀ j : Fin 5, ((groups 4).filter fun p => ∑ i, p.1 i = (j : ℕ)).card = ![1, 6, 18, 40, 75] j) ∧
      (groups 4).card = 140 := by
  have h : ∀ j ≤ 4, _ := fun j hj => card_groups_total (B := 4) (j := j) hj
  refine ⟨fun j => (h j (by omega)).trans (by fin_cases j <;> rfl), ?_⟩
  rw [card_eq_sum_card_fiberwise (f := fun p => ∑ i, p.1 i) (t := range 5)
    fun p hp => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_groups.1 hp).2))]
  rw [sum_congr rfl fun j hj => h j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rfl

/-- Within a group the first row determines the table. No table is lost by keeping a set of first
rows. -/
theorem firstRow_injOn (B : ℕ) (p : MarginPair) :
    Set.InjOn firstRow ((entries B).filter fun z => pairOf z = p : Finset _) := by
  intro z hz w hw h
  have hz' := (mem_filter.1 (mem_coe.1 hz)).2
  have hw' := (mem_filter.1 (mem_coe.1 hw)).2
  funext ⟨i, j⟩
  have h0 : z (0, j) = w (0, j) := congrFun h j
  have h1 : z (0, j) + z (1, j) = w (0, j) + w (1, j) := by
    have := congrFun (congrArg Prod.snd (hz'.trans hw'.symm)) j
    simpa [pairOf, Fin.sum_univ_two] using this
  match i with
  | 0 => exact h0
  | 1 => omega

/-- **Each table of Rectangles with margins `p` is counted exactly once.** -/
theorem card_firstRows {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) :
    (firstRows B p).card = Nat.card (Rect.Table p.1 p.2) := by
  rw [firstRows, card_image_of_injOn (firstRow_injOn B p),
    ← Nat.card_congr (tableEquiv (mem_groups.1 hp).2), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The two enumerations agree.** -/
theorem firstRows_eq_columnRows {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) :
    firstRows B p = columnRows p := by
  obtain ⟨h1, h2⟩ := mem_groups.1 hp
  ext x
  simp only [firstRows, columnRows, mem_image, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨z, ⟨-, rfl⟩, rfl⟩
    refine ⟨fun j => ?_, rfl⟩
    simp only [firstRow, pairOf, Fin.sum_univ_two]
    omega
  · rintro ⟨h3, h4⟩
    have hz : pairOf (fun q => if q.1 = 0 then x q.2 else p.2 q.2 - x q.2) = p := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · match i with
        | 0 => simpa [pairOf] using h4
        | 1 =>
          have h5 : ∑ j, (p.2 j - x j) + ∑ j, x j = ∑ j, p.2 j := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun j _ => Nat.sub_add_cancel (Nat.lt_succ_iff.1 (h3 j))
          rw [Fin.sum_univ_two] at h1
          simp only [pairOf, Fin.isValue, one_ne_zero, ite_false]
          omega
      · have := h3 j
        simp only [pairOf, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ite_true, ite_false]
        omega
    refine ⟨_, ⟨mem_entries.2 ?_, hz⟩, funext fun j => by simp [firstRow]⟩
    rw [← sum_rows, hz]
    exact h2

/-! ### Ranges -/

theorem mem_firstRows_iff {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) {x : Fin 3 → ℕ} :
    x ∈ firstRows B p ↔ ∃ t : Rect.Table p.1 p.2, ∀ j, t.1 (0, j) = x j := by
  have hB := (mem_groups.1 hp).2
  rw [firstRows, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨tableEquiv hB ⟨z, hz⟩, fun j => rfl⟩
  · rintro ⟨t, ht⟩
    refine ⟨_, ((tableEquiv hB).symm t).2, funext fun j => ?_⟩
    change (t.1 (0, j)).toNat = x j
    rw [ht, Int.toNat_natCast]

theorem isLeast_entry {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) (j : Fin 3) :
    IsLeast ((fun x : Fin 3 → ℕ => x j) '' firstRows B p) (p.1 0 + p.2 j - ∑ j, p.2 j) := by
  obtain ⟨h1, ⟨t, ht⟩, -⟩ := Rectangles.endpoints (r := p.1) (c := p.2) (mem_groups.1 hp).1 rfl 0 j
  constructor
  · refine ⟨fun j => (t.1 (0, j)).toNat, mem_coe.2 ((mem_firstRows_iff hp).2
      ⟨t, fun j => (Int.toNat_of_nonneg (t.nonneg _)).symm⟩), ?_⟩
    change (t.1 (0, j)).toNat = _
    rw [ht, Int.toNat_natCast]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := (mem_firstRows_iff hp).1 (mem_coe.1 hx)
    have := (h1 t).1
    rw [ht] at this
    exact_mod_cast this

theorem isGreatest_entry {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) (j : Fin 3) :
    IsGreatest ((fun x : Fin 3 → ℕ => x j) '' firstRows B p) (min (p.1 0) (p.2 j)) := by
  obtain ⟨h1, -, ⟨t, ht⟩⟩ := Rectangles.endpoints (r := p.1) (c := p.2) (mem_groups.1 hp).1 rfl 0 j
  constructor
  · refine ⟨fun j => (t.1 (0, j)).toNat, mem_coe.2 ((mem_firstRows_iff hp).2
      ⟨t, fun j => (Int.toNat_of_nonneg (t.nonneg _)).symm⟩), ?_⟩
    change (t.1 (0, j)).toNat = _
    rw [ht, Int.toNat_natCast]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := (mem_firstRows_iff hp).1 (mem_coe.1 hx)
    have := (h1 t).2
    rw [ht] at this
    exact_mod_cast this

/-- The four-term formula tested by the program for entry `j` of the first row. -/
def entryWidth (p : MarginPair) (j : Fin 3) : ℕ :=
  min (min (p.1 0) (p.1 1)) (min (p.2 j) (∑ j, p.2 j - p.2 j))

/-- **The range formula.** The maximum minus the minimum of entry `j` is the four-term formula. -/
theorem entry_range {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) {j : Fin 3} {lo hi : ℕ}
    (hlo : IsLeast ((fun x : Fin 3 → ℕ => x j) '' firstRows B p) lo)
    (hhi : IsGreatest ((fun x : Fin 3 → ℕ => x j) '' firstRows B p) hi) :
    hi - lo = entryWidth p j := by
  rw [hlo.unique (isLeast_entry hp j), hhi.unique (isGreatest_entry hp j), entryWidth]
  have h1 := (mem_groups.1 hp).1
  have h2 : p.2 j ≤ ∑ j, p.2 j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [Fin.sum_univ_two] at h1
  omega

/-- The largest of the three ranges is the width of the whole table in Corollary `co:two`. -/
theorem sup_range_eq_twoWidth {B : ℕ} {p : MarginPair} (hp : p ∈ groups B) :
    univ.sup (entryWidth p) = D (Rect.marginMat (Fin 2) (Fin 3)) (Rect.margins p.1 p.2) := by
  have h1 := (mem_groups.1 hp).1
  rw [two_D_eq_width h1 rfl, twoWidth]
  have hr : univ.sup p.1 = max (p.1 0) (p.1 1) := by simp [Fin.univ_succ]
  rw [Fin.sum_univ_two] at h1
  obtain ⟨m, -, hm⟩ := exists_mem_eq_sup univ univ_nonempty p.2
  have hle : ∀ j, p.2 j ≤ p.2 m := fun j => hm ▸ le_sup (mem_univ j)
  rw [hr, hm]
  generalize hN : ∑ j, p.2 j = N at *
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    have h2 := hle j
    have h3 : j = m ∨ p.2 j + p.2 m ≤ N := by
      refine or_iff_not_imp_left.2 fun h => ?_
      rw [← hN]
      exact add_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j) (mem_univ m) h
    rw [entryWidth, hN]
    rcases h3 with rfl | h3 <;> omega
  · refine le_trans ?_ (le_sup (f := entryWidth p) (mem_univ m))
    rw [entryWidth, hN]
    omega

end ReflectedFiber.SmallChecks
