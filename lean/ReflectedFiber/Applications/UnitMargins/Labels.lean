import ReflectedFiber.Applications.ThinMargins

/-!
# The labels of a unit margin on each side

`paper/transport.tex`, "A unit margin on each side". A table has `M` free rows and `N` free columns,
followed by one row and one column of sum one. The label `none` has the unit in the intersection.
The label `some (i, j)` has the unit of the bounded column in the free row `i` and the unit of the
bounded row in the free column `j`.

* `mem_thinY_iff_label`: these `M N + 1` configurations are exactly the set `Y` of Theorem A.
* `sum_moves`: a sum over the actual rectangles and the labels at which they stay in `Y` splits into
  free rectangles, rectangles using one bounded margin and links to the intersection.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.UnitMargins

open Finset ThinMargins ThinMargins.ThinMarginData
open scoped RealInnerProductSpace

variable {M N : ℕ}

/-- The column of the unit in the bounded row. -/
def rowPos : Option (Fin M × Fin N) → Fin (N + 1)
  | none => Fin.last N
  | some p => p.2.castSucc

/-- The row of the unit in the bounded column. -/
def colPos : Option (Fin M × Fin N) → Fin (M + 1)
  | none => Fin.last M
  | some p => p.1.castSucc

theorem pos_injective {t t' : Option (Fin M × Fin N)} (h1 : rowPos t = rowPos t')
    (h2 : colPos t = colPos t') : t = t' := by
  match t, t' with
  | none, none => rfl
  | none, some p => exact absurd h1.symm (Fin.castSucc_lt_last _).ne
  | some p, none => exact absurd h1 (Fin.castSucc_lt_last _).ne
  | some p, some q =>
    exact congrArg some (Prod.ext (Fin.castSucc_injective _ h2) (Fin.castSucc_injective _ h1))

theorem rowPos_eq_last_iff (t : Option (Fin M × Fin N)) :
    rowPos t = Fin.last N ↔ colPos t = Fin.last M := by
  cases t with
  | none => simp [rowPos, colPos]
  | some p => simp [rowPos, colPos, (Fin.castSucc_lt_last _).ne]

/-- The units of a label as a table. The free block is zero. -/
def unitTable (t : Option (Fin M × Fin N)) (p : Fin (M + 1) × Fin (N + 1)) : ℤ :=
  if p.1 = Fin.last M then (if p.2 = rowPos t then 1 else 0)
  else if p.2 = Fin.last N then (if p.1 = colPos t then 1 else 0) else 0

theorem unitTable_row (t : Option (Fin M × Fin N)) (b : Fin (N + 1)) :
    unitTable t (Fin.last M, b) = if b = rowPos t then 1 else 0 := by simp [unitTable]

theorem unitTable_col (t : Option (Fin M × Fin N)) (a : Fin (M + 1)) :
    unitTable t (a, Fin.last N) = if a = colPos t then 1 else 0 := by
  by_cases h : a = Fin.last M
  · subst h
    rw [unitTable_row]
    simp only [eq_comm (a := Fin.last N), eq_comm (a := Fin.last M), rowPos_eq_last_iff]
  · simp [unitTable, h]

/-- The label as an element of `H → ℤ`. -/
def label (t : Option (Fin M × Fin N)) : thinH M (M + 1) N (N + 1) → ℤ :=
  restr _ (vecOfTable (unitTable t))

theorem label_apply (t : Option (Fin M × Fin N)) (a : Fin (M + 1)) (b : Fin (N + 1)) (h) :
    label t ⟨cellEquiv (M + 1) (N + 1) (a, b), h⟩ = unitTable t (a, b) := by
  simp [label, restr]

theorem last_of_mem {a : Fin (M + 1)} {b : Fin (N + 1)}
    (h : cellEquiv (M + 1) (N + 1) (a, b) ∈ thinH M (M + 1) N (N + 1)) :
    a = Fin.last M ∨ b = Fin.last N := by
  rw [mem_thinH_iff] at h
  refine h.imp (fun h => Fin.ext ?_) fun h => Fin.ext ?_
  · have := a.2; simp; omega
  · have := b.2; simp; omega

theorem mem_row (b : Fin (N + 1)) :
    cellEquiv (M + 1) (N + 1) (Fin.last M, b) ∈ thinH M (M + 1) N (N + 1) :=
  (mem_thinH_iff ..).2 (Or.inl (by simp))

theorem mem_col (a : Fin (M + 1)) :
    cellEquiv (M + 1) (N + 1) (a, Fin.last N) ∈ thinH M (M + 1) N (N + 1) :=
  (mem_thinH_iff ..).2 (Or.inr (by simp))

/-- Two functions on `H` agree if they agree on the bounded row and on the bounded column. -/
theorem ext_H {y y' : thinH M (M + 1) N (N + 1) → ℤ}
    (h1 : ∀ b, y ⟨_, mem_row b⟩ = y' ⟨_, mem_row b⟩)
    (h2 : ∀ a, y ⟨_, mem_col a⟩ = y' ⟨_, mem_col a⟩) : y = y' := by
  funext ⟨a, ha⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv (M + 1) (N + 1)).surjective a
  rcases last_of_mem ha with rfl | rfl
  · exact h1 j
  · exact h2 i

private theorem ind_injective {n : ℕ} {x x' : Fin n}
    (h : ∀ b, (if b = x then (1 : ℤ) else 0) = if b = x' then 1 else 0) : x = x' := by
  by_contra hne
  have := h x
  simp [hne] at this

theorem label_injective : Function.Injective (label (M := M) (N := N)) := fun t t' h => by
  refine pos_injective (ind_injective fun b => ?_) (ind_injective fun a => ?_)
  · have := congrFun h ⟨_, mem_row b⟩
    rwa [label_apply, label_apply, unitTable_row, unitTable_row] at this
  · have := congrFun h ⟨_, mem_col a⟩
    rwa [label_apply, label_apply, unitTable_col, unitTable_col] at this

/-- Nonnegative integers with sum one are the indicator of a point. -/
theorem exists_ind {n : ℕ} {f : Fin n → ℤ} (h0 : ∀ b, 0 ≤ f b) (h1 : ∑ b, f b = 1) :
    ∃ x, ∀ b, f b = if b = x then 1 else 0 := by
  obtain ⟨x, -, hx⟩ : ∃ x ∈ univ, f x ≠ 0 := exists_ne_zero_of_sum_ne_zero (by rw [h1]; simp)
  have h2 := add_sum_erase univ f (mem_univ x)
  have h3 : 0 ≤ ∑ b ∈ univ.erase x, f b := sum_nonneg fun b _ => h0 b
  have h4 := h0 x
  have h5 : ∑ b ∈ univ.erase x, f b = 0 := by omega
  refine ⟨x, fun b => ?_⟩
  split_ifs with hb
  · subst hb; omega
  · exact (sum_eq_zero_iff_of_nonneg fun b _ => h0 b).1 h5 b (mem_erase.2 ⟨hb, mem_univ b⟩)

variable {r s : ℕ}

/-- **The labels.** With one row and one column of sum one, `Y` consists of the configuration with
the unit in the intersection and the `M N` pairs of locations of two separate units. -/
theorem mem_thinY_iff_label (d : ThinMarginData r M (M + 1) s N (N + 1))
    (h1 : d.rowBound (Fin.last M) = 1) (h2 : d.colBound (Fin.last N) = 1)
    (y : thinH M (M + 1) N (N + 1) → ℤ) : y ∈ d.thinY ↔ ∃ t, label t = y := by
  rw [d.mem_thinY_iff]
  constructor
  · rintro ⟨h0, hr, hc⟩
    have hr1 := hr (Fin.last M) (by simp)
    have hc1 := hc (Fin.last N) (by simp)
    rw [h1] at hr1
    rw [h2] at hc1
    obtain ⟨u, hu⟩ := exists_ind (fun b => h0 _) hr1
    obtain ⟨w, hw⟩ := exists_ind (fun a => h0 _) hc1
    have hcor : (Fin.last N = u) ↔ (Fin.last M = w) := by
      have h := (hu (Fin.last N)).symm.trans (hw (Fin.last M))
      by_cases h3 : Fin.last N = u <;> by_cases h4 : Fin.last M = w <;> simp_all
    obtain ⟨t, ht1, ht2⟩ : ∃ t : Option (Fin M × Fin N), rowPos t = u ∧ colPos t = w := by
      by_cases h3 : Fin.last N = u
      · exact ⟨none, h3, hcor.1 h3⟩
      · have h4 : Fin.last M ≠ w := fun h => h3 (hcor.2 h)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h3)
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h4)
        exact ⟨some (i, j), rfl, rfl⟩
    refine ⟨t, ext_H (fun b => ?_) fun a => ?_⟩
    · rw [label_apply, unitTable_row, ht1]; exact (hu b).symm
    · rw [label_apply, unitTable_col, ht2]; exact (hw a).symm
  · rintro ⟨t, rfl⟩
    refine ⟨fun ⟨a, ha⟩ => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv (M + 1) (N + 1)).surjective a
      rw [label_apply, unitTable]
      split_ifs <;> simp
    · obtain rfl : i = Fin.last M := Fin.ext (by have := i.2; simp; omega)
      simp [label_apply, unitTable_row, h1]
    · obtain rfl : j = Fin.last N := Fin.ext (by have := j.2; simp; omega)
      simp [label_apply, unitTable_col, h2]

theorem thinY_eq (d : ThinMarginData r M (M + 1) s N (N + 1))
    (h1 : d.rowBound (Fin.last M) = 1) (h2 : d.colBound (Fin.last N) = 1) :
    d.thinY = univ.image label := by
  ext y
  simp [mem_thinY_iff_label d h1 h2]

/-- There are `M N + 1` labels. -/
theorem card_thinY (d : ThinMarginData r M (M + 1) s N (N + 1))
    (h1 : d.rowBound (Fin.last M) = 1) (h2 : d.colBound (Fin.last N) = 1) :
    #d.thinY = M * N + 1 := by
  rw [thinY_eq d h1 h2, card_image_of_injective _ label_injective]
  simp

/-! ### Transitions between labels -/

theorem step_iff (t t' : Option (Fin M × Fin N)) (i₁ i₂ : Fin (M + 1)) (j₁ j₂ : Fin (N + 1)) :
    label t + restr _ (rectVec i₁ i₂ j₁ j₂) = label t' ↔
      (∀ b, (if b = rowPos t then (1 : ℤ) else 0) +
          ((if Fin.last M = i₁ then 1 else 0) - if Fin.last M = i₂ then 1 else 0) *
            ((if b = j₁ then 1 else 0) - if b = j₂ then 1 else 0) =
          if b = rowPos t' then 1 else 0) ∧
      ∀ a, (if a = colPos t then (1 : ℤ) else 0) +
          ((if a = i₁ then 1 else 0) - if a = i₂ then 1 else 0) *
            ((if Fin.last N = j₁ then 1 else 0) - if Fin.last N = j₂ then 1 else 0) =
          if a = colPos t' then 1 else 0 := by
  have e (a : Fin (M + 1)) (b : Fin (N + 1)) (h) :
      (label t + restr _ (rectVec i₁ i₂ j₁ j₂) : thinH M (M + 1) N (N + 1) → ℤ)
        ⟨cellEquiv (M + 1) (N + 1) (a, b), h⟩ = unitTable t (a, b) +
          ((if a = i₁ then 1 else 0) - if a = i₂ then 1 else 0) *
            ((if b = j₁ then 1 else 0) - if b = j₂ then 1 else 0) := by
    rw [Pi.add_apply, label_apply]
    simp [restr, rectVec, FiberMix.Rect.rect, FiberMix.Rect.ind]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun a => ?_⟩
    · have := congrFun h ⟨_, mem_row b⟩
      rwa [e, label_apply, unitTable_row, unitTable_row] at this
    · have := congrFun h ⟨_, mem_col a⟩
      rwa [e, label_apply, unitTable_col, unitTable_col] at this
  · rintro ⟨h1, h2⟩
    refine ext_H (fun b => ?_) fun a => ?_
    · rw [e, label_apply, unitTable_row, unitTable_row]; exact h1 b
    · rw [e, label_apply, unitTable_col, unitTable_col]; exact h2 a

private theorem shift_iff {n : ℕ} {x x' p q : Fin n} (h : p ≠ q) :
    (∀ b, (if b = x then (1 : ℤ) else 0) +
      (0 - 1) * ((if b = p then 1 else 0) - if b = q then 1 else 0) =
        if b = x' then 1 else 0) ↔ x = p ∧ x' = q := by
  constructor
  · intro hb
    have h1 := hb p
    have h2 := hb q
    simp only [h, h.symm, ite_true, ite_false] at h1 h2
    constructor
    · by_contra h3
      rw [ite_eq_right (Ne.symm h3)] at h1
      split_ifs at h1 <;> omega
    · by_contra h3
      rw [ite_eq_right (Ne.symm h3)] at h2
      split_ifs at h2 <;> omega
  · rintro ⟨rfl, rfl⟩ b
    ring

private theorem same_iff {n : ℕ} {x x' : Fin n} (c : Fin n → ℤ) :
    (∀ b, (if b = x then (1 : ℤ) else 0) + c b * 0 = if b = x' then 1 else 0) ↔ x = x' := by
  constructor
  · intro h
    exact ind_injective fun b => by rw [← h b, mul_zero, add_zero]
  · rintro rfl b
    ring

private theorem same_iff' {n : ℕ} {x x' : Fin n} (c : Fin n → ℤ) :
    (∀ b, (if b = x then (1 : ℤ) else 0) + 0 * c b = if b = x' then 1 else 0) ↔ x = x' := by
  simpa [mul_comm] using same_iff (x := x) (x' := x') c

private theorem last_ne {n : ℕ} (i : Fin n) : Fin.last n ≠ i.castSucc :=
  (Fin.castSucc_lt_last i).ne'

/-- A free rectangle is a loop at every label. -/
theorem step_free (t t' : Option (Fin M × Fin N)) (i₁ i₂ : Fin M) (j₁ j₂ : Fin N) :
    label t + restr _ (rectVec i₁.castSucc i₂.castSucc j₁.castSucc j₂.castSucc) = label t' ↔
      t = t' := by
  rw [step_iff]
  simp only [last_ne, ite_false, sub_zero]
  rw [same_iff', same_iff]
  exact ⟨fun h => pos_injective h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- A rectangle using only the bounded row moves its unit from one free column to another. -/
theorem step_row (t t' : Option (Fin M × Fin N)) (i : Fin M) {j₁ j₂ : Fin N} (h : j₁ ≠ j₂) :
    label t + restr _ (rectVec i.castSucc (Fin.last M) j₁.castSucc j₂.castSucc) = label t' ↔
      ∃ i', t = some (i', j₁) ∧ t' = some (i', j₂) := by
  rw [step_iff]
  simp only [last_ne, ite_false, ite_true, sub_zero]
  rw [shift_iff (fun e => h (Fin.castSucc_injective _ e)), same_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    match t, t' with
    | none, _ => exact absurd h1 (last_ne _)
    | some _, none => exact absurd h2 (last_ne _)
    | some p, some q =>
      refine ⟨p.1, congrArg some (Prod.ext rfl (Fin.castSucc_injective _ h1)),
        congrArg some (Prod.ext (Fin.castSucc_injective _ h3).symm (Fin.castSucc_injective _ h2))⟩
  · rintro ⟨i', rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- A rectangle using only the bounded column moves its unit from one free row to another. -/
theorem step_col (t t' : Option (Fin M × Fin N)) {i₁ i₂ : Fin M} (h : i₁ ≠ i₂) (j : Fin N) :
    label t + restr _ (rectVec i₁.castSucc i₂.castSucc j.castSucc (Fin.last N)) = label t' ↔
      ∃ j', t = some (i₁, j') ∧ t' = some (i₂, j') := by
  rw [step_iff]
  simp only [last_ne, ite_false, ite_true, sub_zero]
  rw [same_iff']
  simp only [mul_comm _ ((0 : ℤ) - 1)]
  rw [shift_iff (fun e => h (Fin.castSucc_injective _ e))]
  constructor
  · rintro ⟨h3, h1, h2⟩
    match t, t' with
    | none, _ => exact absurd h1 (last_ne _)
    | some _, none => exact absurd h2 (last_ne _)
    | some p, some q =>
      refine ⟨p.2, congrArg some (Prod.ext (Fin.castSucc_injective _ h1) rfl),
        congrArg some (Prod.ext (Fin.castSucc_injective _ h2) (Fin.castSucc_injective _ h3).symm)⟩
  · rintro ⟨i', rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- A rectangle using both bounded margins links `(i, j)` to the intersection. -/
theorem step_link (t t' : Option (Fin M × Fin N)) (i : Fin M) (j : Fin N) :
    label t + restr _ (rectVec i.castSucc (Fin.last M) j.castSucc (Fin.last N)) = label t' ↔
      t = some (i, j) ∧ t' = none := by
  rw [step_iff]
  simp only [last_ne, ite_false, ite_true]
  simp only [mul_comm _ ((0 : ℤ) - 1)]
  rw [shift_iff (last_ne _).symm, shift_iff (last_ne _).symm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨pos_injective h1 h3, pos_injective h2 h4⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-! ### Sums over moves and labels -/

section Sums

variable (w : (thinH M (M + 1) N (N + 1) → ℤ) → (thinH M (M + 1) N (N + 1) → ℤ) → ℝ → ℝ)
  (v : E ((M + 1) * (N + 1)))

/-- The contribution of the move `g` over the labels at which it stays in `Y`. -/
def moveSum (g : Fin ((M + 1) * (N + 1)) → ℤ) : ℝ :=
  ∑ y ∈ univ.image label with y + restr _ g ∈ univ.image (label (M := M) (N := N)),
    w y (y + restr _ g) ⟪v, toE g⟫

theorem moveSum_eq (g : Fin ((M + 1) * (N + 1)) → ℤ) : moveSum w v g =
    ∑ t, ∑ t', if label t + restr _ g = label t' then w (label t) (label t') ⟪v, toE g⟫ else 0 := by
  rw [moveSum, sum_filter, sum_image fun _ _ _ _ h => label_injective h]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · obtain ⟨t₀, -, h0⟩ := mem_image.1 h
    rw [← h0, sum_eq_single t₀ (fun t' _ h' => ite_eq_right fun e => h' (label_injective e).symm)
      (by simp), ite_eq_left rfl]
  · refine (sum_eq_zero fun t' _ => ite_eq_right fun e => h ?_).symm
    exact mem_image.2 ⟨t', mem_univ _, e.symm⟩

variable {w} (h0 : ∀ y, w y y 0 = 0) (hs : ∀ y y' c, w y' y (-c) = w y y' c)

include hs in
theorem moveSum_neg (g : Fin ((M + 1) * (N + 1)) → ℤ) : moveSum w v (-g) = moveSum w v g := by
  rw [moveSum_eq, moveSum_eq, sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  have h1 : toE (-g) = -toE g := by ext u; simp [toE]
  have h2 : restr (thinH M (M + 1) N (N + 1)) (-g) = -restr _ g := rfl
  rw [h1, inner_neg_right, h2, hs]
  refine if_congr ?_ rfl rfl
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]

include h0 in
theorem moveSum_zero : moveSum w v 0 = 0 := by
  rw [moveSum_eq]
  refine sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
  have h1 : toE (0 : Fin ((M + 1) * (N + 1)) → ℤ) = 0 := by ext u; simp [toE]
  have h2 : restr (thinH M (M + 1) N (N + 1)) 0 = 0 := rfl
  split_ifs with h
  · rw [h2, add_zero] at h
    rw [h1, inner_zero_right, ← h, h0]
  · rfl

/-- The entry of `v` in the free cell `(i, j)`. -/
def entry (i : Fin M) (j : Fin N) : ℝ := v (cellEquiv (M + 1) (N + 1) (i.castSucc, j.castSucc))

variable {v} (hr : ∀ b, v (cellEquiv (M + 1) (N + 1) (Fin.last M, b)) = 0)
  (hc : ∀ a, v (cellEquiv (M + 1) (N + 1) (a, Fin.last N)) = 0)

theorem moveSum_free (i₁ i₂ : Fin M) (j₁ j₂ : Fin N) :
    moveSum w v (rectVec i₁.castSucc i₂.castSucc j₁.castSucc j₂.castSucc) =
      ∑ t : Option (Fin M × Fin N), w (label t) (label t)
        (entry v i₁ j₁ - entry v i₂ j₁ - (entry v i₁ j₂ - entry v i₂ j₂)) := by
  rw [moveSum_eq]
  simp only [step_free, inner_toE_rectVec, sum_ite_eq, mem_univ, ite_true]
  rfl

private theorem rect_diag_col (i₁ i₂ : Fin (M + 1)) (j : Fin (N + 1)) :
    rectVec i₁ i₂ j j = 0 := by
  funext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv (M + 1) (N + 1)).surjective a
  simp [rectVec, FiberMix.Rect.rect]

private theorem rect_diag_row (i : Fin (M + 1)) (j₁ j₂ : Fin (N + 1)) :
    rectVec i i j₁ j₂ = 0 := by
  funext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv (M + 1) (N + 1)).surjective a
  simp [rectVec, FiberMix.Rect.rect]

include h0 hr in
theorem moveSum_row (i : Fin M) (j₁ j₂ : Fin N) :
    moveSum w v (rectVec i.castSucc (Fin.last M) j₁.castSucc j₂.castSucc) =
      ∑ i', w (label (some (i', j₁))) (label (some (i', j₂))) (entry v i j₁ - entry v i j₂) := by
  by_cases h : j₁ = j₂
  · subst h
    rw [rect_diag_col, moveSum_zero v h0]
    simp [h0]
  · rw [moveSum_eq]
    simp only [step_row _ _ i h, inner_toE_rectVec, hr, sub_zero]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [reduceCtorEq, false_and, exists_false, ite_false, sum_const_zero, zero_add]
    refine sum_congr rfl fun i' _ => ?_
    rw [sum_eq_single j₁ (fun j _ hj => sum_eq_zero fun t' _ => ite_eq_right ?_) (by simp),
      sum_eq_single (some (i', j₂)) (fun t' _ ht => ite_eq_right ?_) (by simp),
      ite_eq_left ⟨i', rfl, rfl⟩]
    · rfl
    · rintro ⟨i'', h1, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact ht (h1.1 ▸ h2)
    · rintro ⟨i'', h1, -⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact hj h1.2

include h0 hc in
theorem moveSum_col (i₁ i₂ : Fin M) (j : Fin N) :
    moveSum w v (rectVec i₁.castSucc i₂.castSucc j.castSucc (Fin.last N)) =
      ∑ j', w (label (some (i₁, j'))) (label (some (i₂, j'))) (entry v i₁ j - entry v i₂ j) := by
  by_cases h : i₁ = i₂
  · subst h
    rw [rect_diag_row, moveSum_zero v h0]
    simp [h0]
  · rw [moveSum_eq]
    simp only [step_col _ _ h j, inner_toE_rectVec, hc, sub_zero]
    rw [Fintype.sum_option, Fintype.sum_prod_type_right]
    simp only [reduceCtorEq, false_and, exists_false, ite_false, sum_const_zero, zero_add]
    refine sum_congr rfl fun j' _ => ?_
    rw [sum_eq_single i₁ (fun i _ hi => sum_eq_zero fun t' _ => ite_eq_right ?_) (by simp),
      sum_eq_single (some (i₂, j')) (fun t' _ ht => ite_eq_right ?_) (by simp),
      ite_eq_left ⟨j', rfl, rfl⟩]
    · rfl
    · rintro ⟨i'', h1, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact ht (h1.2 ▸ h2)
    · rintro ⟨i'', h1, -⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact hi h1.1

include hr hc in
theorem moveSum_link (i : Fin M) (j : Fin N) :
    moveSum w v (rectVec i.castSucc (Fin.last M) j.castSucc (Fin.last N)) =
      w (label (some (i, j))) (label none) (entry v i j) := by
  rw [moveSum_eq]
  simp only [step_link, inner_toE_rectVec, hr, hc, sub_zero]
  rw [sum_eq_single (some (i, j)) (fun t _ ht => sum_eq_zero fun t' _ => ite_eq_right
      fun h => ht h.1) (by simp),
    sum_eq_single none (fun t _ ht => ite_eq_right fun h => ht h.2) (by simp),
    ite_eq_left ⟨rfl, rfl⟩]
  rfl

include h0 hs hr hc in
/-- **Decomposition of a sum over the rectangles.** The three factors correct for the ordered pairs
of rows and columns. -/
theorem sum_moves (hR : 2 ≤ M + 1) (hS : 2 ≤ N + 1) :
    ∑ g ∈ (tableMoveData (M + 1) (N + 1) hR hS).moves, moveSum w v g =
      1 / 4 * ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, ∑ t : Option (Fin M × Fin N), w (label t) (label t)
        (entry v i₁ j₁ - entry v i₂ j₁ - (entry v i₁ j₂ - entry v i₂ j₂)) +
      1 / 2 * ∑ i, ∑ j₁, ∑ j₂, ∑ i', w (label (some (i', j₁))) (label (some (i', j₂)))
        (entry v i j₁ - entry v i j₂) +
      1 / 2 * ∑ i₁, ∑ i₂, ∑ j, ∑ j', w (label (some (i₁, j'))) (label (some (i₂, j')))
        (entry v i₁ j - entry v i₂ j) +
      ∑ i, ∑ j, w (label (some (i, j))) (label none) (entry v i j) := by
  rw [sum_tableMoves_eq_quarter hR hS _ (moveSum_neg v hs) (moveSum_zero v h0)]
  have hrow (i₁ i₂ : Fin (M + 1)) (j₁ j₂ : Fin (N + 1)) :
      moveSum w v (rectVec i₂ i₁ j₁ j₂) = moveSum w v (rectVec i₁ i₂ j₁ j₂) := by
    rw [rectVec_swap_rows, moveSum_neg v hs]
  have hcol (i₁ i₂ : Fin (M + 1)) (j₁ j₂ : Fin (N + 1)) :
      moveSum w v (rectVec i₁ i₂ j₂ j₁) = moveSum w v (rectVec i₁ i₂ j₁ j₂) := by
    rw [rectVec_swap_cols, moveSum_neg v hs]
  simp only [Fin.sum_univ_castSucc (n := M), Fin.sum_univ_castSucc (n := N), sum_add_distrib,
    rect_diag_col, rect_diag_row, moveSum_zero v h0, sum_const_zero, add_zero,
    hrow (Fin.castSucc _) (Fin.last M), hcol _ _ (Fin.castSucc _) (Fin.last N),
    moveSum_free, moveSum_row h0 hr, moveSum_col h0 hc, moveSum_link hr hc]
  ring

end Sums

end ReflectedFiber.UnitMargins
