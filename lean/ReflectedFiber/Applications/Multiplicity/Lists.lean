module

public import ReflectedFiber.Applications.Multiplicity.Decomp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Three exchange lists, duplicate classification, and general speed coefficients

Implements Chapter 51 §§2–3 ("Start with three lists", "Remove the duplicates") of
`paper/special.tex` and Chapter 12 §2 ("The effect of repeated exchanges") of `paper/families.tex`.

* `idxA`, `idxB`, `idxC`: the three flattened rectangle-switch lists of sizes
  `C(a,2) C(bc,2)`, `C(b,2) C(ac,2)`, `C(c,2) C(ab,2)`, summing to `sPlus a b c`.
* `U_A`, `U_B`, `U_C`: their sets of unsigned directions `{g, -g}`.
  We prove injectivity on each list, identify `U_A ∩ U_B`, `U_A ∩ U_C`, `U_B ∩ U_C`
  with the three slice-switch families, and prove `U_A ∩ U_B ∩ U_C = ∅`.
* `sDistinct a b c`: the deduplicated count `s = s_+ - c C(a,2) C(b,2) - b C(a,2) C(c,2) - a C(b,2) C(c,2)`.
* Exact outer-product quadratic forms and general speed coefficients on `V_{ab}, V_{ac}, V_{bc}, V_{abc}`
  both with duplicates (`2abc/(4s_+)` and `3abc/(4s_+)`) and after deduplication
  (`ab(2c-1)/(4s)` etc. and `(3abc - ab - ac - bc)/(4s)`).
-/

@[expose] public section

noncomputable section

open Finset

namespace ReflectedFiber.Multiplicity

/-! ### Ordered pairs and choose 2 -/

/-- Ordered pairs `(i, j)` with `i < j` in `Fin n`. -/
def ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2

theorem card_ltPairs (n : ℕ) : (ltPairs n).card = n.choose 2 := by
  induction n with
  | zero => simp [ltPairs]
  | succ n ih =>
    have hcard : (ltPairs (n + 1)).card = (ltPairs n).card + n := by
      let f : Fin n × Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
        ⟨fun p => (p.1.castSucc, p.2.castSucc), fun p q h =>
          Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
            (Fin.castSucc_inj.mp (congrArg Prod.snd h))⟩
      let g : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
        ⟨fun i => (i.castSucc, Fin.last n), fun i j h =>
          Fin.castSucc_inj.mp (congrArg Prod.fst h)⟩
      have hunion : ltPairs (n + 1) = (ltPairs n).map f ∪ univ.map g := by
        ext ⟨i, j⟩
        simp only [ltPairs, mem_filter, mem_univ, true_and, mem_union, mem_map, f, g]
        constructor
        · intro hij
          by_cases hj : j = Fin.last n
          · right
            subst hj
            have hi : i.val < n := hij
            exact ⟨⟨i.val, hi⟩, Prod.ext (Fin.ext rfl) rfl⟩
          · left
            have hjlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              (fun h => hj (Fin.ext h))
            have hilt : i.val < n := lt_trans hij hjlt
            exact ⟨(⟨i.val, hilt⟩, ⟨j.val, hjlt⟩), hij, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        · rintro (⟨⟨i', j'⟩, hlt, heq⟩ | ⟨i', heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hlt
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact i'.isLt
      have hdisj : Disjoint ((ltPairs n).map f) (univ.map g) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_map, f, g] at hp1 hp2
        obtain ⟨q, _, rfl⟩ := hp1
        obtain ⟨i, _, hi⟩ := hp2
        have h2 := congrArg Prod.snd hi
        exact Fin.castSucc_ne_last q.2 h2.symm
      rw [hunion, card_union_of_disjoint hdisj, card_map, card_map, card_univ, Fintype.card_fin]
    rw [hcard, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-! ### Integer array directions and 4-cell switches -/

/-- Embed an integer `a × b × c` array into `Arr a b c`. -/
def toArr {a b c : ℕ} (g : Cell a b c → ℤ) : Arr a b c :=
  fun p => (g p : ℝ)

theorem toArr_neg {a b c : ℕ} (g : Cell a b c → ℤ) : toArr (-g) = -toArr g := by
  funext p; simp [toArr]

/-- Point indicator in `Cell a b c → ℤ`. -/
def unitCell {a b c : ℕ} (p : Cell a b c) : Cell a b c → ℤ :=
  fun q => if q = p then 1 else 0

theorem frob_unitCell {a b c : ℕ} (v : Arr a b c) (p : Cell a b c) :
    frob v (toArr (unitCell p)) = v p := by
  unfold frob toArr unitCell
  simp

/-- Switch exchanging axis-1 labels `i₁, i₂` between `(j₁, k₁)` and `(j₂, k₂)`. -/
def switchA {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) : Cell a b c → ℤ :=
  unitCell (i₁, j₁, k₁) + unitCell (i₂, j₂, k₂) - unitCell (i₁, j₂, k₂) - unitCell (i₂, j₁, k₁)

/-- Switch exchanging axis-2 labels `j₁, j₂` between `(i₁, k₁)` and `(i₂, k₂)`. -/
def switchB {a b c : ℕ} (j₁ j₂ : Fin b) (i₁ i₂ : Fin a) (k₁ k₂ : Fin c) : Cell a b c → ℤ :=
  unitCell (i₁, j₁, k₁) + unitCell (i₂, j₂, k₂) - unitCell (i₁, j₂, k₁) - unitCell (i₂, j₁, k₂)

/-- Switch exchanging axis-3 labels `k₁, k₂` between `(i₁, j₁)` and `(i₂, j₂)`. -/
def switchC {a b c : ℕ} (k₁ k₂ : Fin c) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) : Cell a b c → ℤ :=
  unitCell (i₁, j₁, k₁) + unitCell (i₂, j₂, k₂) - unitCell (i₁, j₁, k₂) - unitCell (i₂, j₂, k₁)

theorem frob_switchA {a b c : ℕ} (v : Arr a b c) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    frob v (toArr (switchA i₁ i₂ j₁ j₂ k₁ k₂)) =
      v (i₁, j₁, k₁) + v (i₂, j₂, k₂) - v (i₁, j₂, k₂) - v (i₂, j₁, k₁) := by
  have h : toArr (switchA i₁ i₂ j₁ j₂ k₁ k₂) =
      toArr (unitCell (i₁, j₁, k₁)) + toArr (unitCell (i₂, j₂, k₂)) -
      toArr (unitCell (i₁, j₂, k₂)) - toArr (unitCell (i₂, j₁, k₁)) := by
    funext p; simp [toArr, switchA]
  rw [h]
  simp only [frob, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  change frob v (toArr (unitCell (i₁, j₁, k₁))) + frob v (toArr (unitCell (i₂, j₂, k₂))) -
    frob v (toArr (unitCell (i₁, j₂, k₂))) - frob v (toArr (unitCell (i₂, j₁, k₁))) = _
  simp only [frob_unitCell]

theorem frob_switchB {a b c : ℕ} (v : Arr a b c) (j₁ j₂ : Fin b) (i₁ i₂ : Fin a) (k₁ k₂ : Fin c) :
    frob v (toArr (switchB j₁ j₂ i₁ i₂ k₁ k₂)) =
      v (i₁, j₁, k₁) + v (i₂, j₂, k₂) - v (i₁, j₂, k₁) - v (i₂, j₁, k₂) := by
  have h : toArr (switchB j₁ j₂ i₁ i₂ k₁ k₂) =
      toArr (unitCell (i₁, j₁, k₁)) + toArr (unitCell (i₂, j₂, k₂)) -
      toArr (unitCell (i₁, j₂, k₁)) - toArr (unitCell (i₂, j₁, k₂)) := by
    funext p; simp [toArr, switchB]
  rw [h]
  simp only [frob, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  change frob v (toArr (unitCell (i₁, j₁, k₁))) + frob v (toArr (unitCell (i₂, j₂, k₂))) -
    frob v (toArr (unitCell (i₁, j₂, k₁))) - frob v (toArr (unitCell (i₂, j₁, k₂))) = _
  simp only [frob_unitCell]

theorem frob_switchC {a b c : ℕ} (v : Arr a b c) (k₁ k₂ : Fin c) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    frob v (toArr (switchC k₁ k₂ i₁ i₂ j₁ j₂)) =
      v (i₁, j₁, k₁) + v (i₂, j₂, k₂) - v (i₁, j₁, k₂) - v (i₂, j₂, k₁) := by
  have h : toArr (switchC k₁ k₂ i₁ i₂ j₁ j₂) =
      toArr (unitCell (i₁, j₁, k₁)) + toArr (unitCell (i₂, j₂, k₂)) -
      toArr (unitCell (i₁, j₁, k₂)) - toArr (unitCell (i₂, j₂, k₁)) := by
    funext p; simp [toArr, switchC]
  rw [h]
  simp only [frob, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  change frob v (toArr (unitCell (i₁, j₁, k₁))) + frob v (toArr (unitCell (i₂, j₂, k₂))) -
    frob v (toArr (unitCell (i₁, j₁, k₂))) - frob v (toArr (unitCell (i₂, j₂, k₁))) = _
  simp only [frob_unitCell]

/-! ### The three flattened lists and their outer-product quadratic forms -/

/-- Index set of axis-1 rectangle switches (`a × (bc)` chart). -/
def idxA (a b c : ℕ) : Finset ((Fin a × Fin a) × (Fin (b * c) × Fin (b * c))) :=
  ltPairs a ×ˢ ltPairs (b * c)

/-- Index set of axis-2 rectangle switches (`b × (ac)` chart). -/
def idxB (a b c : ℕ) : Finset ((Fin b × Fin b) × (Fin (a * c) × Fin (a * c))) :=
  ltPairs b ×ˢ ltPairs (a * c)

/-- Index set of axis-3 rectangle switches (`c × (ab)` chart). -/
def idxC (a b c : ℕ) : Finset ((Fin c × Fin c) × (Fin (a * b) × Fin (a * b))) :=
  ltPairs c ×ˢ ltPairs (a * b)

theorem card_idxA (a b c : ℕ) : (idxA a b c).card = a.choose 2 * (b * c).choose 2 := by
  simp [idxA, card_ltPairs]

theorem card_idxB (a b c : ℕ) : (idxB a b c).card = b.choose 2 * (a * c).choose 2 := by
  simp [idxB, card_ltPairs]

theorem card_idxC (a b c : ℕ) : (idxC a b c).card = c.choose 2 * (a * b).choose 2 := by
  simp [idxC, card_ltPairs]

/-- Total number of sign pairs across the three lists with multiplicities retained (`s_+`). -/
def sPlus (a b c : ℕ) : ℕ :=
  a.choose 2 * (b * c).choose 2 + b.choose 2 * (a * c).choose 2 + c.choose 2 * (a * b).choose 2

/-- Direction vector of an element of `idxA`. -/
def dirA {a b c : ℕ} (x : (Fin a × Fin a) × (Fin (b * c) × Fin (b * c))) : Cell a b c → ℤ :=
  let q₁ := finProdFinEquiv.symm x.2.1
  let q₂ := finProdFinEquiv.symm x.2.2
  switchA x.1.1 x.1.2 q₁.1 q₂.1 q₁.2 q₂.2

/-- Direction vector of an element of `idxB`. -/
def dirB {a b c : ℕ} (x : (Fin b × Fin b) × (Fin (a * c) × Fin (a * c))) : Cell a b c → ℤ :=
  let q₁ := finProdFinEquiv.symm x.2.1
  let q₂ := finProdFinEquiv.symm x.2.2
  switchB x.1.1 x.1.2 q₁.1 q₂.1 q₁.2 q₂.2

/-- Direction vector of an element of `idxC`. -/
def dirC {a b c : ℕ} (x : (Fin c × Fin c) × (Fin (a * b) × Fin (a * b))) : Cell a b c → ℤ :=
  let q₁ := finProdFinEquiv.symm x.2.1
  let q₂ := finProdFinEquiv.symm x.2.2
  switchC x.1.1 x.1.2 q₁.1 q₂.1 q₁.2 q₂.2

/-- Outer-product quadratic form for list A. -/
def quadA (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ x ∈ idxA a b c, frob v (toArr (dirA x)) ^ 2

/-- Outer-product quadratic form for list B. -/
def quadB (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ x ∈ idxB a b c, frob v (toArr (dirB x)) ^ 2

/-- Outer-product quadratic form for list C. -/
def quadC (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ x ∈ idxC a b c, frob v (toArr (dirC x)) ^ 2

/-- Combined outer-product quadratic form with multiplicities retained. -/
def quadPlus (a b c : ℕ) (v : Arr a b c) : ℝ :=
  quadA a b c v + quadB a b c v + quadC a b c v

private theorem sum_finProd {m n : ℕ} (f : Fin m → Fin n → ℝ) :
    ∑ r : Fin (m * n), f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 =
      ∑ i : Fin m, ∑ j : Fin n, f i j := by
  calc ∑ r : Fin (m * n), f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
      = ∑ p : Fin m × Fin n, f p.1 p.2 :=
          Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    _ = ∑ i : Fin m, ∑ j : Fin n, f i j := Fintype.sum_prod_type _

private theorem quadA_formula (a b c : ℕ) (v : Arr a b c) :
    quadA a b c v =
      (a : ℝ) * ((b : ℝ) * (c : ℝ)) * frob v v -
      (a : ℝ) * (∑ i : Fin a, (∑ j : Fin b, ∑ k : Fin c, v (i, j, k)) ^ 2) -
      ((b : ℝ) * (c : ℝ)) * (∑ j : Fin b, ∑ k : Fin c, (∑ i : Fin a, v (i, j, k)) ^ 2) +
      (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k)) ^ 2 := by
  unfold quadA idxA
  rw [sum_product]
  let w : Fin a → Fin (b * c) → ℝ := fun i r =>
    v (i, (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)
  have hrew : ∑ p ∈ ltPairs a, ∑ q ∈ ltPairs (b * c), frob v (toArr (dirA (p, q))) ^ 2 =
      ∑ p ∈ ltPairs a, ∑ q ∈ ltPairs (b * c),
        (w p.1 q.1 + w p.2 q.2 - w p.1 q.2 - w p.2 q.1) ^ 2 :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp [dirA, frob_switchA, w]
  rw [hrew]
  unfold ltPairs
  rw [rect_quad_sum w]
  have h1 : ∀ i : Fin a, ∑ r : Fin (b * c), w i r ^ 2 = ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 :=
    fun i => sum_finProd (fun j k => v (i, j, k) ^ 2)
  have h2 : ∀ i : Fin a, ∑ r : Fin (b * c), w i r = ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) :=
    fun i => sum_finProd (fun j k => v (i, j, k))
  have h3 : ∑ r : Fin (b * c), (∑ i : Fin a, w i r) ^ 2 =
      ∑ j : Fin b, ∑ k : Fin c, (∑ i : Fin a, v (i, j, k)) ^ 2 :=
    sum_finProd (fun j k => (∑ i : Fin a, v (i, j, k)) ^ 2)
  simp_rw [h1, h2]
  rw [h3, frob_self_eq_sum_sq, Fintype.sum_prod_type]
  have hsum : ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2 =
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 :=
    sum_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hsum]
  push_cast
  ring

private theorem quadB_formula (a b c : ℕ) (v : Arr a b c) :
    quadB a b c v =
      (b : ℝ) * ((a : ℝ) * (c : ℝ)) * frob v v -
      (b : ℝ) * (∑ j : Fin b, (∑ i : Fin a, ∑ k : Fin c, v (i, j, k)) ^ 2) -
      ((a : ℝ) * (c : ℝ)) * (∑ i : Fin a, ∑ k : Fin c, (∑ j : Fin b, v (i, j, k)) ^ 2) +
      (∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, v (i, j, k)) ^ 2 := by
  unfold quadB idxB
  rw [sum_product]
  let w : Fin b → Fin (a * c) → ℝ := fun j r =>
    v ((finProdFinEquiv.symm r).1, j, (finProdFinEquiv.symm r).2)
  have hrew : ∑ p ∈ ltPairs b, ∑ q ∈ ltPairs (a * c), frob v (toArr (dirB (p, q))) ^ 2 =
      ∑ p ∈ ltPairs b, ∑ q ∈ ltPairs (a * c),
        (w p.1 q.1 + w p.2 q.2 - w p.1 q.2 - w p.2 q.1) ^ 2 :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp only [dirB, frob_switchB, w]; ring
  rw [hrew]
  unfold ltPairs
  rw [rect_quad_sum w]
  have h1 : ∀ j : Fin b, ∑ r : Fin (a * c), w j r ^ 2 = ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) ^ 2 :=
    fun j => sum_finProd (fun i k => v (i, j, k) ^ 2)
  have h2 : ∀ j : Fin b, ∑ r : Fin (a * c), w j r = ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) :=
    fun j => sum_finProd (fun i k => v (i, j, k))
  have h3 : ∑ r : Fin (a * c), (∑ j : Fin b, w j r) ^ 2 =
      ∑ i : Fin a, ∑ k : Fin c, (∑ j : Fin b, v (i, j, k)) ^ 2 :=
    sum_finProd (fun i k => (∑ j : Fin b, v (i, j, k)) ^ 2)
  simp_rw [h1, h2]
  rw [h3, frob_self_eq_sum_sq, Fintype.sum_prod_type]
  have hsum : ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2 =
      ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) ^ 2 := by
    calc ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2
        = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 :=
            sum_congr rfl fun i _ => Fintype.sum_prod_type _
      _ = ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) ^ 2 := sum_comm
  rw [hsum]
  push_cast
  ring

private theorem quadC_formula (a b c : ℕ) (v : Arr a b c) :
    quadC a b c v =
      (c : ℝ) * ((a : ℝ) * (b : ℝ)) * frob v v -
      (c : ℝ) * (∑ k : Fin c, (∑ i : Fin a, ∑ j : Fin b, v (i, j, k)) ^ 2) -
      ((a : ℝ) * (b : ℝ)) * (∑ i : Fin a, ∑ j : Fin b, (∑ k : Fin c, v (i, j, k)) ^ 2) +
      (∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, v (i, j, k)) ^ 2 := by
  unfold quadC idxC
  rw [sum_product]
  let w : Fin c → Fin (a * b) → ℝ := fun k r =>
    v ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2, k)
  have hrew : ∑ p ∈ ltPairs c, ∑ q ∈ ltPairs (a * b), frob v (toArr (dirC (p, q))) ^ 2 =
      ∑ p ∈ ltPairs c, ∑ q ∈ ltPairs (a * b),
        (w p.1 q.1 + w p.2 q.2 - w p.1 q.2 - w p.2 q.1) ^ 2 :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp only [dirC, frob_switchC, w]; ring
  rw [hrew]
  unfold ltPairs
  rw [rect_quad_sum w]
  have h1 : ∀ k : Fin c, ∑ r : Fin (a * b), w k r ^ 2 = ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) ^ 2 :=
    fun k => sum_finProd (fun i j => v (i, j, k) ^ 2)
  have h2 : ∀ k : Fin c, ∑ r : Fin (a * b), w k r = ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) :=
    fun k => sum_finProd (fun i j => v (i, j, k))
  have h3 : ∑ r : Fin (a * b), (∑ k : Fin c, w k r) ^ 2 =
      ∑ i : Fin a, ∑ j : Fin b, (∑ k : Fin c, v (i, j, k)) ^ 2 :=
    sum_finProd (fun i j => (∑ k : Fin c, v (i, j, k)) ^ 2)
  simp_rw [h1, h2]
  rw [h3, frob_self_eq_sum_sq, Fintype.sum_prod_type]
  have hsum : ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2 =
      ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) ^ 2 := by
    calc ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2
        = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 :=
            sum_congr rfl fun i _ => Fintype.sum_prod_type _
      _ = ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b, v (i, j, k) ^ 2 :=
            sum_congr rfl fun i _ => sum_comm
      _ = ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) ^ 2 := sum_comm
  rw [hsum]
  push_cast
  ring

theorem quadA_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadA a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vab_le_oneWayKer a b c hv
  rw [quadA_formula]
  simp only [hk.1, hv.2.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadA_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadA a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vac_le_oneWayKer a b c hv
  rw [quadA_formula]
  simp only [hk.1, hv.2.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadA_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadA a b c v = 0 := by
  unfold quadA
  refine sum_eq_zero fun x _ => ?_
  simp only [dirA, frob_switchA]
  rw [hv.1 x.1.1 x.1.2, hv.1 x.1.1 x.1.2]
  ring

theorem quadA_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadA a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vabc_le_oneWayKer a b c hv
  rw [quadA_formula]
  simp only [hk.1, hv.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadB_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadB a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vab_le_oneWayKer a b c hv
  rw [quadB_formula]
  simp only [hk.2.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadB_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadB a b c v = 0 := by
  unfold quadB
  refine sum_eq_zero fun x _ => ?_
  simp only [dirB, frob_switchB]
  rw [hv.1 _ x.1.1 x.1.2, hv.1 _ x.1.1 x.1.2]
  ring

theorem quadB_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadB a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vbc_le_oneWayKer a b c hv
  rw [quadB_formula]
  simp only [hk.2.1, hv.2.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadB_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadB a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vabc_le_oneWayKer a b c hv
  rw [quadB_formula]
  simp only [hk.2.1, hv.2.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadC_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadC a b c v = 0 := by
  unfold quadC
  refine sum_eq_zero fun x _ => ?_
  simp only [dirC, frob_switchC]
  rw [hv.1 _ _ x.1.1 x.1.2, hv.1 _ _ x.1.1 x.1.2]
  ring

theorem quadC_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadC a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vac_le_oneWayKer a b c hv
  rw [quadC_formula]
  simp only [hk.2.2, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadC_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadC a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vbc_le_oneWayKer a b c hv
  rw [quadC_formula]
  simp only [hk.2.2, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadC_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadC a b c v = (a : ℝ) * b * c * frob v v := by
  have hk := Vabc_le_oneWayKer a b c hv
  rw [quadC_formula]
  simp only [hk.2.2, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

theorem quadPlus_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadPlus a b c v = 2 * (a : ℝ) * b * c * frob v v := by
  unfold quadPlus
  rw [quadA_on_Vab hv, quadB_on_Vab hv, quadC_on_Vab hv]; ring

theorem quadPlus_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadPlus a b c v = 2 * (a : ℝ) * b * c * frob v v := by
  unfold quadPlus
  rw [quadA_on_Vac hv, quadB_on_Vac hv, quadC_on_Vac hv]; ring

theorem quadPlus_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadPlus a b c v = 2 * (a : ℝ) * b * c * frob v v := by
  unfold quadPlus
  rw [quadA_on_Vbc hv, quadB_on_Vbc hv, quadC_on_Vbc hv]; ring

theorem quadPlus_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadPlus a b c v = 3 * (a : ℝ) * b * c * frob v v := by
  unfold quadPlus
  rw [quadA_on_Vabc hv, quadB_on_Vabc hv, quadC_on_Vabc hv]; ring

/-! ### The three duplicate (slice-switch) families -/

/-- Index set of `a × b` switches inside fixed `c`-slices. -/
def dupAB (a b c : ℕ) : Finset ((Fin a × Fin a) × (Fin b × Fin b) × Fin c) :=
  ltPairs a ×ˢ ltPairs b ×ˢ univ

/-- Index set of `a × c` switches inside fixed `b`-slices. -/
def dupAC (a b c : ℕ) : Finset ((Fin a × Fin a) × (Fin c × Fin c) × Fin b) :=
  ltPairs a ×ˢ ltPairs c ×ˢ univ

/-- Index set of `b × c` switches inside fixed `a`-slices. -/
def dupBC (a b c : ℕ) : Finset ((Fin b × Fin b) × (Fin c × Fin c) × Fin a) :=
  ltPairs b ×ˢ ltPairs c ×ˢ univ

theorem card_dupAB (a b c : ℕ) : (dupAB a b c).card = c * a.choose 2 * b.choose 2 := by
  simp only [dupAB, card_product, card_ltPairs, card_univ, Fintype.card_fin]
  ring

theorem card_dupAC (a b c : ℕ) : (dupAC a b c).card = b * a.choose 2 * c.choose 2 := by
  simp only [dupAC, card_product, card_ltPairs, card_univ, Fintype.card_fin]
  ring

theorem card_dupBC (a b c : ℕ) : (dupBC a b c).card = a * b.choose 2 * c.choose 2 := by
  simp only [dupBC, card_product, card_ltPairs, card_univ, Fintype.card_fin]
  ring

def dirDupAB {a b c : ℕ} (x : (Fin a × Fin a) × (Fin b × Fin b) × Fin c) : Cell a b c → ℤ :=
  switchA x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2 x.2.2

def dirDupAC {a b c : ℕ} (x : (Fin a × Fin a) × (Fin c × Fin c) × Fin b) : Cell a b c → ℤ :=
  switchA x.1.1 x.1.2 x.2.2 x.2.2 x.2.1.1 x.2.1.2

def dirDupBC {a b c : ℕ} (x : (Fin b × Fin b) × (Fin c × Fin c) × Fin a) : Cell a b c → ℤ :=
  switchB x.1.1 x.1.2 x.2.2 x.2.2 x.2.1.1 x.2.1.2

def quadDupAB (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ x ∈ dupAB a b c, frob v (toArr (dirDupAB x)) ^ 2

def quadDupAC (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ x ∈ dupAC a b c, frob v (toArr (dirDupAC x)) ^ 2

def quadDupBC (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ x ∈ dupBC a b c, frob v (toArr (dirDupBC x)) ^ 2

theorem quadDupAB_formula (a b c : ℕ) (v : Arr a b c) :
    quadDupAB a b c v = ∑ k : Fin c,
      ((a : ℝ) * (b : ℝ) * (∑ i : Fin a, ∑ j : Fin b, v (i, j, k) ^ 2) -
       (a : ℝ) * (∑ i : Fin a, (∑ j : Fin b, v (i, j, k)) ^ 2) -
       (b : ℝ) * (∑ j : Fin b, (∑ i : Fin a, v (i, j, k)) ^ 2) +
       (∑ i : Fin a, ∑ j : Fin b, v (i, j, k)) ^ 2) := by
  unfold quadDupAB dupAB
  rw [sum_product]
  simp_rw [sum_product]
  have hswap : ∀ p : Fin a × Fin a,
      ∑ q ∈ ltPairs b, ∑ k : Fin c, frob v (toArr (dirDupAB (p, q, k))) ^ 2 =
      ∑ k : Fin c, ∑ q ∈ ltPairs b, frob v (toArr (dirDupAB (p, q, k))) ^ 2 :=
    fun _ => sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hrw : ∑ p ∈ ltPairs a, ∑ q ∈ ltPairs b, frob v (toArr (dirDupAB (p, q, k))) ^ 2 =
      ∑ p ∈ ltPairs a, ∑ q ∈ ltPairs b,
        (v (p.1, q.1, k) + v (p.2, q.2, k) - v (p.1, q.2, k) - v (p.2, q.1, k)) ^ 2 :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp [dirDupAB, frob_switchA]
  rw [hrw]
  unfold ltPairs
  exact rect_quad_sum (fun i j => v (i, j, k))

theorem quadDupAC_formula (a b c : ℕ) (v : Arr a b c) :
    quadDupAC a b c v = ∑ j : Fin b,
      ((a : ℝ) * (c : ℝ) * (∑ i : Fin a, ∑ k : Fin c, v (i, j, k) ^ 2) -
       (a : ℝ) * (∑ i : Fin a, (∑ k : Fin c, v (i, j, k)) ^ 2) -
       (c : ℝ) * (∑ k : Fin c, (∑ i : Fin a, v (i, j, k)) ^ 2) +
       (∑ i : Fin a, ∑ k : Fin c, v (i, j, k)) ^ 2) := by
  unfold quadDupAC dupAC
  rw [sum_product]
  simp_rw [sum_product]
  have hswap : ∀ p : Fin a × Fin a,
      ∑ q ∈ ltPairs c, ∑ j : Fin b, frob v (toArr (dirDupAC (p, q, j))) ^ 2 =
      ∑ j : Fin b, ∑ q ∈ ltPairs c, frob v (toArr (dirDupAC (p, q, j))) ^ 2 :=
    fun _ => sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hrw : ∑ p ∈ ltPairs a, ∑ q ∈ ltPairs c, frob v (toArr (dirDupAC (p, q, j))) ^ 2 =
      ∑ p ∈ ltPairs a, ∑ q ∈ ltPairs c,
        (v (p.1, j, q.1) + v (p.2, j, q.2) - v (p.1, j, q.2) - v (p.2, j, q.1)) ^ 2 :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp [dirDupAC, frob_switchA]
  rw [hrw]
  unfold ltPairs
  exact rect_quad_sum (fun i k => v (i, j, k))

theorem quadDupBC_formula (a b c : ℕ) (v : Arr a b c) :
    quadDupBC a b c v = ∑ i : Fin a,
      ((b : ℝ) * (c : ℝ) * (∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2) -
       (b : ℝ) * (∑ j : Fin b, (∑ k : Fin c, v (i, j, k)) ^ 2) -
       (c : ℝ) * (∑ k : Fin c, (∑ j : Fin b, v (i, j, k)) ^ 2) +
       (∑ j : Fin b, ∑ k : Fin c, v (i, j, k)) ^ 2) := by
  unfold quadDupBC dupBC
  rw [sum_product]
  simp_rw [sum_product]
  have hswap : ∀ p : Fin b × Fin b,
      ∑ q ∈ ltPairs c, ∑ i : Fin a, frob v (toArr (dirDupBC (p, q, i))) ^ 2 =
      ∑ i : Fin a, ∑ q ∈ ltPairs c, frob v (toArr (dirDupBC (p, q, i))) ^ 2 :=
    fun _ => sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hrw : ∑ p ∈ ltPairs b, ∑ q ∈ ltPairs c, frob v (toArr (dirDupBC (p, q, i))) ^ 2 =
      ∑ p ∈ ltPairs b, ∑ q ∈ ltPairs c,
        (v (i, p.1, q.1) + v (i, p.2, q.2) - v (i, p.1, q.2) - v (i, p.2, q.1)) ^ 2 :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp only [dirDupBC, frob_switchB]; ring
  rw [hrw]
  unfold ltPairs
  exact rect_quad_sum (fun j k => v (i, j, k))

private theorem sum_k_i_j_sq {a b c : ℕ} (v : Arr a b c) :
    ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) ^ 2 = frob v v := by
  rw [frob_self_eq_sum_sq, Fintype.sum_prod_type]
  calc ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) ^ 2
      = ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b, v (i, j, k) ^ 2 := sum_comm
    _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2 :=
        sum_congr rfl fun i _ => (Fintype.sum_prod_type (fun p : Fin b × Fin c => v (i, p.1, p.2) ^ 2)).symm

private theorem sum_j_i_k_sq {a b c : ℕ} (v : Arr a b c) :
    ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) ^ 2 = frob v v := by
  rw [frob_self_eq_sum_sq, Fintype.sum_prod_type]
  calc ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) ^ 2
      = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 := sum_comm
    _ = ∑ i : Fin a, ∑ p : Fin b × Fin c, v (i, p.1, p.2) ^ 2 :=
        sum_congr rfl fun i _ => (Fintype.sum_prod_type (fun p : Fin b × Fin c => v (i, p.1, p.2) ^ 2)).symm

private theorem sum_i_j_k_sq {a b c : ℕ} (v : Arr a b c) :
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) ^ 2 = frob v v := by
  rw [frob_self_eq_sum_sq, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => (Fintype.sum_prod_type (fun p : Fin b × Fin c => v (i, p.1, p.2) ^ 2)).symm

theorem quadDupAB_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadDupAB a b c v = (a : ℝ) * b * frob v v := by
  rw [quadDupAB_formula]
  simp only [hv.2.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero,
    ← mul_sum, sum_k_i_j_sq]

theorem quadDupAB_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadDupAB a b c v = 0 := by
  unfold quadDupAB
  refine sum_eq_zero fun x _ => ?_
  simp only [dirDupAB, frob_switchA]
  rw [hv.1 _ x.2.1.1 x.2.1.2, hv.1 _ x.2.1.1 x.2.1.2]; ring

theorem quadDupAB_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadDupAB a b c v = 0 := by
  unfold quadDupAB
  refine sum_eq_zero fun x _ => ?_
  simp only [dirDupAB, frob_switchA]
  rw [hv.1 x.1.1 x.1.2, hv.1 x.1.1 x.1.2]; ring

theorem quadDupAB_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadDupAB a b c v = (a : ℝ) * b * frob v v := by
  rw [quadDupAB_formula]
  simp only [hv.1, hv.2.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero,
    ← mul_sum, sum_k_i_j_sq]

theorem quadDupAC_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadDupAC a b c v = 0 := by
  unfold quadDupAC
  refine sum_eq_zero fun x _ => ?_
  simp only [dirDupAC, frob_switchA]
  rw [hv.1 _ _ x.2.1.1 x.2.1.2, hv.1 _ _ x.2.1.1 x.2.1.2]; ring

theorem quadDupAC_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadDupAC a b c v = (a : ℝ) * c * frob v v := by
  rw [quadDupAC_formula]
  simp only [hv.2.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero,
    ← mul_sum, sum_j_i_k_sq]

theorem quadDupAC_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadDupAC a b c v = 0 := by
  unfold quadDupAC
  refine sum_eq_zero fun x _ => ?_
  simp only [dirDupAC, frob_switchA]
  rw [hv.1 x.1.1 x.1.2, hv.1 x.1.1 x.1.2]; ring

theorem quadDupAC_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadDupAC a b c v = (a : ℝ) * c * frob v v := by
  rw [quadDupAC_formula]
  simp only [hv.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero,
    ← mul_sum, sum_j_i_k_sq]

theorem quadDupBC_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadDupBC a b c v = 0 := by
  unfold quadDupBC
  refine sum_eq_zero fun x _ => ?_
  simp only [dirDupBC, frob_switchB]
  rw [hv.1 _ _ x.2.1.1 x.2.1.2, hv.1 _ _ x.2.1.1 x.2.1.2]; ring

theorem quadDupBC_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadDupBC a b c v = 0 := by
  unfold quadDupBC
  refine sum_eq_zero fun x _ => ?_
  simp only [dirDupBC, frob_switchB]
  rw [hv.1 _ x.1.1 x.1.2, hv.1 _ x.1.1 x.1.2]; ring

theorem quadDupBC_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadDupBC a b c v = (b : ℝ) * c * frob v v := by
  rw [quadDupBC_formula]
  simp only [hv.2.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero,
    ← mul_sum, sum_i_j_k_sq]

theorem quadDupBC_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadDupBC a b c v = (b : ℝ) * c * frob v v := by
  rw [quadDupBC_formula]
  simp only [hv.2.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero,
    ← mul_sum, sum_i_j_k_sq]

/-! ### Unsigned directions, exact multiplicity classification, and deduplication -/

/-- The unsigned direction (sign pair) `{g, -g}`. -/
def unsigned {a b c : ℕ} (g : Cell a b c → ℤ) : Finset (Cell a b c → ℤ) :=
  {g, -g}

theorem unsigned_neg {a b c : ℕ} (g : Cell a b c → ℤ) : unsigned (-g) = unsigned g := by
  simp [unsigned, Finset.pair_comm]

theorem unsigned_eq_iff {a b c : ℕ} {g h : Cell a b c → ℤ} :
    unsigned g = unsigned h ↔ g = h ∨ g = -h := by
  constructor
  · intro heq
    have hm : g ∈ unsigned h := heq ▸ mem_insert_self g {-g}
    simp only [unsigned, mem_insert, mem_singleton] at hm
    exact hm
  · rintro (rfl | rfl)
    · rfl
    · exact unsigned_neg h

/-- Support of an integer array direction. -/
def dirSupp {a b c : ℕ} (g : Cell a b c → ℤ) : Finset (Cell a b c) :=
  univ.filter fun p => g p ≠ 0

theorem dirSupp_neg {a b c : ℕ} (g : Cell a b c → ℤ) : dirSupp (-g) = dirSupp g := by
  ext p; simp [dirSupp]

theorem switchA_apply_eq {a b c : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b} {k₁ k₂ : Fin c}
    (hi : i₁ ≠ i₂) (hjk : (j₁, k₁) ≠ (j₂, k₂)) :
    switchA i₁ i₂ j₁ j₂ k₁ k₂ (i₁, j₁, k₁) = 1 ∧
    switchA i₁ i₂ j₁ j₂ k₁ k₂ (i₂, j₂, k₂) = 1 ∧
    switchA i₁ i₂ j₁ j₂ k₁ k₂ (i₁, j₂, k₂) = -1 ∧
    switchA i₁ i₂ j₁ j₂ k₁ k₂ (i₂, j₁, k₁) = -1 := by
  have h12 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h => hi (congrArg Prod.fst h)
  have h13 : (i₁, j₁, k₁) ≠ (i₁, j₂, k₂) := fun h => hjk (congrArg Prod.snd h)
  have h14 : (i₁, j₁, k₁) ≠ (i₂, j₁, k₁) := fun h => hi (congrArg Prod.fst h)
  have h23 : (i₂, j₂, k₂) ≠ (i₁, j₂, k₂) := fun h => hi (congrArg Prod.fst h).symm
  have h24 : (i₂, j₂, k₂) ≠ (i₂, j₁, k₁) := fun h => hjk (congrArg Prod.snd h).symm
  have h34 : (i₁, j₂, k₂) ≠ (i₂, j₁, k₁) := fun h => hi (congrArg Prod.fst h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [switchA, unitCell, h12, h13, h14, h23, h24, h34,
      h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]

theorem switchA_supp {a b c : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b} {k₁ k₂ : Fin c}
    (hi : i₁ ≠ i₂) (hjk : (j₁, k₁) ≠ (j₂, k₂)) :
    dirSupp (switchA i₁ i₂ j₁ j₂ k₁ k₂) =
      {(i₁, j₁, k₁), (i₂, j₂, k₂), (i₁, j₂, k₂), (i₂, j₁, k₁)} := by
  have hv := switchA_apply_eq hi hjk
  ext p
  simp only [dirSupp, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hp
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    apply hp
    simp [switchA, unitCell, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl | rfl)
    · rw [hv.1]; decide
    · rw [hv.2.1]; decide
    · rw [hv.2.2.1]; decide
    · rw [hv.2.2.2]; decide

theorem switchB_apply_eq {a b c : ℕ} {j₁ j₂ : Fin b} {i₁ i₂ : Fin a} {k₁ k₂ : Fin c}
    (hj : j₁ ≠ j₂) (hik : (i₁, k₁) ≠ (i₂, k₂)) :
    switchB j₁ j₂ i₁ i₂ k₁ k₂ (i₁, j₁, k₁) = 1 ∧
    switchB j₁ j₂ i₁ i₂ k₁ k₂ (i₂, j₂, k₂) = 1 ∧
    switchB j₁ j₂ i₁ i₂ k₁ k₂ (i₁, j₂, k₁) = -1 ∧
    switchB j₁ j₂ i₁ i₂ k₁ k₂ (i₂, j₁, k₂) = -1 := by
  have h12 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h => hj (congrArg (fun p => p.2.1) h)
  have h13 : (i₁, j₁, k₁) ≠ (i₁, j₂, k₁) := fun h => hj (congrArg (fun p => p.2.1) h)
  have h14 : (i₁, j₁, k₁) ≠ (i₂, j₁, k₂) := fun h =>
    hik (Prod.ext (congrArg (fun p : Cell a b c => p.1) h) (congrArg (fun p : Cell a b c => p.2.2) h))
  have h23 : (i₂, j₂, k₂) ≠ (i₁, j₂, k₁) := fun h =>
    hik (Prod.ext (congrArg (fun p : Cell a b c => p.1) h).symm (congrArg (fun p : Cell a b c => p.2.2) h).symm)
  have h24 : (i₂, j₂, k₂) ≠ (i₂, j₁, k₂) := fun h => hj (congrArg (fun p => p.2.1) h).symm
  have h34 : (i₁, j₂, k₁) ≠ (i₂, j₁, k₂) := fun h => hj (congrArg (fun p => p.2.1) h).symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [switchB, unitCell, h12, h13, h14, h23, h24, h34,
      h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]

theorem switchB_supp {a b c : ℕ} {j₁ j₂ : Fin b} {i₁ i₂ : Fin a} {k₁ k₂ : Fin c}
    (hj : j₁ ≠ j₂) (hik : (i₁, k₁) ≠ (i₂, k₂)) :
    dirSupp (switchB j₁ j₂ i₁ i₂ k₁ k₂) =
      {(i₁, j₁, k₁), (i₂, j₂, k₂), (i₁, j₂, k₁), (i₂, j₁, k₂)} := by
  have hv := switchB_apply_eq hj hik
  ext p
  simp only [dirSupp, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hp
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    apply hp
    simp [switchB, unitCell, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl | rfl)
    · rw [hv.1]; decide
    · rw [hv.2.1]; decide
    · rw [hv.2.2.1]; decide
    · rw [hv.2.2.2]; decide

theorem switchC_apply_eq {a b c : ℕ} {k₁ k₂ : Fin c} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b}
    (hk : k₁ ≠ k₂) (hij : (i₁, j₁) ≠ (i₂, j₂)) :
    switchC k₁ k₂ i₁ i₂ j₁ j₂ (i₁, j₁, k₁) = 1 ∧
    switchC k₁ k₂ i₁ i₂ j₁ j₂ (i₂, j₂, k₂) = 1 ∧
    switchC k₁ k₂ i₁ i₂ j₁ j₂ (i₁, j₁, k₂) = -1 ∧
    switchC k₁ k₂ i₁ i₂ j₁ j₂ (i₂, j₂, k₁) = -1 := by
  have h12 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h => hk (congrArg (fun p => p.2.2) h)
  have h13 : (i₁, j₁, k₁) ≠ (i₁, j₁, k₂) := fun h => hk (congrArg (fun p => p.2.2) h)
  have h14 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₁) := fun h =>
    hij (Prod.ext (congrArg (fun p : Cell a b c => p.1) h) (congrArg (fun p : Cell a b c => p.2.1) h))
  have h23 : (i₂, j₂, k₂) ≠ (i₁, j₁, k₂) := fun h =>
    hij (Prod.ext (congrArg (fun p : Cell a b c => p.1) h).symm (congrArg (fun p : Cell a b c => p.2.1) h).symm)
  have h24 : (i₂, j₂, k₂) ≠ (i₂, j₂, k₁) := fun h => hk (congrArg (fun p => p.2.2) h).symm
  have h34 : (i₁, j₁, k₂) ≠ (i₂, j₂, k₁) := fun h => hk (congrArg (fun p => p.2.2) h).symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [switchC, unitCell, h12, h13, h14, h23, h24, h34,
      h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]

theorem switchC_supp {a b c : ℕ} {k₁ k₂ : Fin c} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b}
    (hk : k₁ ≠ k₂) (hij : (i₁, j₁) ≠ (i₂, j₂)) :
    dirSupp (switchC k₁ k₂ i₁ i₂ j₁ j₂) =
      {(i₁, j₁, k₁), (i₂, j₂, k₂), (i₁, j₁, k₂), (i₂, j₂, k₁)} := by
  have hv := switchC_apply_eq hk hij
  ext p
  simp only [dirSupp, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hp
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    apply hp
    simp [switchC, unitCell, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl | rfl)
    · rw [hv.1]; decide
    · rw [hv.2.1]; decide
    · rw [hv.2.2.1]; decide
    · rw [hv.2.2.2]; decide

/-- Support size and squared Frobenius norm of any switch in `idxA`, `idxB`, `idxC` are both `4`. -/
theorem switchA_supp_card_and_norm {a b c : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b} {k₁ k₂ : Fin c}
    (hi : i₁ ≠ i₂) (hjk : (j₁, k₁) ≠ (j₂, k₂)) :
    (dirSupp (switchA i₁ i₂ j₁ j₂ k₁ k₂)).card = 4 ∧
    frob (toArr (switchA i₁ i₂ j₁ j₂ k₁ k₂)) (toArr (switchA i₁ i₂ j₁ j₂ k₁ k₂)) = 4 := by
  have hv := switchA_apply_eq hi hjk
  have h12 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h => hi (congrArg Prod.fst h)
  have h13 : (i₁, j₁, k₁) ≠ (i₁, j₂, k₂) := fun h => hjk (congrArg Prod.snd h)
  have h14 : (i₁, j₁, k₁) ≠ (i₂, j₁, k₁) := fun h => hi (congrArg Prod.fst h)
  have h23 : (i₂, j₂, k₂) ≠ (i₁, j₂, k₂) := fun h => hi (congrArg Prod.fst h).symm
  have h24 : (i₂, j₂, k₂) ≠ (i₂, j₁, k₁) := fun h => hjk (congrArg Prod.snd h).symm
  have h34 : (i₁, j₂, k₂) ≠ (i₂, j₁, k₁) := fun h => hi (congrArg Prod.fst h)
  have hsupp := switchA_supp hi hjk
  refine ⟨?_, ?_⟩
  · rw [hsupp]
    simp [h12, h13, h14, h23, h24, h34]
  · rw [frob_switchA]
    simp only [toArr, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    norm_num

theorem switchB_supp_card_and_norm {a b c : ℕ} {j₁ j₂ : Fin b} {i₁ i₂ : Fin a} {k₁ k₂ : Fin c}
    (hj : j₁ ≠ j₂) (hik : (i₁, k₁) ≠ (i₂, k₂)) :
    (dirSupp (switchB j₁ j₂ i₁ i₂ k₁ k₂)).card = 4 ∧
    frob (toArr (switchB j₁ j₂ i₁ i₂ k₁ k₂)) (toArr (switchB j₁ j₂ i₁ i₂ k₁ k₂)) = 4 := by
  have hv := switchB_apply_eq hj hik
  have h12 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h => hj (congrArg (fun p => p.2.1) h)
  have h13 : (i₁, j₁, k₁) ≠ (i₁, j₂, k₁) := fun h => hj (congrArg (fun p => p.2.1) h)
  have h14 : (i₁, j₁, k₁) ≠ (i₂, j₁, k₂) := fun h =>
    hik (Prod.ext (congrArg (fun p : Cell a b c => p.1) h) (congrArg (fun p : Cell a b c => p.2.2) h))
  have h23 : (i₂, j₂, k₂) ≠ (i₁, j₂, k₁) := fun h =>
    hik (Prod.ext (congrArg (fun p : Cell a b c => p.1) h).symm (congrArg (fun p : Cell a b c => p.2.2) h).symm)
  have h24 : (i₂, j₂, k₂) ≠ (i₂, j₁, k₂) := fun h => hj (congrArg (fun p => p.2.1) h).symm
  have h34 : (i₁, j₂, k₁) ≠ (i₂, j₁, k₂) := fun h => hj (congrArg (fun p => p.2.1) h).symm
  have hsupp := switchB_supp hj hik
  refine ⟨?_, ?_⟩
  · rw [hsupp]
    simp [h12, h13, h14, h23, h24, h34]
  · rw [frob_switchB]
    simp only [toArr, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    norm_num

theorem switchC_supp_card_and_norm {a b c : ℕ} {k₁ k₂ : Fin c} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b}
    (hk : k₁ ≠ k₂) (hij : (i₁, j₁) ≠ (i₂, j₂)) :
    (dirSupp (switchC k₁ k₂ i₁ i₂ j₁ j₂)).card = 4 ∧
    frob (toArr (switchC k₁ k₂ i₁ i₂ j₁ j₂)) (toArr (switchC k₁ k₂ i₁ i₂ j₁ j₂)) = 4 := by
  have hv := switchC_apply_eq hk hij
  have h12 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h => hk (congrArg (fun p => p.2.2) h)
  have h13 : (i₁, j₁, k₁) ≠ (i₁, j₁, k₂) := fun h => hk (congrArg (fun p => p.2.2) h)
  have h14 : (i₁, j₁, k₁) ≠ (i₂, j₂, k₁) := fun h =>
    hij (Prod.ext (congrArg (fun p : Cell a b c => p.1) h) (congrArg (fun p : Cell a b c => p.2.1) h))
  have h23 : (i₂, j₂, k₂) ≠ (i₁, j₁, k₂) := fun h =>
    hij (Prod.ext (congrArg (fun p : Cell a b c => p.1) h).symm (congrArg (fun p : Cell a b c => p.2.1) h).symm)
  have h24 : (i₂, j₂, k₂) ≠ (i₂, j₂, k₁) := fun h => hk (congrArg (fun p => p.2.2) h).symm
  have h34 : (i₁, j₁, k₂) ≠ (i₂, j₂, k₁) := fun h => hk (congrArg (fun p => p.2.2) h).symm
  have hsupp := switchC_supp hk hij
  refine ⟨?_, ?_⟩
  · rw [hsupp]
    simp [h12, h13, h14, h23, h24, h34]
  · rw [frob_switchC]
    simp only [toArr, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    norm_num

/-! ### Fast Finset helpers for 4-element supports -/

private theorem quad_pair_eq_pair {α : Type*} [DecidableEq α] (x y : α) :
    ({x, y, x, y} : Finset α) = {x, y} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

private theorem quad_pair_eq_pair' {α : Type*} [DecidableEq α] (x y : α) :
    ({x, y, y, x} : Finset α) = {x, y} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

private theorem quad_const_eq_singleton {α : Type*} [DecidableEq α] (x : α) :
    ({x, x, x, x} : Finset α) = {x} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

private theorem pair_eq_of_lt {α : Type*} [LinearOrder α] {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (h : ({x₁, x₂} : Finset α) = {y₁, y₂}) :
    x₁ = y₁ ∧ x₂ = y₂ := by
  have hx1 : x₁ ∈ ({y₁, y₂} : Finset α) := h ▸ mem_insert_self x₁ {x₂}
  have hx2 : x₂ ∈ ({y₁, y₂} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self x₂)
  simp only [mem_insert, mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
  · exact absurd hx (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans hx hy) (lt_irrefl _)
  · exact absurd hx (lt_irrefl _)

/-- A 4-element product `{(x₁, y₁), (x₂, y₂), (x₁, y₂), (x₂, y₁)}` with `x₁ ≠ x₂`, `y₁ ≠ y₂`
has card 4, so it cannot equal a 2-element set `{p, q}`. -/
private theorem ne_of_four_ne_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    {x₁ x₂ : α} {y₁ y₂ : β} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (p q : α × β) :
    ({(x₁, y₁), (x₂, y₂), (x₁, y₂), (x₂, y₁)} : Finset (α × β)) ≠ {p, q} := by
  intro heq
  have h12 : (x₁, y₁) ≠ (x₂, y₂) := fun h => hx (congrArg Prod.fst h)
  have h13 : (x₁, y₁) ≠ (x₁, y₂) := fun h => hy (congrArg Prod.snd h)
  have h14 : (x₁, y₁) ≠ (x₂, y₁) := fun h => hx (congrArg Prod.fst h)
  have h23 : (x₂, y₂) ≠ (x₁, y₂) := fun h => hx (congrArg Prod.fst h).symm
  have h24 : (x₂, y₂) ≠ (x₂, y₁) := fun h => hy (congrArg Prod.snd h).symm
  have h34 : (x₁, y₂) ≠ (x₂, y₁) := fun h => hx (congrArg Prod.fst h)
  have h4 : ({(x₁, y₁), (x₂, y₂), (x₁, y₂), (x₂, y₁)} : Finset (α × β)).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have h2 : ({p, q} : Finset (α × β)).card ≤ 2 := card_le_two
  rw [heq] at h4
  omega

/-! ### Injectivity of unsigned directions within each list -/

theorem unsigned_dirA_injOn (a b c : ℕ) :
    Set.InjOn (fun x => unsigned (dirA (a := a) (b := b) (c := c) x)) (idxA a b c) := by
  intro x hx y hy hxy
  simp only [mem_coe, idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx hy
  have hsupp : dirSupp (dirA x) = dirSupp (dirA y) := by
    rcases unsigned_eq_iff.mp hxy with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchA_supp (ne_of_lt hx.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))
  have hy' := switchA_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
  change dirSupp (dirA x) = _ at hx'
  change dirSupp (dirA y) = _ at hy'
  have h1 : (dirSupp (dirA x)).image Prod.fst = (dirSupp (dirA y)).image Prod.fst := by rw [hsupp]
  rw [hx', hy'] at h1
  simp only [image_insert, image_singleton, quad_pair_eq_pair] at h1
  have h2 : (dirSupp (dirA x)).image (fun p => finProdFinEquiv p.2) =
      (dirSupp (dirA y)).image (fun p => finProdFinEquiv p.2) := by rw [hsupp]
  rw [hx', hy'] at h2
  have hinv : ∀ r : Fin (b * c), finProdFinEquiv (r.divNat, r.modNat) = r :=
    fun r => finProdFinEquiv.apply_symm_apply r
  simp only [image_insert, image_singleton, hinv, quad_pair_eq_pair'] at h2
  obtain ⟨hi1, hi2⟩ := pair_eq_of_lt hx.1 hy.1 h1
  obtain ⟨hq1, hq2⟩ := pair_eq_of_lt hx.2 hy.2 h2
  exact Prod.ext (Prod.ext hi1 hi2) (Prod.ext hq1 hq2)

theorem unsigned_dirB_injOn (a b c : ℕ) :
    Set.InjOn (fun x => unsigned (dirB (a := a) (b := b) (c := c) x)) (idxB a b c) := by
  intro x hx y hy hxy
  simp only [mem_coe, idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx hy
  have hsupp : dirSupp (dirB x) = dirSupp (dirB y) := by
    rcases unsigned_eq_iff.mp hxy with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchB_supp (ne_of_lt hx.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))
  have hy' := switchB_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
  change dirSupp (dirB x) = _ at hx'
  change dirSupp (dirB y) = _ at hy'
  have h1 : (dirSupp (dirB x)).image (fun p => p.2.1) = (dirSupp (dirB y)).image (fun p => p.2.1) := by
    rw [hsupp]
  rw [hx', hy'] at h1
  simp only [image_insert, image_singleton, quad_pair_eq_pair'] at h1
  have h2 : (dirSupp (dirB x)).image (fun p => finProdFinEquiv (p.1, p.2.2)) =
      (dirSupp (dirB y)).image (fun p => finProdFinEquiv (p.1, p.2.2)) := by rw [hsupp]
  rw [hx', hy'] at h2
  have hinv : ∀ r : Fin (a * c), finProdFinEquiv (r.divNat, r.modNat) = r :=
    fun r => finProdFinEquiv.apply_symm_apply r
  simp only [image_insert, image_singleton, hinv, quad_pair_eq_pair] at h2
  obtain ⟨hj1, hj2⟩ := pair_eq_of_lt hx.1 hy.1 h1
  obtain ⟨hq1, hq2⟩ := pair_eq_of_lt hx.2 hy.2 h2
  exact Prod.ext (Prod.ext hj1 hj2) (Prod.ext hq1 hq2)

theorem unsigned_dirC_injOn (a b c : ℕ) :
    Set.InjOn (fun x => unsigned (dirC (a := a) (b := b) (c := c) x)) (idxC a b c) := by
  intro x hx y hy hxy
  simp only [mem_coe, idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx hy
  have hsupp : dirSupp (dirC x) = dirSupp (dirC y) := by
    rcases unsigned_eq_iff.mp hxy with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchC_supp (ne_of_lt hx.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))
  have hy' := switchC_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
  change dirSupp (dirC x) = _ at hx'
  change dirSupp (dirC y) = _ at hy'
  have h1 : (dirSupp (dirC x)).image (fun p => p.2.2) = (dirSupp (dirC y)).image (fun p => p.2.2) := by
    rw [hsupp]
  rw [hx', hy'] at h1
  simp only [image_insert, image_singleton, quad_pair_eq_pair'] at h1
  have h2 : (dirSupp (dirC x)).image (fun p => finProdFinEquiv (p.1, p.2.1)) =
      (dirSupp (dirC y)).image (fun p => finProdFinEquiv (p.1, p.2.1)) := by rw [hsupp]
  rw [hx', hy'] at h2
  have hinv : ∀ r : Fin (a * b), finProdFinEquiv (r.divNat, r.modNat) = r :=
    fun r => finProdFinEquiv.apply_symm_apply r
  simp only [image_insert, image_singleton, hinv, quad_pair_eq_pair] at h2
  obtain ⟨hk1, hk2⟩ := pair_eq_of_lt hx.1 hy.1 h1
  obtain ⟨hq1, hq2⟩ := pair_eq_of_lt hx.2 hy.2 h2
  exact Prod.ext (Prod.ext hk1 hk2) (Prod.ext hq1 hq2)

/-! ### Unsigned direction sets `U_A`, `U_B`, `U_C` and their intersections -/

def U_A (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  (idxA a b c).image fun x => unsigned (dirA x)

def U_B (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  (idxB a b c).image fun x => unsigned (dirB x)

def U_C (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  (idxC a b c).image fun x => unsigned (dirC x)

def U_AB (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  (dupAB a b c).image fun x => unsigned (dirDupAB x)

def U_AC (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  (dupAC a b c).image fun x => unsigned (dirDupAC x)

def U_BC (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  (dupBC a b c).image fun x => unsigned (dirDupBC x)

/-- All distinct unsigned single-label exchange directions. -/
def U_all (a b c : ℕ) : Finset (Finset (Cell a b c → ℤ)) :=
  U_A a b c ∪ U_B a b c ∪ U_C a b c

theorem card_U_A (a b c : ℕ) : (U_A a b c).card = a.choose 2 * (b * c).choose 2 := by
  rw [U_A, card_image_of_injOn (unsigned_dirA_injOn a b c), card_idxA]

theorem card_U_B (a b c : ℕ) : (U_B a b c).card = b.choose 2 * (a * c).choose 2 := by
  rw [U_B, card_image_of_injOn (unsigned_dirB_injOn a b c), card_idxB]

theorem card_U_C (a b c : ℕ) : (U_C a b c).card = c.choose 2 * (a * b).choose 2 := by
  rw [U_C, card_image_of_injOn (unsigned_dirC_injOn a b c), card_idxC]

private theorem switchA_eq_or_neg_of_swap {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    switchA i₁ i₂ j₂ j₁ k₂ k₁ = -switchA i₁ i₂ j₁ j₂ k₁ k₂ := by
  funext p; simp [switchA]; ring

private theorem switchB_eq_or_neg_of_swap {a b c : ℕ} (j₁ j₂ : Fin b) (i₁ i₂ : Fin a) (k₁ k₂ : Fin c) :
    switchB j₁ j₂ i₂ i₁ k₂ k₁ = -switchB j₁ j₂ i₁ i₂ k₁ k₂ := by
  funext p; simp [switchB]; ring

private theorem switchC_eq_or_neg_of_swap {a b c : ℕ} (k₁ k₂ : Fin c) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    switchC k₁ k₂ i₂ i₁ j₂ j₁ = -switchC k₁ k₂ i₁ i₂ j₁ j₂ := by
  funext p; simp [switchC]; ring

private theorem switchA_eq_switchB_slice {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k : Fin c) :
    switchA i₁ i₂ j₁ j₂ k k = switchB j₁ j₂ i₁ i₂ k k := by
  funext p; simp [switchA, switchB]

private theorem switchA_eq_switchC_slice {a b c : ℕ} (i₁ i₂ : Fin a) (j : Fin b) (k₁ k₂ : Fin c) :
    switchA i₁ i₂ j j k₁ k₂ = switchC k₁ k₂ i₁ i₂ j j := by
  funext p; simp [switchA, switchC]

private theorem switchB_eq_switchC_slice {a b c : ℕ} (i : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    switchB j₁ j₂ i i k₁ k₂ = switchC k₁ k₂ i i j₁ j₂ := by
  funext p; simp [switchB, switchC]; ring

/-- `U_A ∩ U_B = U_AB` (the `a × b` switches inside fixed `c`-slices). -/
theorem U_A_inter_U_B (a b c : ℕ) : U_A a b c ∩ U_B a b c = U_AB a b c := by
  ext u
  simp only [mem_inter, U_A, U_B, U_AB, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    simp only [idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
    simp only [idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hy
    set q₁ := finProdFinEquiv.symm x.2.1
    set q₂ := finProdFinEquiv.symm x.2.2
    have hqne : q₁ ≠ q₂ := finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2)
    have hsupp : dirSupp (dirA x) = dirSupp (dirB y) := by
      rcases unsigned_eq_iff.mp hyx.symm with h | h
      · rw [h]
      · rw [h, dirSupp_neg]
    have hx' := switchA_supp (ne_of_lt hx.1) hqne
    have hy' := switchB_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
    change dirSupp (dirA x) = _ at hx'
    change dirSupp (dirB y) = _ at hy'
    have him : (dirSupp (dirA x)).image (fun p => (p.1, p.2.2)) =
        (dirSupp (dirB y)).image (fun p => (p.1, p.2.2)) := by rw [hsupp]
    rw [hx', hy'] at him
    simp only [image_insert, image_singleton, quad_pair_eq_pair] at him
    have hk : q₁.2 = q₂.2 := by
      by_contra hkne
      exact ne_of_four_ne_two (ne_of_lt hx.1) hkne _ _ him
    have hjne : q₁.1 ≠ q₂.1 := fun hj => hqne (Prod.ext hj hk)
    rcases lt_or_gt_of_ne hjne with hjlt | hjgt
    · refine ⟨(x.1, (q₁.1, q₂.1), q₁.2), ?_, ?_⟩
      · simp [dupAB, ltPairs, hx.1, hjlt]
      · simp only [dirDupAB, dirA]
        rw [hk]
    · refine ⟨(x.1, (q₂.1, q₁.1), q₁.2), ?_, ?_⟩
      · simp [dupAB, ltPairs, hx.1, hjgt]
      · simp only [dirDupAB, dirA]
        rw [hk, switchA_eq_or_neg_of_swap, unsigned_neg]
  · rintro ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩, k⟩, hmem, rfl⟩
    simp only [dupAB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hmem
    refine ⟨?_, ?_⟩
    · have hne : finProdFinEquiv (j₁, k) ≠ finProdFinEquiv (j₂, k) :=
        finProdFinEquiv.injective.ne (fun h => (ne_of_lt hmem.2.1) (congrArg Prod.fst h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((i₁, i₂), (finProdFinEquiv (j₁, k), finProdFinEquiv (j₂, k))), ?_, ?_⟩
        · simp [idxA, ltPairs, hmem.1, hlt]
        · simp [dirA, dirDupAB]
      · refine ⟨((i₁, i₂), (finProdFinEquiv (j₂, k), finProdFinEquiv (j₁, k))), ?_, ?_⟩
        · simp [idxA, ltPairs, hmem.1, hgt]
        · simp only [dirA, dirDupAB, Equiv.symm_apply_apply]
          rw [switchA_eq_or_neg_of_swap, unsigned_neg]
    · have hne : finProdFinEquiv (i₁, k) ≠ finProdFinEquiv (i₂, k) :=
        finProdFinEquiv.injective.ne (fun h => (ne_of_lt hmem.1) (congrArg Prod.fst h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((j₁, j₂), (finProdFinEquiv (i₁, k), finProdFinEquiv (i₂, k))), ?_, ?_⟩
        · simp [idxB, ltPairs, hmem.2.1, hlt]
        · simp only [dirB, dirDupAB, Equiv.symm_apply_apply]
          rw [switchA_eq_switchB_slice]
      · refine ⟨((j₁, j₂), (finProdFinEquiv (i₂, k), finProdFinEquiv (i₁, k))), ?_, ?_⟩
        · simp [idxB, ltPairs, hmem.2.1, hgt]
        · simp only [dirB, dirDupAB, Equiv.symm_apply_apply]
          rw [switchB_eq_or_neg_of_swap, unsigned_neg, switchA_eq_switchB_slice]

/-- `U_A ∩ U_C = U_AC` (the `a × c` switches inside fixed `b`-slices). -/
theorem U_A_inter_U_C (a b c : ℕ) : U_A a b c ∩ U_C a b c = U_AC a b c := by
  ext u
  simp only [mem_inter, U_A, U_C, U_AC, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    simp only [idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
    simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hy
    set q₁ := finProdFinEquiv.symm x.2.1
    set q₂ := finProdFinEquiv.symm x.2.2
    have hqne : q₁ ≠ q₂ := finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2)
    have hsupp : dirSupp (dirA x) = dirSupp (dirC y) := by
      rcases unsigned_eq_iff.mp hyx.symm with h | h
      · rw [h]
      · rw [h, dirSupp_neg]
    have hx' := switchA_supp (ne_of_lt hx.1) hqne
    have hy' := switchC_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
    change dirSupp (dirA x) = _ at hx'
    change dirSupp (dirC y) = _ at hy'
    have him : (dirSupp (dirA x)).image (fun p => (p.1, p.2.1)) =
        (dirSupp (dirC y)).image (fun p => (p.1, p.2.1)) := by rw [hsupp]
    rw [hx', hy'] at him
    simp only [image_insert, image_singleton, quad_pair_eq_pair] at him
    have hj : q₁.1 = q₂.1 := by
      by_contra hjne
      exact ne_of_four_ne_two (ne_of_lt hx.1) hjne _ _ him
    have hkne : q₁.2 ≠ q₂.2 := fun hk => hqne (Prod.ext hj hk)
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · refine ⟨(x.1, (q₁.2, q₂.2), q₁.1), ?_, ?_⟩
      · simp [dupAC, ltPairs, hx.1, hklt]
      · simp only [dirDupAC, dirA]
        rw [hj]
    · refine ⟨(x.1, (q₂.2, q₁.2), q₁.1), ?_, ?_⟩
      · simp [dupAC, ltPairs, hx.1, hkgt]
      · simp only [dirDupAC, dirA]
        rw [hj, switchA_eq_or_neg_of_swap, unsigned_neg]
  · rintro ⟨⟨⟨i₁, i₂⟩, ⟨k₁, k₂⟩, j⟩, hmem, rfl⟩
    simp only [dupAC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hmem
    refine ⟨?_, ?_⟩
    · have hne : finProdFinEquiv (j, k₁) ≠ finProdFinEquiv (j, k₂) :=
        finProdFinEquiv.injective.ne (fun h => (ne_of_lt hmem.2.1) (congrArg Prod.snd h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((i₁, i₂), (finProdFinEquiv (j, k₁), finProdFinEquiv (j, k₂))), ?_, ?_⟩
        · simp [idxA, ltPairs, hmem.1, hlt]
        · simp [dirA, dirDupAC]
      · refine ⟨((i₁, i₂), (finProdFinEquiv (j, k₂), finProdFinEquiv (j, k₁))), ?_, ?_⟩
        · simp [idxA, ltPairs, hmem.1, hgt]
        · simp only [dirA, dirDupAC, Equiv.symm_apply_apply]
          rw [switchA_eq_or_neg_of_swap, unsigned_neg]
    · have hne : finProdFinEquiv (i₁, j) ≠ finProdFinEquiv (i₂, j) :=
        finProdFinEquiv.injective.ne (fun h => (ne_of_lt hmem.1) (congrArg Prod.fst h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((k₁, k₂), (finProdFinEquiv (i₁, j), finProdFinEquiv (i₂, j))), ?_, ?_⟩
        · simp [idxC, ltPairs, hmem.2.1, hlt]
        · simp only [dirC, dirDupAC, Equiv.symm_apply_apply]
          rw [switchA_eq_switchC_slice]
      · refine ⟨((k₁, k₂), (finProdFinEquiv (i₂, j), finProdFinEquiv (i₁, j))), ?_, ?_⟩
        · simp [idxC, ltPairs, hmem.2.1, hgt]
        · simp only [dirC, dirDupAC, Equiv.symm_apply_apply]
          rw [switchC_eq_or_neg_of_swap, unsigned_neg, switchA_eq_switchC_slice]

/-- `U_B ∩ U_C = U_BC` (the `b × c` switches inside fixed `a`-slices). -/
theorem U_B_inter_U_C (a b c : ℕ) : U_B a b c ∩ U_C a b c = U_BC a b c := by
  ext u
  simp only [mem_inter, U_B, U_C, U_BC, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    simp only [idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
    simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hy
    set q₁ := finProdFinEquiv.symm x.2.1
    set q₂ := finProdFinEquiv.symm x.2.2
    have hqne : q₁ ≠ q₂ := finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2)
    have hsupp : dirSupp (dirB x) = dirSupp (dirC y) := by
      rcases unsigned_eq_iff.mp hyx.symm with h | h
      · rw [h]
      · rw [h, dirSupp_neg]
    have hx' := switchB_supp (ne_of_lt hx.1) hqne
    have hy' := switchC_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
    change dirSupp (dirB x) = _ at hx'
    change dirSupp (dirC y) = _ at hy'
    have him : (dirSupp (dirB x)).image (fun p => (p.1, p.2.1)) =
        (dirSupp (dirC y)).image (fun p => (p.1, p.2.1)) := by rw [hsupp]
    rw [hx', hy'] at him
    simp only [image_insert, image_singleton, quad_pair_eq_pair] at him
    have hi : q₁.1 = q₂.1 := by
      by_contra hine
      exact ne_of_four_ne_two hine (ne_of_lt hx.1) _ _ him
    have hkne : q₁.2 ≠ q₂.2 := fun hk => hqne (Prod.ext hi hk)
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · refine ⟨(x.1, (q₁.2, q₂.2), q₁.1), ?_, ?_⟩
      · simp [dupBC, ltPairs, hx.1, hklt]
      · simp only [dirDupBC, dirB]
        rw [hi]
    · refine ⟨(x.1, (q₂.2, q₁.2), q₁.1), ?_, ?_⟩
      · simp [dupBC, ltPairs, hx.1, hkgt]
      · simp only [dirDupBC, dirB]
        rw [hi, switchB_eq_or_neg_of_swap, unsigned_neg]
  · rintro ⟨⟨⟨j₁, j₂⟩, ⟨k₁, k₂⟩, i⟩, hmem, rfl⟩
    simp only [dupBC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hmem
    refine ⟨?_, ?_⟩
    · have hne : finProdFinEquiv (i, k₁) ≠ finProdFinEquiv (i, k₂) :=
        finProdFinEquiv.injective.ne (fun h => (ne_of_lt hmem.2.1) (congrArg Prod.snd h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((j₁, j₂), (finProdFinEquiv (i, k₁), finProdFinEquiv (i, k₂))), ?_, ?_⟩
        · simp [idxB, ltPairs, hmem.1, hlt]
        · simp [dirB, dirDupBC]
      · refine ⟨((j₁, j₂), (finProdFinEquiv (i, k₂), finProdFinEquiv (i, k₁))), ?_, ?_⟩
        · simp [idxB, ltPairs, hmem.1, hgt]
        · simp only [dirB, dirDupBC, Equiv.symm_apply_apply]
          rw [switchB_eq_or_neg_of_swap, unsigned_neg]
    · have hne : finProdFinEquiv (i, j₁) ≠ finProdFinEquiv (i, j₂) :=
        finProdFinEquiv.injective.ne (fun h => (ne_of_lt hmem.1) (congrArg Prod.snd h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((k₁, k₂), (finProdFinEquiv (i, j₁), finProdFinEquiv (i, j₂))), ?_, ?_⟩
        · simp [idxC, ltPairs, hmem.2.1, hlt]
        · simp only [dirC, dirDupBC, Equiv.symm_apply_apply]
          rw [switchB_eq_switchC_slice]
      · refine ⟨((k₁, k₂), (finProdFinEquiv (i, j₂), finProdFinEquiv (i, j₁))), ?_, ?_⟩
        · simp [idxC, ltPairs, hmem.2.1, hgt]
        · simp only [dirC, dirDupBC, Equiv.symm_apply_apply]
          rw [switchC_eq_or_neg_of_swap, unsigned_neg, switchB_eq_switchC_slice]

/-- No direction appears in all three lists: `U_A ∩ U_B ∩ U_C = ∅`. -/
theorem U_triple_inter_empty (a b c : ℕ) : U_A a b c ∩ U_B a b c ∩ U_C a b c = ∅ := by
  rw [U_A_inter_U_B, eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_inter] at hu
  obtain ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩, k⟩, hAB, rfl⟩ := mem_image.mp hu.1
  obtain ⟨y, hy, hyx⟩ := mem_image.mp hu.2
  simp only [dupAB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hAB
  simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hy
  have hsupp : dirSupp (dirDupAB ((i₁, i₂), (j₁, j₂), k)) = dirSupp (dirC y) := by
    rcases unsigned_eq_iff.mp hyx.symm with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchA_supp (j₁ := j₁) (j₂ := j₂) (k₁ := k) (k₂ := k) (ne_of_lt hAB.1)
    (fun h => (ne_of_lt hAB.2.1) (congrArg Prod.fst h))
  have hy' := switchC_supp (ne_of_lt hy.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hy.2))
  change dirSupp (dirDupAB ((i₁, i₂), (j₁, j₂), k)) = _ at hx'
  change dirSupp (dirC y) = _ at hy'
  have him : (dirSupp (dirDupAB ((i₁, i₂), (j₁, j₂), k))).image (fun p => p.2.2) =
      (dirSupp (dirC y)).image (fun p => p.2.2) := by rw [hsupp]
  rw [hx', hy'] at him
  simp only [image_insert, image_singleton, quad_const_eq_singleton, quad_pair_eq_pair'] at him
  have hc1 := congrArg Finset.card him
  simp [ne_of_lt hy.1] at hc1

/-! ### Injectivity on the duplicate families -/

theorem unsigned_dirDupAB_injOn (a b c : ℕ) :
    Set.InjOn (fun x => unsigned (dirDupAB (a := a) (b := b) (c := c) x)) (dupAB a b c) := by
  intro x hx y hy hxy
  simp only [mem_coe, dupAB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx hy
  have hsupp : dirSupp (dirDupAB x) = dirSupp (dirDupAB y) := by
    rcases unsigned_eq_iff.mp hxy with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchA_supp (j₁ := x.2.1.1) (j₂ := x.2.1.2) (k₁ := x.2.2) (k₂ := x.2.2)
    (ne_of_lt hx.1) (fun h => (ne_of_lt hx.2.1) (congrArg Prod.fst h))
  have hy' := switchA_supp (j₁ := y.2.1.1) (j₂ := y.2.1.2) (k₁ := y.2.2) (k₂ := y.2.2)
    (ne_of_lt hy.1) (fun h => (ne_of_lt hy.2.1) (congrArg Prod.fst h))
  change dirSupp (dirDupAB x) = _ at hx'
  change dirSupp (dirDupAB y) = _ at hy'
  have h1 : (dirSupp (dirDupAB x)).image Prod.fst = (dirSupp (dirDupAB y)).image Prod.fst := by rw [hsupp]
  have h2 : (dirSupp (dirDupAB x)).image (fun p => p.2.1) = (dirSupp (dirDupAB y)).image (fun p => p.2.1) := by rw [hsupp]
  have h3 : (dirSupp (dirDupAB x)).image (fun p => p.2.2) = (dirSupp (dirDupAB y)).image (fun p => p.2.2) := by rw [hsupp]
  rw [hx', hy'] at h1 h2 h3
  simp only [image_insert, image_singleton, quad_pair_eq_pair, quad_pair_eq_pair'] at h1 h2
  simp only [image_insert, image_singleton, quad_const_eq_singleton] at h3
  obtain ⟨hi1, hi2⟩ := pair_eq_of_lt hx.1 hy.1 h1
  obtain ⟨hj1, hj2⟩ := pair_eq_of_lt hx.2.1 hy.2.1 h2
  have hk : x.2.2 = y.2.2 := singleton_injective h3
  exact Prod.ext (Prod.ext hi1 hi2) (Prod.ext (Prod.ext hj1 hj2) hk)

theorem unsigned_dirDupAC_injOn (a b c : ℕ) :
    Set.InjOn (fun x => unsigned (dirDupAC (a := a) (b := b) (c := c) x)) (dupAC a b c) := by
  intro x hx y hy hxy
  simp only [mem_coe, dupAC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx hy
  have hsupp : dirSupp (dirDupAC x) = dirSupp (dirDupAC y) := by
    rcases unsigned_eq_iff.mp hxy with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchA_supp (j₁ := x.2.2) (j₂ := x.2.2) (k₁ := x.2.1.1) (k₂ := x.2.1.2)
    (ne_of_lt hx.1) (fun h => (ne_of_lt hx.2.1) (congrArg Prod.snd h))
  have hy' := switchA_supp (j₁ := y.2.2) (j₂ := y.2.2) (k₁ := y.2.1.1) (k₂ := y.2.1.2)
    (ne_of_lt hy.1) (fun h => (ne_of_lt hy.2.1) (congrArg Prod.snd h))
  change dirSupp (dirDupAC x) = _ at hx'
  change dirSupp (dirDupAC y) = _ at hy'
  have h1 : (dirSupp (dirDupAC x)).image Prod.fst = (dirSupp (dirDupAC y)).image Prod.fst := by rw [hsupp]
  have h2 : (dirSupp (dirDupAC x)).image (fun p => p.2.2) = (dirSupp (dirDupAC y)).image (fun p => p.2.2) := by rw [hsupp]
  have h3 : (dirSupp (dirDupAC x)).image (fun p => p.2.1) = (dirSupp (dirDupAC y)).image (fun p => p.2.1) := by rw [hsupp]
  rw [hx', hy'] at h1 h2 h3
  simp only [image_insert, image_singleton, quad_pair_eq_pair, quad_pair_eq_pair'] at h1 h2
  simp only [image_insert, image_singleton, quad_const_eq_singleton] at h3
  obtain ⟨hi1, hi2⟩ := pair_eq_of_lt hx.1 hy.1 h1
  obtain ⟨hk1, hk2⟩ := pair_eq_of_lt hx.2.1 hy.2.1 h2
  have hj : x.2.2 = y.2.2 := singleton_injective h3
  exact Prod.ext (Prod.ext hi1 hi2) (Prod.ext (Prod.ext hk1 hk2) hj)

theorem unsigned_dirDupBC_injOn (a b c : ℕ) :
    Set.InjOn (fun x => unsigned (dirDupBC (a := a) (b := b) (c := c) x)) (dupBC a b c) := by
  intro x hx y hy hxy
  simp only [mem_coe, dupBC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx hy
  have hsupp : dirSupp (dirDupBC x) = dirSupp (dirDupBC y) := by
    rcases unsigned_eq_iff.mp hxy with h | h
    · rw [h]
    · rw [h, dirSupp_neg]
  have hx' := switchB_supp (i₁ := x.2.2) (i₂ := x.2.2) (k₁ := x.2.1.1) (k₂ := x.2.1.2)
    (ne_of_lt hx.1) (fun h => (ne_of_lt hx.2.1) (congrArg Prod.snd h))
  have hy' := switchB_supp (i₁ := y.2.2) (i₂ := y.2.2) (k₁ := y.2.1.1) (k₂ := y.2.1.2)
    (ne_of_lt hy.1) (fun h => (ne_of_lt hy.2.1) (congrArg Prod.snd h))
  change dirSupp (dirDupBC x) = _ at hx'
  change dirSupp (dirDupBC y) = _ at hy'
  have h1 : (dirSupp (dirDupBC x)).image (fun p => p.2.1) = (dirSupp (dirDupBC y)).image (fun p => p.2.1) := by rw [hsupp]
  have h2 : (dirSupp (dirDupBC x)).image (fun p => p.2.2) = (dirSupp (dirDupBC y)).image (fun p => p.2.2) := by rw [hsupp]
  have h3 : (dirSupp (dirDupBC x)).image Prod.fst = (dirSupp (dirDupBC y)).image Prod.fst := by rw [hsupp]
  rw [hx', hy'] at h1 h2 h3
  simp only [image_insert, image_singleton, quad_pair_eq_pair, quad_pair_eq_pair'] at h1 h2
  simp only [image_insert, image_singleton, quad_const_eq_singleton] at h3
  obtain ⟨hj1, hj2⟩ := pair_eq_of_lt hx.1 hy.1 h1
  obtain ⟨hk1, hk2⟩ := pair_eq_of_lt hx.2.1 hy.2.1 h2
  have hi : x.2.2 = y.2.2 := singleton_injective h3
  exact Prod.ext (Prod.ext hj1 hj2) (Prod.ext (Prod.ext hk1 hk2) hi)

theorem card_U_AB (a b c : ℕ) : (U_AB a b c).card = c * a.choose 2 * b.choose 2 := by
  rw [U_AB, card_image_of_injOn (unsigned_dirDupAB_injOn a b c), card_dupAB]

theorem card_U_AC (a b c : ℕ) : (U_AC a b c).card = b * a.choose 2 * c.choose 2 := by
  rw [U_AC, card_image_of_injOn (unsigned_dirDupAC_injOn a b c), card_dupAC]

theorem card_U_BC (a b c : ℕ) : (U_BC a b c).card = a * b.choose 2 * c.choose 2 := by
  rw [U_BC, card_image_of_injOn (unsigned_dirDupBC_injOn a b c), card_dupBC]

/-! ### Inclusion-exclusion for `U_all` and multiplicity -/

/-- Number of distinct unsigned single-label exchange directions (`s`). -/
def sDistinct (a b c : ℕ) : ℕ :=
  sPlus a b c - c * a.choose 2 * b.choose 2 - b * a.choose 2 * c.choose 2 -
    a * b.choose 2 * c.choose 2

/-- Multiplicity of an unsigned direction across the three flattened lists. -/
def listMult (a b c : ℕ) (u : Finset (Cell a b c → ℤ)) : ℕ :=
  (if u ∈ U_A a b c then 1 else 0) +
  (if u ∈ U_B a b c then 1 else 0) +
  (if u ∈ U_C a b c then 1 else 0)

theorem listMult_mem_one_two {a b c : ℕ} {u : Finset (Cell a b c → ℤ)} (hu : u ∈ U_all a b c) :
    listMult a b c u = 1 ∨ listMult a b c u = 2 := by
  have htriple : ¬ (u ∈ U_A a b c ∧ u ∈ U_B a b c ∧ u ∈ U_C a b c) := by
    rintro ⟨hA, hB, hC⟩
    have hm : u ∈ U_A a b c ∩ U_B a b c ∩ U_C a b c :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨hA, hB⟩, hC⟩
    rw [U_triple_inter_empty] at hm
    exact notMem_empty u hm
  simp only [U_all, mem_union] at hu
  unfold listMult
  by_cases hA : u ∈ U_A a b c <;> by_cases hB : u ∈ U_B a b c <;> by_cases hC : u ∈ U_C a b c <;>
    simp_all

theorem sum_listMult (a b c : ℕ) :
    ∑ u ∈ U_all a b c, listMult a b c u = sPlus a b c := by
  unfold listMult
  simp only [sum_add_distrib, sum_boole, Nat.cast_id]
  have hA : (U_all a b c).filter (· ∈ U_A a b c) = U_A a b c := by
    ext u; simp only [mem_filter, U_all, mem_union]; tauto
  have hB : (U_all a b c).filter (· ∈ U_B a b c) = U_B a b c := by
    ext u; simp only [mem_filter, U_all, mem_union]; tauto
  have hC : (U_all a b c).filter (· ∈ U_C a b c) = U_C a b c := by
    ext u; simp only [mem_filter, U_all, mem_union]; tauto
  rw [hA, hB, hC, card_U_A, card_U_B, card_U_C]
  rfl

/-- Inclusion-exclusion sum identity for any real-valued function on unsigned directions. -/
theorem sum_U_all_eq (a b c : ℕ) (f : Finset (Cell a b c → ℤ) → ℝ) :
    ∑ u ∈ U_all a b c, f u =
      (∑ u ∈ U_A a b c, f u) + (∑ u ∈ U_B a b c, f u) + (∑ u ∈ U_C a b c, f u) -
      (∑ u ∈ U_AB a b c, f u) - (∑ u ∈ U_AC a b c, f u) - (∑ u ∈ U_BC a b c, f u) := by
  have h1 : ∑ u ∈ U_A a b c ∪ U_B a b c, f u =
      (∑ u ∈ U_A a b c, f u) + (∑ u ∈ U_B a b c, f u) - ∑ u ∈ U_A a b c ∩ U_B a b c, f u := by
    linarith [sum_union_inter (s₁ := U_A a b c) (s₂ := U_B a b c) (f := f)]
  have h2 : ∑ u ∈ (U_A a b c ∪ U_B a b c) ∪ U_C a b c, f u =
      (∑ u ∈ U_A a b c ∪ U_B a b c, f u) + (∑ u ∈ U_C a b c, f u) -
      ∑ u ∈ (U_A a b c ∪ U_B a b c) ∩ U_C a b c, f u := by
    linarith [sum_union_inter (s₁ := U_A a b c ∪ U_B a b c) (s₂ := U_C a b c) (f := f)]
  have hinter : (U_A a b c ∪ U_B a b c) ∩ U_C a b c =
      (U_A a b c ∩ U_C a b c) ∪ (U_B a b c ∩ U_C a b c) := union_inter_distrib_right _ _ _
  have hdisj : Disjoint (U_A a b c ∩ U_C a b c) (U_B a b c ∩ U_C a b c) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have heq : (U_A a b c ∩ U_C a b c) ∩ (U_B a b c ∩ U_C a b c) =
        U_A a b c ∩ U_B a b c ∩ U_C a b c := by
      ext u; simp only [mem_inter]; tauto
    rw [heq, U_triple_inter_empty]
  unfold U_all
  rw [h2, h1, hinter, sum_union hdisj, U_A_inter_U_B, U_A_inter_U_C, U_B_inter_U_C]
  ring

private theorem dup_sum_le_sPlus (a b c : ℕ) :
    c * a.choose 2 * b.choose 2 + b * a.choose 2 * c.choose 2 +
      a * b.choose 2 * c.choose 2 ≤ sPlus a b c := by
  have hr := sum_U_all_eq a b c (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_U_A, card_U_B, card_U_C,
    card_U_AB, card_U_AC, card_U_BC] at hr
  have hge : (0 : ℝ) ≤ ((U_all a b c).card : ℝ) := Nat.cast_nonneg _
  have hreal : ((c * a.choose 2 * b.choose 2 + b * a.choose 2 * c.choose 2 +
      a * b.choose 2 * c.choose 2 : ℕ) : ℝ) ≤ (sPlus a b c : ℝ) := by
    unfold sPlus
    push_cast at hr ⊢
    linarith
  exact_mod_cast hreal

theorem card_U_all_eq_sDistinct (a b c : ℕ) : (U_all a b c).card = sDistinct a b c := by
  have hr := sum_U_all_eq a b c (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_U_A, card_U_B, card_U_C,
    card_U_AB, card_U_AC, card_U_BC] at hr
  have hle := dup_sum_le_sPlus a b c
  have hcast : ((U_all a b c).card : ℝ) = (sDistinct a b c : ℝ) := by
    unfold sDistinct
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    unfold sPlus
    push_cast at hr ⊢
    linarith
  exact_mod_cast hcast

/-! ### Outer-product quadratic form on unsigned directions and general speed coefficients -/

/-- Well-defined quadratic form `⟨v, g⟩^2` on an unsigned direction `u = {g, -g}`. -/
def quadUnsigned {a b c : ℕ} (u : Finset (Cell a b c → ℤ)) (v : Arr a b c) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ g ∈ u, frob v (toArr g) ^ 2

theorem quadUnsigned_unsigned {a b c : ℕ} {g : Cell a b c → ℤ} (hg : g ≠ 0) (v : Arr a b c) :
    quadUnsigned (unsigned g) v = frob v (toArr g) ^ 2 := by
  have hne : g ≠ -g := by
    intro h
    apply hg
    funext p
    have hp := congrFun h p
    simp only [Pi.neg_apply] at hp
    have : g p = 0 := by omega
    exact this
  unfold quadUnsigned unsigned
  rw [sum_pair hne, toArr_neg]
  have hf : frob v (-toArr g) = -frob v (toArr g) := by
    simp only [frob, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [hf]
  ring

/-- Deduplicated outer-product quadratic form `∑_{u ∈ U_all} ⟨v, u⟩^2`. -/
def quadDistinct (a b c : ℕ) (v : Arr a b c) : ℝ :=
  ∑ u ∈ U_all a b c, quadUnsigned u v

private theorem dirA_ne_zero {a b c : ℕ} {x : (Fin a × Fin a) × (Fin (b * c) × Fin (b * c))}
    (hx : x ∈ idxA a b c) : dirA x ≠ 0 := by
  simp only [idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
  have hv := switchA_apply_eq (ne_of_lt hx.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))
  intro h0
  have h1 := congrFun h0 (x.1.1, (finProdFinEquiv.symm x.2.1).1, (finProdFinEquiv.symm x.2.1).2)
  dsimp only [dirA, Pi.zero_apply] at h1
  exact absurd (hv.1.symm.trans h1) (by decide)

private theorem dirB_ne_zero {a b c : ℕ} {x : (Fin b × Fin b) × (Fin (a * c) × Fin (a * c))}
    (hx : x ∈ idxB a b c) : dirB x ≠ 0 := by
  simp only [idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
  have hv := switchB_apply_eq (ne_of_lt hx.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))
  intro h0
  have h1 := congrFun h0 ((finProdFinEquiv.symm x.2.1).1, x.1.1, (finProdFinEquiv.symm x.2.1).2)
  dsimp only [dirB, Pi.zero_apply] at h1
  exact absurd (hv.1.symm.trans h1) (by decide)

private theorem dirC_ne_zero {a b c : ℕ} {x : (Fin c × Fin c) × (Fin (a * b) × Fin (a * b))}
    (hx : x ∈ idxC a b c) : dirC x ≠ 0 := by
  simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
  have hv := switchC_apply_eq (ne_of_lt hx.1) (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))
  intro h0
  have h1 := congrFun h0 ((finProdFinEquiv.symm x.2.1).1, (finProdFinEquiv.symm x.2.1).2, x.1.1)
  dsimp only [dirC, Pi.zero_apply] at h1
  exact absurd (hv.1.symm.trans h1) (by decide)

private theorem dirDupAB_ne_zero {a b c : ℕ} {x : (Fin a × Fin a) × (Fin b × Fin b) × Fin c}
    (hx : x ∈ dupAB a b c) : dirDupAB x ≠ 0 := by
  simp only [dupAB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
  have hv := switchA_apply_eq (j₁ := x.2.1.1) (j₂ := x.2.1.2) (k₁ := x.2.2) (k₂ := x.2.2)
    (ne_of_lt hx.1) (fun h => (ne_of_lt hx.2.1) (congrArg Prod.fst h))
  intro h0
  have h1 := congrFun h0 (x.1.1, x.2.1.1, x.2.2)
  dsimp only [dirDupAB, Pi.zero_apply] at h1
  rw [hv.1] at h1
  exact absurd h1 (by decide)

private theorem dirDupAC_ne_zero {a b c : ℕ} {x : (Fin a × Fin a) × (Fin c × Fin c) × Fin b}
    (hx : x ∈ dupAC a b c) : dirDupAC x ≠ 0 := by
  simp only [dupAC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
  have hv := switchA_apply_eq (j₁ := x.2.2) (j₂ := x.2.2) (k₁ := x.2.1.1) (k₂ := x.2.1.2)
    (ne_of_lt hx.1) (fun h => (ne_of_lt hx.2.1) (congrArg Prod.snd h))
  intro h0
  have h1 := congrFun h0 (x.1.1, x.2.2, x.2.1.1)
  dsimp only [dirDupAC, Pi.zero_apply] at h1
  rw [hv.1] at h1
  exact absurd h1 (by decide)

private theorem dirDupBC_ne_zero {a b c : ℕ} {x : (Fin b × Fin b) × (Fin c × Fin c) × Fin a}
    (hx : x ∈ dupBC a b c) : dirDupBC x ≠ 0 := by
  simp only [dupBC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
  have hv := switchB_apply_eq (i₁ := x.2.2) (i₂ := x.2.2) (k₁ := x.2.1.1) (k₂ := x.2.1.2)
    (ne_of_lt hx.1) (fun h => (ne_of_lt hx.2.1) (congrArg Prod.snd h))
  intro h0
  have h1 := congrFun h0 (x.2.2, x.1.1, x.2.1.1)
  dsimp only [dirDupBC, Pi.zero_apply] at h1
  rw [hv.1] at h1
  exact absurd h1 (by decide)

theorem sum_U_A_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_A a b c, quadUnsigned u v = quadA a b c v := by
  rw [U_A, sum_image (unsigned_dirA_injOn a b c)]
  refine sum_congr rfl fun x hx => quadUnsigned_unsigned (dirA_ne_zero hx) v

theorem sum_U_B_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_B a b c, quadUnsigned u v = quadB a b c v := by
  rw [U_B, sum_image (unsigned_dirB_injOn a b c)]
  refine sum_congr rfl fun x hx => quadUnsigned_unsigned (dirB_ne_zero hx) v

theorem sum_U_C_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_C a b c, quadUnsigned u v = quadC a b c v := by
  rw [U_C, sum_image (unsigned_dirC_injOn a b c)]
  refine sum_congr rfl fun x hx => quadUnsigned_unsigned (dirC_ne_zero hx) v

theorem sum_U_AB_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_AB a b c, quadUnsigned u v = quadDupAB a b c v := by
  rw [U_AB, sum_image (unsigned_dirDupAB_injOn a b c)]
  refine sum_congr rfl fun x hx => quadUnsigned_unsigned (dirDupAB_ne_zero hx) v

theorem sum_U_AC_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_AC a b c, quadUnsigned u v = quadDupAC a b c v := by
  rw [U_AC, sum_image (unsigned_dirDupAC_injOn a b c)]
  refine sum_congr rfl fun x hx => quadUnsigned_unsigned (dirDupAC_ne_zero hx) v

theorem sum_U_BC_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_BC a b c, quadUnsigned u v = quadDupBC a b c v := by
  rw [U_BC, sum_image (unsigned_dirDupBC_injOn a b c)]
  refine sum_congr rfl fun x hx => quadUnsigned_unsigned (dirDupBC_ne_zero hx) v

/-- Multiplicity-weighted sum over `U_all` equals `quadPlus`. -/
theorem sum_listMult_quadUnsigned (a b c : ℕ) (v : Arr a b c) :
    ∑ u ∈ U_all a b c, (listMult a b c u : ℝ) * quadUnsigned u v = quadPlus a b c v := by
  unfold listMult
  simp only [Nat.cast_add, add_mul, sum_add_distrib]
  have hpart : ∀ S : Finset (Finset (Cell a b c → ℤ)), S ⊆ U_all a b c →
      ∑ u ∈ U_all a b c, ((if u ∈ S then (1 : ℕ) else 0 : ℕ) : ℝ) * quadUnsigned u v =
      ∑ u ∈ S, quadUnsigned u v := by
    intro S hS
    have h1 : ∀ u ∈ U_all a b c,
        ((if u ∈ S then (1 : ℕ) else 0 : ℕ) : ℝ) * quadUnsigned u v =
        if u ∈ S then quadUnsigned u v else 0 := by
      intro u _; split_ifs <;> simp
    rw [sum_congr rfl h1, ← sum_filter]
    have hf : (U_all a b c).filter (fun u => u ∈ S) = S := by
      ext u; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hS h, h⟩⟩
    rw [hf]
  rw [hpart (U_A a b c) (fun u hu => mem_union_left _ (mem_union_left _ hu)),
      hpart (U_B a b c) (fun u hu => mem_union_left _ (mem_union_right _ hu)),
      hpart (U_C a b c) (fun u hu => mem_union_right _ hu),
      sum_U_A_quadUnsigned, sum_U_B_quadUnsigned, sum_U_C_quadUnsigned]
  rfl

/-- Deduplicated outer-product quadratic form equals `quadPlus - quadDupAB - quadDupAC - quadDupBC`. -/
theorem quadDistinct_eq (a b c : ℕ) (v : Arr a b c) :
    quadDistinct a b c v =
      quadPlus a b c v - quadDupAB a b c v - quadDupAC a b c v - quadDupBC a b c v := by
  unfold quadDistinct quadPlus
  rw [sum_U_all_eq, sum_U_A_quadUnsigned, sum_U_B_quadUnsigned, sum_U_C_quadUnsigned,
      sum_U_AB_quadUnsigned, sum_U_AC_quadUnsigned, sum_U_BC_quadUnsigned]

/-- General speed coefficients on `V_{ab}`, `V_{ac}`, `V_{bc}`, `V_{abc}` after deduplication. -/
theorem quadDistinct_on_Vab {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vab a b c) :
    quadDistinct a b c v = (a : ℝ) * b * (2 * c - 1) * frob v v := by
  rw [quadDistinct_eq, quadPlus_on_Vab hv, quadDupAB_on_Vab hv, quadDupAC_on_Vab hv,
      quadDupBC_on_Vab hv]; ring

theorem quadDistinct_on_Vac {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vac a b c) :
    quadDistinct a b c v = (a : ℝ) * c * (2 * b - 1) * frob v v := by
  rw [quadDistinct_eq, quadPlus_on_Vac hv, quadDupAB_on_Vac hv, quadDupAC_on_Vac hv,
      quadDupBC_on_Vac hv]; ring

theorem quadDistinct_on_Vbc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vbc a b c) :
    quadDistinct a b c v = (b : ℝ) * c * (2 * a - 1) * frob v v := by
  rw [quadDistinct_eq, quadPlus_on_Vbc hv, quadDupAB_on_Vbc hv, quadDupAC_on_Vbc hv,
      quadDupBC_on_Vbc hv]; ring

theorem quadDistinct_on_Vabc {a b c : ℕ} {v : Arr a b c} (hv : v ∈ Vabc a b c) :
    quadDistinct a b c v = (3 * (a : ℝ) * b * c - a * b - a * c - b * c) * frob v v := by
  rw [quadDistinct_eq, quadPlus_on_Vabc hv, quadDupAB_on_Vabc hv, quadDupAC_on_Vabc hv,
      quadDupBC_on_Vabc hv]; ring

/-- Normalized speed coefficient on `V_{ab}` with duplicates (`2abc / (4 s_+)`). -/
def coeffPlusPair (a b c : ℕ) : ℝ :=
  (2 * (a : ℝ) * b * c) / (4 * (sPlus a b c : ℝ))

/-- Normalized speed coefficient on `V_{abc}` with duplicates (`3abc / (4 s_+)`). -/
def coeffPlusTriple (a b c : ℕ) : ℝ :=
  (3 * (a : ℝ) * b * c) / (4 * (sPlus a b c : ℝ))

/-- Normalized speed coefficient on `V_{ab}` after deduplication (`ab(2c-1) / (4 s)`). -/
def coeffDistinctAB (a b c : ℕ) : ℝ :=
  ((a : ℝ) * b * (2 * c - 1)) / (4 * (sDistinct a b c : ℝ))

/-- Normalized speed coefficient on `V_{ac}` after deduplication (`ac(2b-1) / (4 s)`). -/
def coeffDistinctAC (a b c : ℕ) : ℝ :=
  ((a : ℝ) * c * (2 * b - 1)) / (4 * (sDistinct a b c : ℝ))

/-- Normalized speed coefficient on `V_{bc}` after deduplication (`bc(2a-1) / (4 s)`). -/
def coeffDistinctBC (a b c : ℕ) : ℝ :=
  ((b : ℝ) * c * (2 * a - 1)) / (4 * (sDistinct a b c : ℝ))

/-- Normalized speed coefficient on `V_{abc}` after deduplication (`(3abc-ab-ac-bc) / (4 s)`). -/
def coeffDistinctTriple (a b c : ℕ) : ℝ :=
  (3 * (a : ℝ) * b * c - a * b - a * c - b * c) / (4 * (sDistinct a b c : ℝ))

private theorem sum_I_sq_eq {a b c : ℕ} (ha : 0 < a) (v : Arr a b c) :
    ∑ j : Fin b, ∑ k : Fin c, (∑ i : Fin a, v (i, j, k)) ^ 2 =
      (a : ℝ) * frob (projBC v) (projBC v) := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [frob_self_eq_sum_sq, Fintype.sum_prod_type]
  have hinner : ∑ i : Fin a, ∑ p : Fin b × Fin c, projBC v (i, p.1, p.2) ^ 2 =
      ∑ j : Fin b, ∑ k : Fin c, (a : ℝ) * ((a : ℝ)⁻¹ * ∑ i : Fin a, v (i, j, k)) ^ 2 := by
    calc ∑ i : Fin a, ∑ p : Fin b × Fin c, projBC v (i, p.1, p.2) ^ 2
        = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
            ((a : ℝ)⁻¹ * ∑ i' : Fin a, v (i', j, k)) ^ 2 :=
            sum_congr rfl fun i _ => Fintype.sum_prod_type _
      _ = ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c,
            ((a : ℝ)⁻¹ * ∑ i' : Fin a, v (i', j, k)) ^ 2 := sum_comm
      _ = ∑ j : Fin b, ∑ k : Fin c, ∑ i : Fin a,
            ((a : ℝ)⁻¹ * ∑ i' : Fin a, v (i', j, k)) ^ 2 :=
            sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
            simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

private theorem sum_J_sq_eq {a b c : ℕ} (hb : 0 < b) (v : Arr a b c) :
    ∑ i : Fin a, ∑ k : Fin c, (∑ j : Fin b, v (i, j, k)) ^ 2 =
      (b : ℝ) * frob (projAC v) (projAC v) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [frob_self_eq_sum_sq, Fintype.sum_prod_type]
  have hinner : ∑ i : Fin a, ∑ p : Fin b × Fin c, projAC v (i, p.1, p.2) ^ 2 =
      ∑ i : Fin a, ∑ k : Fin c, (b : ℝ) * ((b : ℝ)⁻¹ * ∑ j : Fin b, v (i, j, k)) ^ 2 := by
    calc ∑ i : Fin a, ∑ p : Fin b × Fin c, projAC v (i, p.1, p.2) ^ 2
        = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
            ((b : ℝ)⁻¹ * ∑ j' : Fin b, v (i, j', k)) ^ 2 :=
            sum_congr rfl fun i _ => Fintype.sum_prod_type _
      _ = ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b,
            ((b : ℝ)⁻¹ * ∑ j' : Fin b, v (i, j', k)) ^ 2 :=
            sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
            simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

private theorem sum_K_sq_eq {a b c : ℕ} (hc : 0 < c) (v : Arr a b c) :
    ∑ i : Fin a, ∑ j : Fin b, (∑ k : Fin c, v (i, j, k)) ^ 2 =
      (c : ℝ) * frob (projAB v) (projAB v) := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [frob_self_eq_sum_sq, Fintype.sum_prod_type]
  have hinner : ∑ i : Fin a, ∑ p : Fin b × Fin c, projAB v (i, p.1, p.2) ^ 2 =
      ∑ i : Fin a, ∑ j : Fin b, (c : ℝ) * ((c : ℝ)⁻¹ * ∑ k : Fin c, v (i, j, k)) ^ 2 := by
    calc ∑ i : Fin a, ∑ p : Fin b × Fin c, projAB v (i, p.1, p.2) ^ 2
        = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
            ((c : ℝ)⁻¹ * ∑ k' : Fin c, v (i, j, k')) ^ 2 :=
            sum_congr rfl fun i _ => Fintype.sum_prod_type _
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  field_simp

private theorem frob_decomp {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    frob v v =
      frob (projAB v) (projAB v) + frob (projAC v) (projAC v) +
      frob (projBC v) (projBC v) + frob (projABC v) (projABC v) := by
  have hAB := projAB_mem hv
  have hAC := projAC_mem hv
  have hBC := projBC_mem hv
  have hABC := projABC_mem ha hb hc hv
  conv_lhs => rw [decomp_eq v]
  simp only [frob_add_left, frob_add_right,
    frob_Vab_Vac hAB hAC, frob_Vab_Vbc hAB hBC, frob_Vab_Vabc hAB hABC,
    frob_Vac_Vbc hAC hBC, frob_Vac_Vabc hAC hABC, frob_Vbc_Vabc hBC hABC,
    frob_comm (projAC v) (projAB v), frob_comm (projBC v) (projAB v),
    frob_comm (projBC v) (projAC v), frob_comm (projABC v) (projAB v),
    frob_comm (projABC v) (projAC v), frob_comm (projABC v) (projBC v)]
  ring

/-- Full orthogonal decomposition of the deduplicated quadratic form on `oneWayKer`. -/
theorem quadDistinct_decomp {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    (4 * (sDistinct a b c : ℝ))⁻¹ * quadDistinct a b c v =
      coeffDistinctAB a b c * frob (projAB v) (projAB v) +
      coeffDistinctAC a b c * frob (projAC v) (projAC v) +
      coeffDistinctBC a b c * frob (projBC v) (projBC v) +
      coeffDistinctTriple a b c * frob (projABC v) (projABC v) := by
  have hv_frob := frob_decomp ha hb hc hv
  have hsumI := sum_I_sq_eq ha v
  have hsumJ := sum_J_sq_eq hb v
  have hsumK := sum_K_sq_eq hc v
  have hqA : quadA a b c v =
      (a : ℝ) * b * c * (frob (projAB v) (projAB v) + frob (projAC v) (projAC v) +
        frob (projABC v) (projABC v)) := by
    rw [quadA_formula, hsumI, hv_frob]
    simp only [hv.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
    ring
  have hqB : quadB a b c v =
      (a : ℝ) * b * c * (frob (projAB v) (projAB v) + frob (projBC v) (projBC v) +
        frob (projABC v) (projABC v)) := by
    rw [quadB_formula, hsumJ, hv_frob]
    simp only [hv.2.1, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
    ring
  have hqC : quadC a b c v =
      (a : ℝ) * b * c * (frob (projAC v) (projAC v) + frob (projBC v) (projBC v) +
        frob (projABC v) (projABC v)) := by
    rw [quadC_formula, hsumK, hv_frob]
    simp only [hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
    ring
  have hqAB : quadDupAB a b c v =
      (a : ℝ) * b * (frob (projAB v) (projAB v) + frob (projABC v) (projABC v)) := by
    rw [quadDupAB_formula]
    simp only [hv.2.2, zero_pow two_ne_zero, add_zero, sum_sub_distrib, ← mul_sum, sum_k_i_j_sq]
    have h2 : ∑ k : Fin c, ∑ i : Fin a, (∑ j : Fin b, v (i, j, k)) ^ 2 =
        (b : ℝ) * frob (projAC v) (projAC v) := by
      rw [sum_comm]; exact hsumJ
    have h3 : ∑ k : Fin c, ∑ j : Fin b, (∑ i : Fin a, v (i, j, k)) ^ 2 =
        (a : ℝ) * frob (projBC v) (projBC v) := by
      rw [sum_comm]; exact hsumI
    rw [h2, h3, hv_frob]; ring
  have hqAC : quadDupAC a b c v =
      (a : ℝ) * c * (frob (projAC v) (projAC v) + frob (projABC v) (projABC v)) := by
    rw [quadDupAC_formula]
    simp only [hv.2.1, zero_pow two_ne_zero, add_zero, sum_sub_distrib, ← mul_sum, sum_j_i_k_sq]
    have h2 : ∑ j : Fin b, ∑ i : Fin a, (∑ k : Fin c, v (i, j, k)) ^ 2 =
        (c : ℝ) * frob (projAB v) (projAB v) := by
      rw [sum_comm]; exact hsumK
    rw [h2, hsumI, hv_frob]; ring
  have hqBC : quadDupBC a b c v =
      (b : ℝ) * c * (frob (projBC v) (projBC v) + frob (projABC v) (projABC v)) := by
    rw [quadDupBC_formula]
    simp only [hv.1, zero_pow two_ne_zero, add_zero, sum_sub_distrib, ← mul_sum, sum_i_j_k_sq]
    rw [hsumK, hsumJ, hv_frob]; ring
  rw [quadDistinct_eq, quadPlus, hqA, hqB, hqC, hqAB, hqAC, hqBC]
  unfold coeffDistinctAB coeffDistinctAC coeffDistinctBC coeffDistinctTriple
  ring

/-- Full orthogonal decomposition of the multiplicity-weighted quadratic form on `oneWayKer`. -/
theorem quadPlus_decomp {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    (4 * (sPlus a b c : ℝ))⁻¹ * quadPlus a b c v =
      coeffPlusPair a b c *
        (frob (projAB v) (projAB v) + frob (projAC v) (projAC v) + frob (projBC v) (projBC v)) +
      coeffPlusTriple a b c * frob (projABC v) (projABC v) := by
  have hv_frob := frob_decomp ha hb hc hv
  unfold quadPlus
  rw [quadA_formula, quadB_formula, quadC_formula,
      sum_I_sq_eq ha v, sum_J_sq_eq hb v, sum_K_sq_eq hc v, hv_frob]
  simp only [hv.1, hv.2.1, hv.2.2, zero_pow two_ne_zero, sum_const_zero, mul_zero, sub_zero, add_zero]
  unfold coeffPlusPair coeffPlusTriple
  ring

private theorem cast_choose_two {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right n]
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  have hcast : (((n * (n - 1)) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
    exact_mod_cast Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0)
  rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Trace of the deduplicated operator on `oneWayKer` equals `1` (general `a, b, c ≥ 2`). -/
theorem trace_distinct_eq_one {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ((a : ℝ) - 1) * (b - 1) * coeffDistinctAB a b c +
    ((a : ℝ) - 1) * (c - 1) * coeffDistinctAC a b c +
    ((b : ℝ) - 1) * (c - 1) * coeffDistinctBC a b c +
    ((a : ℝ) - 1) * (b - 1) * (c - 1) * coeffDistinctTriple a b c = 1 := by
  have hs_pos : 0 < sDistinct a b c := by
    rw [← card_U_all_eq_sDistinct]
    refine card_pos.mpr ?_
    have hA : (U_A a b c).Nonempty := by
      rw [← card_pos, card_U_A]
      exact Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos (by nlinarith))
    obtain ⟨u, hu⟩ := hA
    exact ⟨u, mem_union_left _ (mem_union_left _ hu)⟩
  have hs_ne : (sDistinct a b c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hs_formula : 4 * (sDistinct a b c : ℝ) =
      ((a : ℝ) - 1) * (b - 1) * ((a : ℝ) * b * (2 * c - 1)) +
      ((a : ℝ) - 1) * (c - 1) * ((a : ℝ) * c * (2 * b - 1)) +
      ((b : ℝ) - 1) * (c - 1) * ((b : ℝ) * c * (2 * a - 1)) +
      ((a : ℝ) - 1) * (b - 1) * (c - 1) * (3 * (a : ℝ) * b * c - a * b - a * c - b * c) := by
    have hle := dup_sum_le_sPlus a b c
    unfold sDistinct
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    unfold sPlus
    push_cast
    rw [cast_choose_two ha, cast_choose_two hb, cast_choose_two hc,
        cast_choose_two (by nlinarith : 2 ≤ b * c),
        cast_choose_two (by nlinarith : 2 ≤ a * c),
        cast_choose_two (by nlinarith : 2 ≤ a * b)]
    push_cast
    ring
  unfold coeffDistinctAB coeffDistinctAC coeffDistinctBC coeffDistinctTriple
  field_simp [hs_ne]
  linarith

/-- Trace of the multiplicity-weighted operator on `oneWayKer` also equals `1` (general `a, b, c ≥ 2`). -/
theorem trace_plus_eq_one {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (((a : ℝ) - 1) * (b - 1) + ((a : ℝ) - 1) * (c - 1) + ((b : ℝ) - 1) * (c - 1)) *
      coeffPlusPair a b c +
    ((a : ℝ) - 1) * (b - 1) * (c - 1) * coeffPlusTriple a b c = 1 := by
  have hs_pos : 0 < sPlus a b c := by
    unfold sPlus
    have h3 : 0 < a.choose 2 * (b * c).choose 2 :=
      Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos (by nlinarith))
    omega
  have hs_ne : (sPlus a b c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hs_formula : 4 * (sPlus a b c : ℝ) =
      (((a : ℝ) - 1) * (b - 1) + ((a : ℝ) - 1) * (c - 1) + ((b : ℝ) - 1) * (c - 1)) *
        (2 * (a : ℝ) * b * c) +
      ((a : ℝ) - 1) * (b - 1) * (c - 1) * (3 * (a : ℝ) * b * c) := by
    unfold sPlus
    push_cast
    rw [cast_choose_two ha, cast_choose_two hb, cast_choose_two hc,
        cast_choose_two (by nlinarith : 2 ≤ b * c),
        cast_choose_two (by nlinarith : 2 ≤ a * c),
        cast_choose_two (by nlinarith : 2 ≤ a * b)]
    push_cast
    ring
  unfold coeffPlusPair coeffPlusTriple
  field_simp [hs_ne]
  linarith

end ReflectedFiber.Multiplicity
