import ReflectedFiber.Applications.Multiplicity.Lists
import ReflectedFiber.Applications.Multiplicity.LimitBody
import ReflectedFiber.Cell
import ReflectedFiber.Applications.HigherMargins
import ReflectedFiber.Applications.RawWeights
import ReflectedFiber.Consequences.Formulas

/-!
# Three-way tables: proposal multiplicity, anisotropy, and two-way margins

Implements Chapter 51 (`paper/special.tex`, "Three-way tables and proposal multiplicity") and
Chapter 12 §2 (`paper/families.tex`, "The effect of repeated exchanges"), connecting to:

* HigherMargins (`ReflectedFiber.Applications.HigherMargins`): `OneWay.swapRep` cardinality equals
  `sDistinct a b c`, and `alt222Vec` / `alt222Moves` for `2 × 2 × 2` fixed two-way margins.
* Formulas (`ReflectedFiber.Consequences.Formulas`): positive limiting one-way margins yield
  `Consequences.PositivePoint`, so `nondegenerateFormula_of_positive` identifies the Theorem A
  effective matrix `C` with the general speed coefficients on `V_{ab} ⊕ V_{ac} ⊕ V_{bc} ⊕ V_{abc}`.
* RawWeights (`ReflectedFiber.RawWeights`): retaining duplicates corresponds to fixed positive
  proposal weights `w(g) = listMult(g) / s_+ ≥ 1 / s_+`, yielding uniform `Θ(D^2)` mixing
  estimates for both `P_w` and `K_w`.
* Binary `2 × 2 × 2` check: `s_+ = 18` vs `s = 12`, deduplicated isotropic speed `1/4` on all
  four contrast dimensions vs duplicate anisotropic speeds `2/9` (pairs) and `1/3` (triple),
  both with trace `1`.
* Fixed two-way margins: real kernel is `V_{abc}` only; at `2 × 2 × 2` the alternating `±1`
  generator `alt222Vec` has support size `8` (distinct from all 4-cell switches), fibers are
  integer intervals in its coefficient, and the half-lazy walk has parameter speed `1/4`.
-/

noncomputable section

open Finset Filter Topology
open ReflectedFiber.Consequences
open scoped RealInnerProductSpace

namespace ReflectedFiber.Multiplicity

/-! ### Indexing equivalences between `Fin (a * b * c)` and `Cell a b c` -/

/-- Equivalence between `Fin (a * b * c)` and `Cell a b c = Fin a × Fin b × Fin c`. -/
def cellEquiv (a b c : ℕ) : Fin (a * b * c) ≃ Cell a b c :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))).trans
    (Equiv.prodAssoc (Fin a) (Fin b) (Fin c))

/-- Equivalence between `Fin (a + b + c)` and `(Fin a ⊕ Fin b) ⊕ Fin c` for one-way margin rows. -/
def rowEquiv (a b c : ℕ) : Fin (a + b + c) ≃ (Fin a ⊕ Fin b) ⊕ Fin c :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- Pull back a vector in `E (a * b * c)` to `Arr a b c`. -/
def fromE {a b c : ℕ} (v : E (a * b * c)) : Arr a b c :=
  fun p => v ((cellEquiv a b c).symm p)

/-- Push forward an integer direction `Cell a b c → ℤ` to `Fin (a * b * c) → ℤ`. -/
def toFinInt {a b c : ℕ} (g : Cell a b c → ℤ) : Fin (a * b * c) → ℤ :=
  fun idx => g (cellEquiv a b c idx)

/-- Pull back an integer vector `Fin (a * b * c) → ℤ` to `Cell a b c → ℤ`. -/
def fromFinInt {a b c : ℕ} (g : Fin (a * b * c) → ℤ) : Cell a b c → ℤ :=
  fun p => g ((cellEquiv a b c).symm p)

theorem fromFinInt_toFinInt {a b c : ℕ} (g : Cell a b c → ℤ) :
    fromFinInt (toFinInt g) = g := by
  funext p; simp [fromFinInt, toFinInt]

theorem toFinInt_fromFinInt {a b c : ℕ} (g : Fin (a * b * c) → ℤ) :
    toFinInt (fromFinInt g) = g := by
  funext idx; simp [fromFinInt, toFinInt]

theorem toFinInt_injective (a b c : ℕ) : Function.Injective (toFinInt (a := a) (b := b) (c := c)) :=
  Function.LeftInverse.injective fromFinInt_toFinInt

theorem inner_toE_eq_frob {a b c : ℕ} (v : E (a * b * c)) (g : Cell a b c → ℤ) :
    ⟪v, toE (toFinInt g)⟫ = frob (fromE v) (toArr g) := by
  rw [PiLp.inner_apply]
  unfold frob fromE toArr toFinInt
  refine Fintype.sum_equiv (cellEquiv a b c) _ _ fun idx => ?_
  simp only [RCLike.inner_apply, conj_trivial, toE_apply, Equiv.symm_apply_apply]
  ring

theorem inner_eq_frob {a b c : ℕ} (v w : E (a * b * c)) :
    ⟪v, w⟫ = frob (fromE v) (fromE w) := by
  rw [PiLp.inner_apply]
  unfold frob fromE
  refine Fintype.sum_equiv (cellEquiv a b c) _ _ fun idx => ?_
  simp only [RCLike.inner_apply, conj_trivial, Equiv.symm_apply_apply]
  ring

/-! ### One-way margin constraint matrix and deduplicated `MoveData` -/

/-- One-way margin constraint matrix on `Fin (a * b * c)` with `a + b + c` rows. -/
def oneWayMat (a b c : ℕ) : Matrix (Fin (a + b + c)) (Fin (a * b * c)) ℤ :=
  fun r idx =>
    let p := cellEquiv a b c idx
    match rowEquiv a b c r with
    | Sum.inl (Sum.inl i) => if p.1 = i then 1 else 0
    | Sum.inl (Sum.inr j) => if p.2.1 = j then 1 else 0
    | Sum.inr k => if p.2.2 = k then 1 else 0

theorem oneWayMat_ker_iff {a b c : ℕ} (v : E (a * b * c)) :
    (∀ r : Fin (a + b + c), ∑ idx : Fin (a * b * c), (oneWayMat a b c r idx : ℝ) * v idx = 0) ↔
    fromE v ∈ oneWayKer a b c := by
  have hsum : ∀ r : Fin (a + b + c),
      ∑ idx : Fin (a * b * c), (oneWayMat a b c r idx : ℝ) * v idx =
      ∑ p : Cell a b c, (oneWayMat a b c r ((cellEquiv a b c).symm p) : ℝ) * fromE v p := fun r =>
    Fintype.sum_equiv (cellEquiv a b c) _ _ fun idx => by simp [fromE]
  simp_rw [hsum]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
    · have hi := h ((rowEquiv a b c).symm (Sum.inl (Sum.inl i)))
      simp only [oneWayMat, Equiv.apply_symm_apply] at hi
      rw [Fintype.sum_prod_type] at hi
      have hi' : ∑ i' : Fin a, ∑ p : Fin b × Fin c,
          ((if i' = i then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i', p.1, p.2) =
          ∑ j : Fin b, ∑ k : Fin c, fromE v (i, j, k) := by
        have h1 : ∀ i' : Fin a, ∑ p : Fin b × Fin c,
            ((if i' = i then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i', p.1, p.2) =
            if i' = i then ∑ j : Fin b, ∑ k : Fin c, fromE v (i', j, k) else 0 := by
          intro i'; split_ifs <;> simp [Fintype.sum_prod_type]
        simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
      exact hi'.symm.trans hi
    · have hj := h ((rowEquiv a b c).symm (Sum.inl (Sum.inr j)))
      simp only [oneWayMat, Equiv.apply_symm_apply] at hj
      rw [Fintype.sum_prod_type] at hj
      have hj' : ∑ i : Fin a, ∑ p : Fin b × Fin c,
          ((if p.1 = j then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, p.1, p.2) =
          ∑ i : Fin a, ∑ k : Fin c, fromE v (i, j, k) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        have h1 : ∀ j' : Fin b, ∑ k : Fin c,
            ((if j' = j then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, j', k) =
            if j' = j then ∑ k : Fin c, fromE v (i, j', k) else 0 := by
          intro j'; split_ifs <;> simp
        simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
      exact hj'.symm.trans hj
    · have hk := h ((rowEquiv a b c).symm (Sum.inr k))
      simp only [oneWayMat, Equiv.apply_symm_apply] at hk
      rw [Fintype.sum_prod_type] at hk
      have hk' : ∑ i : Fin a, ∑ p : Fin b × Fin c,
          ((if p.2 = k then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, p.1, p.2) =
          ∑ i : Fin a, ∑ j : Fin b, fromE v (i, j, k) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        have h1 : ∀ k' : Fin c,
            ((if k' = k then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, j, k') =
            if k' = k then fromE v (i, j, k') else 0 := by
          intro k'; split_ifs <;> simp
        simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
      exact hk'.symm.trans hk
  · intro hv r
    rcases hrow : rowEquiv a b c r with (i | j) | k
    · simp only [oneWayMat, hrow, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i' : Fin a, ∑ p : Fin b × Fin c,
          ((if i' = i then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i', p.1, p.2) =
          if i' = i then ∑ j : Fin b, ∑ k : Fin c, fromE v (i', j, k) else 0 := by
        intro i'; split_ifs <;> simp [Fintype.sum_prod_type]
      simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
      exact hv.1 i
    · simp only [oneWayMat, hrow, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin a, ∑ p : Fin b × Fin c,
          ((if p.1 = j then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, p.1, p.2) =
          ∑ k : Fin c, fromE v (i, j, k) := by
        intro i
        rw [Fintype.sum_prod_type]
        have h2 : ∀ j' : Fin b, ∑ k : Fin c,
            ((if j' = j then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, j', k) =
            if j' = j then ∑ k : Fin c, fromE v (i, j', k) else 0 := by
          intro j'; split_ifs <;> simp
        simp_rw [h2, sum_ite_eq', mem_univ, ite_true]
      simp_rw [h1]
      exact hv.2.1 j
    · simp only [oneWayMat, hrow, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin a, ∑ p : Fin b × Fin c,
          ((if p.2 = k then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, p.1, p.2) =
          ∑ j : Fin b, fromE v (i, j, k) := by
        intro i
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        have h2 : ∀ k' : Fin c,
            ((if k' = k then (1 : ℤ) else 0 : ℤ) : ℝ) * fromE v (i, j, k') =
            if k' = k then fromE v (i, j, k') else 0 := by
          intro k'; split_ifs <;> simp
        simp_rw [h2, sum_ite_eq', mem_univ, ite_true]
      simp_rw [h1]
      exact hv.2.2 k

/-- Choose one signed representative for each unsigned direction `u ∈ U_all a b c`. -/
def repOfUnsigned {a b c : ℕ} (u : Finset (Cell a b c → ℤ)) : Cell a b c → ℤ :=
  open Classical in
  if h : ∃ g, u = unsigned g then h.choose else 0

theorem repOfUnsigned_spec {a b c : ℕ} {u : Finset (Cell a b c → ℤ)}
    (hu : u ∈ U_all a b c) :
    u = unsigned (repOfUnsigned u) := by
  classical
  have hex : ∃ g, u = unsigned g := by
    simp only [U_all, mem_union, U_A, U_B, U_C, mem_image] at hu
    rcases hu with (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
    · exact ⟨dirA x, rfl⟩
    · exact ⟨dirB x, rfl⟩
    · exact ⟨dirC x, rfl⟩
  unfold repOfUnsigned
  rw [dite_eq_left hex]
  exact hex.choose_spec

private theorem sum_unitCell_jk {a b c : ℕ} (i i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) :
    ∑ j : Fin b, ∑ k : Fin c,
      ((if (i, j, k) = (i₀, j₀, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
      if i = i₀ then 1 else 0 := by
  by_cases hi : i = i₀
  · subst hi
    have h1 : ∀ j : Fin b, ∑ k : Fin c,
        ((if (i, j, k) = (i, j₀, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if j = j₀ then 1 else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        have h2 : ∀ k : Fin c,
            ((if (i, j, k) = (i, j, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
            if k = k₀ then 1 else 0 := fun k => by by_cases hk : k = k₀ <;> simp [hk]
        simp_rw [h2]; simp
      · simp [hj]
    simp_rw [h1]; simp
  · simp [hi]

private theorem sum_unitCell_ik {a b c : ℕ} (j : Fin b) (i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) :
    ∑ i : Fin a, ∑ k : Fin c,
      ((if (i, j, k) = (i₀, j₀, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
      if j = j₀ then 1 else 0 := by
  by_cases hj : j = j₀
  · subst hj
    have h1 : ∀ i : Fin a, ∑ k : Fin c,
        ((if (i, j, k) = (i₀, j, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have h2 : ∀ k : Fin c,
            ((if (i, j, k) = (i, j, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
            if k = k₀ then 1 else 0 := fun k => by by_cases hk : k = k₀ <;> simp [hk]
        simp_rw [h2]; simp
      · simp [hi]
    simp_rw [h1]; simp
  · simp [hj]

private theorem sum_unitCell_ij {a b c : ℕ} (k : Fin c) (i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) :
    ∑ i : Fin a, ∑ j : Fin b,
      ((if (i, j, k) = (i₀, j₀, k₀) then (1 : ℤ) else 0 : ℤ) : ℝ) =
      if k = k₀ then 1 else 0 := by
  by_cases hk : k = k₀
  · subst hk
    have h1 : ∀ i : Fin a, ∑ j : Fin b,
        ((if (i, j, k) = (i₀, j₀, k) then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have h2 : ∀ j : Fin b,
            ((if (i, j, k) = (i, j₀, k) then (1 : ℤ) else 0 : ℤ) : ℝ) =
            if j = j₀ then 1 else 0 := fun j => by by_cases hj : j = j₀ <;> simp [hj]
        simp_rw [h2]; simp
      · simp [hi]
    simp_rw [h1]; simp
  · simp [hk]

private theorem switchA_mem_oneWayKer {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    toArr (switchA i₁ i₂ j₁ j₂ k₁ k₂) ∈ oneWayKer a b c := by
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · simp only [toArr, switchA, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_jk]; ring
  · simp only [toArr, switchA, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_ik]; ring
  · simp only [toArr, switchA, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_ij]; ring

private theorem switchB_mem_oneWayKer {a b c : ℕ} (j₁ j₂ : Fin b) (i₁ i₂ : Fin a) (k₁ k₂ : Fin c) :
    toArr (switchB j₁ j₂ i₁ i₂ k₁ k₂) ∈ oneWayKer a b c := by
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · simp only [toArr, switchB, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_jk]; ring
  · simp only [toArr, switchB, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_ik]; ring
  · simp only [toArr, switchB, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_ij]; ring

private theorem switchC_mem_oneWayKer {a b c : ℕ} (k₁ k₂ : Fin c) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    toArr (switchC k₁ k₂ i₁ i₂ j₁ j₂) ∈ oneWayKer a b c := by
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · simp only [toArr, switchC, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_jk]; ring
  · simp only [toArr, switchC, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_ik]; ring
  · simp only [toArr, switchC, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      sum_sub_distrib, sum_add_distrib, unitCell, sum_unitCell_ij]; ring

theorem repOfUnsigned_ne_zero {a b c : ℕ} {u : Finset (Cell a b c → ℤ)}
    (hu : u ∈ U_all a b c) : repOfUnsigned u ≠ 0 := by
  have hspec := repOfUnsigned_spec hu
  have hsupp4 : (dirSupp (repOfUnsigned u)).card = 4 := by
    simp only [U_all, mem_union, U_A, U_B, U_C, mem_image] at hu
    rcases hu with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · simp only [idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
      have hcard := (switchA_supp_card_and_norm (ne_of_lt hx.1)
        (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))).1
      rcases unsigned_eq_iff.mp hspec.symm with h | h
      · rw [h]; exact hcard
      · rw [h, dirSupp_neg]; exact hcard
    · simp only [idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
      have hcard := (switchB_supp_card_and_norm (ne_of_lt hx.1)
        (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))).1
      rcases unsigned_eq_iff.mp hspec.symm with h | h
      · rw [h]; exact hcard
      · rw [h, dirSupp_neg]; exact hcard
    · simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
      have hcard := (switchC_supp_card_and_norm (ne_of_lt hx.1)
        (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))).1
      rcases unsigned_eq_iff.mp hspec.symm with h | h
      · rw [h]; exact hcard
      · rw [h, dirSupp_neg]; exact hcard
  intro h0
  rw [h0] at hsupp4
  simp [dirSupp] at hsupp4

/-- The deduplicated `MoveData` for `a × b × c` three-way tables with fixed one-way margins. -/
def threeWayMoveData {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    MoveData (a + b + c) (a * b * c) where
  A := oneWayMat a b c
  moves := (U_all a b c).image fun u => toFinInt (repOfUnsigned u)
  moves_nonempty := by
    refine Finset.Nonempty.image ?_ _
    have hA : (U_A a b c).Nonempty := by
      rw [← card_pos, card_U_A]
      exact Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos (by nlinarith))
    obtain ⟨u, hu⟩ := hA
    exact ⟨u, mem_union_left _ (mem_union_left _ hu)⟩
  ne_zero := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    intro h0
    apply repOfUnsigned_ne_zero hu
    exact toFinInt_injective a b c h0
  mulVec_eq_zero := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    have hker : toArr (repOfUnsigned u) ∈ oneWayKer a b c := by
      have hspec := repOfUnsigned_spec hu
      simp only [U_all, mem_union, U_A, U_B, U_C, mem_image] at hu
      rcases hu with (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
      · rcases unsigned_eq_iff.mp hspec.symm with h | h
        · rw [h]; exact switchA_mem_oneWayKer _ _ _ _ _ _
        · rw [h, toArr_neg]; exact (oneWayKer a b c).neg_mem (switchA_mem_oneWayKer _ _ _ _ _ _)
      · rcases unsigned_eq_iff.mp hspec.symm with h | h
        · rw [h]; exact switchB_mem_oneWayKer _ _ _ _ _ _
        · rw [h, toArr_neg]; exact (oneWayKer a b c).neg_mem (switchB_mem_oneWayKer _ _ _ _ _ _)
      · rcases unsigned_eq_iff.mp hspec.symm with h | h
        · rw [h]; exact switchC_mem_oneWayKer _ _ _ _ _ _
        · rw [h, toArr_neg]; exact (oneWayKer a b c).neg_mem (switchC_mem_oneWayKer _ _ _ _ _ _)
    have hreal : ∀ r, ∑ idx, (oneWayMat a b c r idx : ℝ) * toE (toFinInt (repOfUnsigned u)) idx = 0 := by
      rw [oneWayMat_ker_iff]
      have heq : fromE (toE (toFinInt (repOfUnsigned u))) = toArr (repOfUnsigned u) := by
        funext p; simp [fromE, toFinInt, toArr]
      rw [heq]; exact hker
    funext r
    have hr := hreal r
    simp only [toE_apply] at hr
    change ∑ idx, oneWayMat a b c r idx * toFinInt (repOfUnsigned u) idx = 0
    exact_mod_cast hr
  neg_notMem := by
    intro g hg hneg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨u', hu', hneg'⟩ := mem_image.mp hneg
    have hrep : repOfUnsigned u' = -repOfUnsigned u :=
      toFinInt_injective a b c hneg'
    have huu' : u' = u := by
      rw [repOfUnsigned_spec hu', repOfUnsigned_spec hu, hrep, unsigned_neg]
    subst huu'
    apply repOfUnsigned_ne_zero hu
    funext p
    have hp := congrFun hrep p
    simp only [Pi.neg_apply, Pi.zero_apply] at hp ⊢
    omega

theorem threeWayMoveData_s {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (threeWayMoveData ha hb hc).s = sDistinct a b c := by
  unfold MoveData.s threeWayMoveData
  dsimp only
  rw [card_image_of_injOn, card_U_all_eq_sDistinct]
  intro u hu v hv huv
  have hrep : repOfUnsigned u = repOfUnsigned v := toFinInt_injective a b c huv
  rw [repOfUnsigned_spec hu, repOfUnsigned_spec hv, hrep]

theorem threeWayMoveData_quad_eq {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (v : E (a * b * c)) :
    ∑ g ∈ (threeWayMoveData ha hb hc).moves, ⟪v, toE g⟫ ^ 2 =
      quadDistinct a b c (fromE v) := by
  unfold threeWayMoveData quadDistinct
  dsimp only
  rw [sum_image]
  · refine sum_congr rfl fun u hu => ?_
    rw [inner_toE_eq_frob, ← quadUnsigned_unsigned (repOfUnsigned_ne_zero hu), ← repOfUnsigned_spec hu]
  · intro u hu w hw huw
    have hrep : repOfUnsigned u = repOfUnsigned w := toFinInt_injective a b c huw
    rw [repOfUnsigned_spec hu, repOfUnsigned_spec hw, hrep]

/-! ### Connection to 46 (`HigherMargins` / `OneWay.swapRep`) -/

/-- Read an integer table on `∀ t : Fin 3, ThreeLv _ _ _ t` as one on `Cell a b c`. -/
private def pullCell {a b c : ℕ}
    (f : (∀ t : Fin 3, HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c) t) → ℤ) : Cell a b c → ℤ :=
  fun p => f (HigherMargins.threeCell p.1 p.2.1 p.2.2)

private theorem threeCell_eta {a b c : ℕ}
    (q : ∀ t : Fin 3, HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c) t) :
    HigherMargins.threeCell (q 0) (q 1) (q 2) = q := by
  funext t; fin_cases t <;> rfl

private theorem threeCell_inj {a b c : ℕ} {i i' : Fin a} {j j' : Fin b} {k k' : Fin c} :
    (HigherMargins.threeCell i j k = HigherMargins.threeCell i' j' k') ↔
      ((i, j, k) = (i', j', k')) := by
  constructor
  · intro h
    have h0 : i = i' := congrFun h 0
    have h1 : j = j' := congrFun h 1
    have h2 : k = k' := congrFun h 2
    rw [h0, h1, h2]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

private theorem pullCell_injective (a b c : ℕ) :
    Function.Injective (pullCell (a := a) (b := b) (c := c)) := by
  intro f g h
  funext q
  rw [← threeCell_eta q]
  exact congrFun h (q 0, q 1, q 2)

private theorem pullCell_single {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    pullCell (Pi.single (HigherMargins.threeCell i j k) 1) = unitCell (i, j, k) := by
  funext ⟨i', j', k'⟩
  simp only [pullCell, unitCell, Pi.single_apply, threeCell_inj]

private theorem pullCell_dir {a b c : ℕ}
    (u v : ∀ t : Fin 3, HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c) t) (t : Fin 3) :
    pullCell (FiberMix.OneWay.dir u v t) =
      pullCell (Pi.single (Function.update u t (v t)) 1) +
        pullCell (Pi.single (Function.update v t (u t)) 1) -
        pullCell (Pi.single u 1) - pullCell (Pi.single v 1) := rfl

private theorem pullCell_dir_zero {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    pullCell (FiberMix.OneWay.dir (HigherMargins.threeCell i₁ j₁ k₁)
      (HigherMargins.threeCell i₂ j₂ k₂) 0) = -switchA i₁ i₂ j₁ j₂ k₁ k₂ := by
  have h1 : Function.update (HigherMargins.threeCell i₁ j₁ k₁) (0 : Fin 3)
      (HigherMargins.threeCell i₂ j₂ k₂ 0) = HigherMargins.threeCell i₂ j₁ k₁ := by
    funext t; fin_cases t <;> rfl
  have h2 : Function.update (HigherMargins.threeCell i₂ j₂ k₂) (0 : Fin 3)
      (HigherMargins.threeCell i₁ j₁ k₁ 0) = HigherMargins.threeCell i₁ j₂ k₂ := by
    funext t; fin_cases t <;> rfl
  rw [pullCell_dir, h1, h2]
  simp only [pullCell_single, switchA]
  abel

private theorem pullCell_dir_one {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    pullCell (FiberMix.OneWay.dir (HigherMargins.threeCell i₁ j₁ k₁)
      (HigherMargins.threeCell i₂ j₂ k₂) 1) = -switchB j₁ j₂ i₁ i₂ k₁ k₂ := by
  have h1 : Function.update (HigherMargins.threeCell i₁ j₁ k₁) (1 : Fin 3)
      (HigherMargins.threeCell i₂ j₂ k₂ 1) = HigherMargins.threeCell i₁ j₂ k₁ := by
    funext t; fin_cases t <;> rfl
  have h2 : Function.update (HigherMargins.threeCell i₂ j₂ k₂) (1 : Fin 3)
      (HigherMargins.threeCell i₁ j₁ k₁ 1) = HigherMargins.threeCell i₂ j₁ k₂ := by
    funext t; fin_cases t <;> rfl
  rw [pullCell_dir, h1, h2]
  simp only [pullCell_single, switchB]
  abel

private theorem pullCell_dir_two {a b c : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) (k₁ k₂ : Fin c) :
    pullCell (FiberMix.OneWay.dir (HigherMargins.threeCell i₁ j₁ k₁)
      (HigherMargins.threeCell i₂ j₂ k₂) 2) = -switchC k₁ k₂ i₁ i₂ j₁ j₂ := by
  have h1 : Function.update (HigherMargins.threeCell i₁ j₁ k₁) (2 : Fin 3)
      (HigherMargins.threeCell i₂ j₂ k₂ 2) = HigherMargins.threeCell i₁ j₁ k₂ := by
    funext t; fin_cases t <;> rfl
  have h2 : Function.update (HigherMargins.threeCell i₂ j₂ k₂) (2 : Fin 3)
      (HigherMargins.threeCell i₁ j₁ k₁ 2) = HigherMargins.threeCell i₂ j₂ k₁ := by
    funext t; fin_cases t <;> rfl
  rw [pullCell_dir, h1, h2]
  simp only [pullCell_single, switchC]
  abel

/-- A nonzero axis-1 switch, with its labels in any order, is listed in `U_A`. -/
private theorem unsigned_switchA_mem {a b c : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b} {k₁ k₂ : Fin c}
    (h : switchA i₁ i₂ j₁ j₂ k₁ k₂ ≠ 0) : unsigned (switchA i₁ i₂ j₁ j₂ k₁ k₂) ∈ U_A a b c := by
  have hi : i₁ ≠ i₂ := by rintro rfl; apply h; unfold switchA; abel
  have hq : finProdFinEquiv (j₁, k₁) ≠ finProdFinEquiv (j₂, k₂) := by
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    apply h; unfold switchA; abel
  have key : ∀ (i i' : Fin a) (q q' : Fin b × Fin c), i < i' →
      finProdFinEquiv q < finProdFinEquiv q' →
      unsigned (switchA i i' q.1 q'.1 q.2 q'.2) ∈ U_A a b c := by
    intro i i' q q' h1 h2
    refine mem_image.mpr ⟨((i, i'), (finProdFinEquiv q, finProdFinEquiv q')), ?_, ?_⟩
    · simp only [idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2⟩
    · simp only [dirA, Equiv.symm_apply_apply]
  have hs1 : switchA i₁ i₂ j₁ j₂ k₁ k₂ = -switchA i₁ i₂ j₂ j₁ k₂ k₁ := by unfold switchA; abel
  have hs2 : switchA i₁ i₂ j₁ j₂ k₁ k₂ = -switchA i₂ i₁ j₁ j₂ k₁ k₂ := by unfold switchA; abel
  have hs3 : switchA i₁ i₂ j₁ j₂ k₁ k₂ = switchA i₂ i₁ j₂ j₁ k₂ k₁ := by unfold switchA; abel
  rcases lt_or_gt_of_ne hi with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2
  · exact key _ _ (j₁, k₁) (j₂, k₂) h1 h2
  · rw [hs1, unsigned_neg]; exact key _ _ (j₂, k₂) (j₁, k₁) h1 h2
  · rw [hs2, unsigned_neg]; exact key _ _ (j₁, k₁) (j₂, k₂) h1 h2
  · rw [hs3]; exact key _ _ (j₂, k₂) (j₁, k₁) h1 h2

/-- A nonzero axis-2 switch, with its labels in any order, is listed in `U_B`. -/
private theorem unsigned_switchB_mem {a b c : ℕ} {j₁ j₂ : Fin b} {i₁ i₂ : Fin a} {k₁ k₂ : Fin c}
    (h : switchB j₁ j₂ i₁ i₂ k₁ k₂ ≠ 0) : unsigned (switchB j₁ j₂ i₁ i₂ k₁ k₂) ∈ U_B a b c := by
  have hi : j₁ ≠ j₂ := by rintro rfl; apply h; unfold switchB; abel
  have hq : finProdFinEquiv (i₁, k₁) ≠ finProdFinEquiv (i₂, k₂) := by
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    apply h; unfold switchB; abel
  have key : ∀ (j j' : Fin b) (q q' : Fin a × Fin c), j < j' →
      finProdFinEquiv q < finProdFinEquiv q' →
      unsigned (switchB j j' q.1 q'.1 q.2 q'.2) ∈ U_B a b c := by
    intro j j' q q' h1 h2
    refine mem_image.mpr ⟨((j, j'), (finProdFinEquiv q, finProdFinEquiv q')), ?_, ?_⟩
    · simp only [idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2⟩
    · simp only [dirB, Equiv.symm_apply_apply]
  have hs1 : switchB j₁ j₂ i₁ i₂ k₁ k₂ = -switchB j₁ j₂ i₂ i₁ k₂ k₁ := by unfold switchB; abel
  have hs2 : switchB j₁ j₂ i₁ i₂ k₁ k₂ = -switchB j₂ j₁ i₁ i₂ k₁ k₂ := by unfold switchB; abel
  have hs3 : switchB j₁ j₂ i₁ i₂ k₁ k₂ = switchB j₂ j₁ i₂ i₁ k₂ k₁ := by unfold switchB; abel
  rcases lt_or_gt_of_ne hi with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2
  · exact key _ _ (i₁, k₁) (i₂, k₂) h1 h2
  · rw [hs1, unsigned_neg]; exact key _ _ (i₂, k₂) (i₁, k₁) h1 h2
  · rw [hs2, unsigned_neg]; exact key _ _ (i₁, k₁) (i₂, k₂) h1 h2
  · rw [hs3]; exact key _ _ (i₂, k₂) (i₁, k₁) h1 h2

/-- A nonzero axis-3 switch, with its labels in any order, is listed in `U_C`. -/
private theorem unsigned_switchC_mem {a b c : ℕ} {k₁ k₂ : Fin c} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b}
    (h : switchC k₁ k₂ i₁ i₂ j₁ j₂ ≠ 0) : unsigned (switchC k₁ k₂ i₁ i₂ j₁ j₂) ∈ U_C a b c := by
  have hi : k₁ ≠ k₂ := by rintro rfl; apply h; unfold switchC; abel
  have hq : finProdFinEquiv (i₁, j₁) ≠ finProdFinEquiv (i₂, j₂) := by
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    apply h; unfold switchC; abel
  have key : ∀ (k k' : Fin c) (q q' : Fin a × Fin b), k < k' →
      finProdFinEquiv q < finProdFinEquiv q' →
      unsigned (switchC k k' q.1 q'.1 q.2 q'.2) ∈ U_C a b c := by
    intro k k' q q' h1 h2
    refine mem_image.mpr ⟨((k, k'), (finProdFinEquiv q, finProdFinEquiv q')), ?_, ?_⟩
    · simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2⟩
    · simp only [dirC, Equiv.symm_apply_apply]
  have hs1 : switchC k₁ k₂ i₁ i₂ j₁ j₂ = -switchC k₁ k₂ i₂ i₁ j₂ j₁ := by unfold switchC; abel
  have hs2 : switchC k₁ k₂ i₁ i₂ j₁ j₂ = -switchC k₂ k₁ i₁ i₂ j₁ j₂ := by unfold switchC; abel
  have hs3 : switchC k₁ k₂ i₁ i₂ j₁ j₂ = switchC k₂ k₁ i₂ i₁ j₂ j₁ := by unfold switchC; abel
  rcases lt_or_gt_of_ne hi with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2
  · exact key _ _ (i₁, j₁) (i₂, j₂) h1 h2
  · rw [hs1, unsigned_neg]; exact key _ _ (i₂, j₂) (i₁, j₁) h1 h2
  · rw [hs2, unsigned_neg]; exact key _ _ (i₁, j₁) (i₂, j₂) h1 h2
  · rw [hs3]; exact key _ _ (i₂, j₂) (i₁, j₁) h1 h2

/-- The signed directions of HigherMargins, read on `Cell a b c`, are exactly the nonzero vectors
`±g` listed in `U_all`. -/
private theorem image_swapDirs_eq_biUnion (a b c : ℕ) :
    (FiberMix.OneWay.swapDirs (HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c))).image pullCell =
      (U_all a b c).biUnion id := by
  classical
  ext g
  simp only [mem_image, mem_biUnion, id]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hf0, u, v, t, rfl⟩ := FiberMix.OneWay.mem_swapDirs.mp hf
    have hne : pullCell (FiberMix.OneWay.dir u v t) ≠ 0 := fun h =>
      hf0 (pullCell_injective a b c (h.trans rfl))
    rw [← threeCell_eta u, ← threeCell_eta v] at hne ⊢
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl | rfl
    · rw [pullCell_dir_zero] at hne ⊢
      exact ⟨_, mem_union_left _ (mem_union_left _ (unsigned_switchA_mem (neg_ne_zero.mp hne))),
        by simp [unsigned]⟩
    · rw [pullCell_dir_one] at hne ⊢
      exact ⟨_, mem_union_left _ (mem_union_right _ (unsigned_switchB_mem (neg_ne_zero.mp hne))),
        by simp [unsigned]⟩
    · rw [pullCell_dir_two] at hne ⊢
      exact ⟨_, mem_union_right _ (unsigned_switchC_mem (neg_ne_zero.mp hne)),
        by simp [unsigned]⟩
  · rintro ⟨u, hu, hgu⟩
    -- It suffices to realise `-r` for one signed representative `r` of `u`.
    have hsuff : ∀ r : Cell a b c → ℤ, u = unsigned r →
        (∃ p q t, pullCell (FiberMix.OneWay.dir p q t) = -r) →
        ∃ f ∈ FiberMix.OneWay.swapDirs (HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c)),
          pullCell f = g := by
      rintro r hr ⟨p, q, t, hp⟩
      have hr0 : r ≠ 0 := by
        intro h0
        have hrep := repOfUnsigned_spec hu
        rw [hr, h0] at hrep
        have hz := repOfUnsigned_ne_zero hu
        rw [hr, h0] at hz
        rcases unsigned_eq_iff.mp hrep with h | h
        · exact hz h.symm
        · exact hz (neg_eq_zero.mp h.symm)
      have hmem : FiberMix.OneWay.dir p q t ∈
          FiberMix.OneWay.swapDirs (HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c)) := by
        refine FiberMix.OneWay.dir_mem_swapDirs fun h0 => ?_
        rw [h0] at hp
        exact hr0 (neg_eq_zero.mp (hp.symm.trans rfl))
      rw [hr] at hgu
      simp only [unsigned, mem_insert, mem_singleton] at hgu
      rcases hgu with rfl | rfl
      · refine ⟨_, FiberMix.OneWay.neg_mem_swapDirs hmem, ?_⟩
        change -pullCell (FiberMix.OneWay.dir p q t) = g
        rw [hp, neg_neg]
      · exact ⟨_, hmem, hp⟩
    have hu' := hu
    simp only [U_all, mem_union, U_A, U_B, U_C, mem_image] at hu'
    rcases hu' with (⟨x, _, hx⟩ | ⟨x, _, hx⟩) | ⟨x, _, hx⟩
    · exact hsuff _ hx.symm ⟨_, _, _, pullCell_dir_zero _ _ _ _ _ _⟩
    · exact hsuff _ hx.symm ⟨_, _, _, pullCell_dir_one _ _ _ _ _ _⟩
    · exact hsuff _ hx.symm ⟨_, _, _, pullCell_dir_two _ _ _ _ _ _⟩

/-- The deduplicated count `sDistinct a b c` agrees with the cardinality of `OneWay.swapRep`
from HigherMargins (`HigherMargins` / `FiberMix.OneWay`). -/
theorem card_swapRep_eq_sDistinct {a b c : ℕ} :
    (FiberMix.OneWay.swapRep (HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c))).card =
      sDistinct a b c := by
  classical
  let Lv := HigherMargins.ThreeLv (Fin a) (Fin b) (Fin c)
  have h2card : 2 * (FiberMix.OneWay.swapRep Lv).card = (FiberMix.OneWay.swapDirs Lv).card := by
    have hunion : FiberMix.OneWay.swapDirs Lv =
        FiberMix.OneWay.swapRep Lv ∪ (FiberMix.OneWay.swapRep Lv).image (-·) := by
      ext g
      rw [FiberMix.OneWay.mem_swapDirs_iff_rep, mem_union, mem_image]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨-g, h, neg_neg g⟩
      · rintro (h | ⟨f, hf, rfl⟩)
        · exact Or.inl h
        · right; simpa using hf
    have hdisj : Disjoint (FiberMix.OneWay.swapRep Lv)
        ((FiberMix.OneWay.swapRep Lv).image (-·)) := by
      rw [Finset.disjoint_left]
      intro g hg hneg
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hneg
      exact FiberMix.OneWay.neg_notMem_swapRep hf hg
    rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective]
    omega
  have hdisj : Set.PairwiseDisjoint (U_all a b c : Set (Finset (Cell a b c → ℤ))) id := by
    intro u hu v hv huv
    change Disjoint u v
    rw [Finset.disjoint_left]
    intro g hgu hgv
    have hmem : ∀ w ∈ U_all a b c, g ∈ w → w = unsigned g := by
      intro w hw hgw
      rw [repOfUnsigned_spec hw] at hgw
      simp only [unsigned, mem_insert, mem_singleton] at hgw
      exact (repOfUnsigned_spec hw).trans (unsigned_eq_iff.mpr hgw).symm
    exact huv ((hmem u hu hgu).trans (hmem v hv hgv).symm)
  have hcard_u : ∀ u ∈ U_all a b c, (id u).card = 2 := by
    intro u hu
    change u.card = 2
    rw [repOfUnsigned_spec hu]
    refine card_pair fun heq => repOfUnsigned_ne_zero hu ?_
    funext p
    have hp := congrFun heq p
    simp only [Pi.neg_apply, Pi.zero_apply] at hp ⊢
    omega
  have hcard_dirs : (FiberMix.OneWay.swapDirs Lv).card = 2 * sDistinct a b c := by
    rw [← card_image_of_injective _ (pullCell_injective a b c), image_swapDirs_eq_biUnion,
      card_biUnion hdisj, sum_congr rfl hcard_u, sum_const, card_U_all_eq_sDistinct, smul_eq_mul,
      mul_comm]
  exact Nat.eq_of_mul_eq_mul_left two_pos (h2card.trans hcard_dirs)

/-! ### Connection to 21 (`Consequences.Formulas`): positive margin limits and effective matrix -/

/-- Each one-way margin divided by the scale `F.scale k` tends to a strictly positive limit
`(α, β, γ)`. -/
def HasPositiveMarginLimits {a b c : ℕ} {ha : 2 ≤ a} {hb : 2 ≤ b} {hc : 2 ≤ c}
    (F : FiberFamily (threeWayMoveData ha hb hc)) : Prop :=
  ∃ (α : Fin a → ℝ) (β : Fin b → ℝ) (γ : Fin c → ℝ),
    (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧ (∀ k, 0 < γ k) ∧
    (∀ i, Tendsto (fun n => (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) /
      (F.scale n : ℝ)) atTop (𝓝 (α i))) ∧
    (∀ j, Tendsto (fun n => (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inr j))) : ℝ) /
      (F.scale n : ℝ)) atTop (𝓝 (β j))) ∧
    (∀ k, Tendsto (fun n => (F.rhs n ((rowEquiv a b c).symm (Sum.inr k)) : ℝ) /
      (F.scale n : ℝ)) atTop (𝓝 (γ k)))

/-- The matrix of one-way margins is nonnegative and every cell lies in an axis-1 margin. -/
theorem covers_threeWay {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    LimitBody.Covers (threeWayMoveData ha hb hc) := by
  constructor
  · intro r idx
    change 0 ≤ oneWayMat a b c r idx
    unfold oneWayMat
    rcases rowEquiv a b c r with (i | j) | k <;> dsimp only <;> split_ifs <;> norm_num
  · intro idx
    refine ⟨(rowEquiv a b c).symm (Sum.inl (Sum.inl (cellEquiv a b c idx).1)), ?_⟩
    change 1 ≤ oneWayMat a b c _ idx
    simp [oneWayMat]

/-- Strictly positive limiting one-way margins `α, β, γ` give real product solutions
`α_n β_n γ_n / T_n^2` with the exact margins, converging to the strictly positive product
`α β γ / T^2` (special.tex Ch. 51 §1). -/
theorem approx_of_marginLimits {a b c : ℕ} {ha : 2 ≤ a} {hb : 2 ≤ b} {hc : 2 ≤ c}
    {F : FiberFamily (threeWayMoveData ha hb hc)} (hlim : HasPositiveMarginLimits F) :
    ∃ p q, LimitBody.Approx F p q := by
  obtain ⟨α, β, γ, hα, hβ, hγ, htα, htβ, htγ⟩ := hlim
  have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  -- For every n, the three margin sums all equal the total count N_n of any feasible state.
  have htotals : ∀ n : ℕ,
      let ra : Fin a → ℝ := fun i => F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i)))
      let rb : Fin b → ℝ := fun j => F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inr j)))
      let rc : Fin c → ℝ := fun k => F.rhs n ((rowEquiv a b c).symm (Sum.inr k))
      ∑ i, ra i = ∑ j, rb j ∧ ∑ i, ra i = ∑ k, rc k := by
    intro n
    obtain ⟨z, hz⟩ := F.nonempty n
    have hzA : ∀ r, ∑ idx, (oneWayMat a b c r idx : ℝ) * (z idx : ℝ) = (F.rhs n r : ℝ) := by
      intro r
      have h := congrFun hz.2 r
      simp only [Matrix.mulVec, dotProduct] at h
      exact_mod_cast h
    have hsumA : ∑ i : Fin a, (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) =
        ∑ idx : Fin (a * b * c), (z idx : ℝ) := by
      simp_rw [← hzA, oneWayMat, Equiv.apply_symm_apply]
      rw [sum_comm]
      refine sum_congr rfl fun idx _ => ?_
      have h1 : ∀ i : Fin a,
          ((if (cellEquiv a b c idx).1 = i then (1 : ℤ) else 0 : ℤ) : ℝ) * (z idx : ℝ) =
          if i = (cellEquiv a b c idx).1 then (z idx : ℝ) else 0 := by
        intro i; by_cases hi : i = (cellEquiv a b c idx).1 <;> simp [hi, eq_comm]
      simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
    have hsumB : ∑ j : Fin b, (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inr j))) : ℝ) =
        ∑ idx : Fin (a * b * c), (z idx : ℝ) := by
      simp_rw [← hzA, oneWayMat, Equiv.apply_symm_apply]
      rw [sum_comm]
      refine sum_congr rfl fun idx _ => ?_
      have h1 : ∀ j : Fin b,
          ((if (cellEquiv a b c idx).2.1 = j then (1 : ℤ) else 0 : ℤ) : ℝ) * (z idx : ℝ) =
          if j = (cellEquiv a b c idx).2.1 then (z idx : ℝ) else 0 := by
        intro j; by_cases hj : j = (cellEquiv a b c idx).2.1 <;> simp [hj, eq_comm]
      simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
    have hsumC : ∑ k : Fin c, (F.rhs n ((rowEquiv a b c).symm (Sum.inr k)) : ℝ) =
        ∑ idx : Fin (a * b * c), (z idx : ℝ) := by
      simp_rw [← hzA, oneWayMat, Equiv.apply_symm_apply]
      rw [sum_comm]
      refine sum_congr rfl fun idx _ => ?_
      have h1 : ∀ k : Fin c,
          ((if (cellEquiv a b c idx).2.2 = k then (1 : ℤ) else 0 : ℤ) : ℝ) * (z idx : ℝ) =
          if k = (cellEquiv a b c idx).2.2 then (z idx : ℝ) else 0 := by
        intro k; by_cases hk : k = (cellEquiv a b c idx).2.2 <;> simp [hk, eq_comm]
      simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
    exact ⟨hsumA.trans hsumB.symm, hsumA.trans hsumC.symm⟩
  -- Let T = ∑ i, α i > 0, and consider the scaled product solution x_n(i,j,k) = α_n(i) β_n(j) γ_n(k) / T_n^2.
  let T : ℝ := ∑ i : Fin a, α i
  have hT_pos : 0 < T := sum_pos (fun i _ => hα i) univ_nonempty
  have hTlim : Tendsto (fun n => ∑ i : Fin a,
      (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) / (F.scale n : ℝ))
      atTop (𝓝 T) := by
    have hfin : ∀ s : Finset (Fin a), Tendsto (fun n => ∑ i ∈ s,
        (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) / (F.scale n : ℝ))
        atTop (𝓝 (∑ i ∈ s, α i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        simp only [sum_insert hx]
        exact (htα x).add ih
    exact hfin univ
  have hcell_lim : ∀ p : Cell a b c,
      Tendsto (fun n =>
        ((F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl p.1))) : ℝ) / (F.scale n : ℝ)) *
        ((F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inr p.2.1))) : ℝ) / (F.scale n : ℝ)) *
        ((F.rhs n ((rowEquiv a b c).symm (Sum.inr p.2.2)) : ℝ) / (F.scale n : ℝ)) /
        (∑ i : Fin a, (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) /
          (F.scale n : ℝ)) ^ 2)
      atTop (𝓝 (α p.1 * β p.2.1 * γ p.2.2 / T ^ 2)) := fun p =>
    (((htα p.1).mul (htβ p.2.1)).mul (htγ p.2.2)).div (hTlim.pow 2) (pow_ne_zero 2 hT_pos.ne')
  refine ⟨fun n => WithLp.toLp 2 fun idx =>
      ((F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl (cellEquiv a b c idx).1))) : ℝ) /
        (F.scale n : ℝ)) *
      ((F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inr (cellEquiv a b c idx).2.1))) : ℝ) /
        (F.scale n : ℝ)) *
      ((F.rhs n ((rowEquiv a b c).symm (Sum.inr (cellEquiv a b c idx).2.2)) : ℝ) /
        (F.scale n : ℝ)) /
      (∑ i : Fin a, (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) /
        (F.scale n : ℝ)) ^ 2,
    WithLp.toLp 2 fun idx => α (cellEquiv a b c idx).1 * β (cellEquiv a b c idx).2.1 *
      γ (cellEquiv a b c idx).2.2 / T ^ 2, covers_threeWay ha hb hc, fun idx => ?_, ?_, ?_⟩
  · exact div_pos (mul_pos (mul_pos (hα _) (hβ _)) (hγ _)) (pow_pos hT_pos 2)
  · exact ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_pi_nhds.2 fun idx => hcell_lim (cellEquiv a b c idx))
  filter_upwards [hTlim.eventually (Ioi_mem_nhds hT_pos)] with n hTn r
  let αn : Fin a → ℝ := fun i =>
    (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inl i))) : ℝ) / (F.scale n : ℝ)
  let βn : Fin b → ℝ := fun j =>
    (F.rhs n ((rowEquiv a b c).symm (Sum.inl (Sum.inr j))) : ℝ) / (F.scale n : ℝ)
  let γn : Fin c → ℝ := fun k =>
    (F.rhs n ((rowEquiv a b c).symm (Sum.inr k)) : ℝ) / (F.scale n : ℝ)
  let Tn : ℝ := ∑ i : Fin a, αn i
  have hTn_ne : Tn ≠ 0 := ne_of_gt hTn
  have hsumβ : ∑ j : Fin b, βn j = Tn := by
    simp only [βn, αn, Tn, ← sum_div, (htotals n).1]
  have hsumγ : ∑ k : Fin c, γn k = Tn := by
    simp only [γn, αn, Tn, ← sum_div, (htotals n).2]
  let x : E (a * b * c) := WithLp.toLp 2 fun idx =>
    let p := cellEquiv a b c idx
    αn p.1 * βn p.2.1 * γn p.2.2 / Tn ^ 2
  have hsum : ∑ idx : Fin (a * b * c), (oneWayMat a b c r idx : ℝ) * x idx =
      ∑ p : Cell a b c, (oneWayMat a b c r ((cellEquiv a b c).symm p) : ℝ) *
        (αn p.1 * βn p.2.1 * γn p.2.2 / Tn ^ 2) :=
    Fintype.sum_equiv (cellEquiv a b c) _ _ fun idx => by simp [x]
  change ∑ idx : Fin (a * b * c), (oneWayMat a b c r idx : ℝ) * x idx = _
  rw [hsum]
  rcases hrow : rowEquiv a b c r with (i | j) | k
  · have hr_eq : r = (rowEquiv a b c).symm (Sum.inl (Sum.inl i)) :=
      (Equiv.eq_symm_apply _).mpr hrow
    simp only [oneWayMat, hrow, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i' : Fin a, ∑ p : Fin b × Fin c,
        ((if i' = i then (1 : ℤ) else 0 : ℤ) : ℝ) * (αn i' * βn p.1 * γn p.2 / Tn ^ 2) =
        if i' = i then ∑ j : Fin b, ∑ k : Fin c, (αn i' * βn j * γn k / Tn ^ 2) else 0 := by
      intro i'; split_ifs <;> simp [Fintype.sum_prod_type]
    simp_rw [h1, sum_ite_eq', mem_univ, ite_true, ← sum_div, ← mul_sum, ← sum_mul]
    rw [← mul_sum, hsumβ, hsumγ, hr_eq]
    change αn i * Tn * Tn / Tn ^ 2 = αn i
    field_simp [hTn_ne]
  · have hr_eq : r = (rowEquiv a b c).symm (Sum.inl (Sum.inr j)) :=
      (Equiv.eq_symm_apply _).mpr hrow
    simp only [oneWayMat, hrow, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin a, ∑ p : Fin b × Fin c,
        ((if p.1 = j then (1 : ℤ) else 0 : ℤ) : ℝ) * (αn i * βn p.1 * γn p.2 / Tn ^ 2) =
        ∑ k : Fin c, (αn i * βn j * γn k / Tn ^ 2) := by
      intro i
      rw [Fintype.sum_prod_type]
      have h2 : ∀ j' : Fin b, ∑ k : Fin c,
          ((if j' = j then (1 : ℤ) else 0 : ℤ) : ℝ) * (αn i * βn j' * γn k / Tn ^ 2) =
          if j' = j then ∑ k : Fin c, (αn i * βn j' * γn k / Tn ^ 2) else 0 := by
        intro j'; split_ifs <;> simp
      simp_rw [h2, sum_ite_eq', mem_univ, ite_true]
    simp_rw [h1, ← sum_div, ← mul_sum, ← sum_mul]
    rw [hsumγ, hr_eq]
    change Tn * βn j * Tn / Tn ^ 2 = βn j
    field_simp [hTn_ne]
  · have hr_eq : r = (rowEquiv a b c).symm (Sum.inr k) :=
      (Equiv.eq_symm_apply _).mpr hrow
    simp only [oneWayMat, hrow, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin a, ∑ p : Fin b × Fin c,
        ((if p.2 = k then (1 : ℤ) else 0 : ℤ) : ℝ) * (αn i * βn p.1 * γn p.2 / Tn ^ 2) =
        ∑ j : Fin b, (αn i * βn j * γn k / Tn ^ 2) := by
      intro i
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      have h2 : ∀ k' : Fin c,
          ((if k' = k then (1 : ℤ) else 0 : ℤ) : ℝ) * (αn i * βn j * γn k' / Tn ^ 2) =
          if k' = k then (αn i * βn j * γn k' / Tn ^ 2) else 0 := by
        intro k'; split_ifs <;> simp
      simp_rw [h2, sum_ite_eq', mem_univ, ite_true]
    simp_rw [h1, ← sum_div, ← sum_mul, ← mul_sum]
    rw [hsumβ, ← sum_mul, hr_eq]
    change Tn * Tn * γn k / Tn ^ 2 = γn k
    field_simp [hTn_ne]

/-- Strictly positive limiting one-way margins supply `Consequences.PositivePoint`. -/
theorem positivePoint_of_marginLimits {a b c : ℕ} {ha : 2 ≤ a} {hb : 2 ≤ b} {hc : 2 ≤ c}
    {F : FiberFamily (threeWayMoveData ha hb hc)} (hlim : HasPositiveMarginLimits F) :
    Consequences.PositivePoint F := by
  obtain ⟨p, q, h⟩ := approx_of_marginLimits hlim
  exact h.positivePoint

/-- **Main effective-matrix formula for deduplicated three-way exchanges** (via Formulas):
under strictly positive limiting one-way margins, the Theorem A effective matrix `C` acts on
`V = V_{ab} ⊕ V_{ac} ⊕ V_{bc} ⊕ V_{abc}` with general speed coefficients
`ab(2c-1)/(4s)`, `ac(2b-1)/(4s)`, `bc(2a-1)/(4s)`, and `(3abc - ab - ac - bc)/(4s)`. -/
theorem effective_threeWay_distinct {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    {F : FiberFamily (threeWayMoveData ha hb hc)} (hlim : HasPositiveMarginLimits F)
    (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) :
    (∀ v : E (a * b * c), v ∈ S.V ↔ fromE v ∈ oneWayKer a b c) ∧
    (∀ v : S.V, ⟪C v, v⟫ =
      coeffDistinctAB a b c * frob (projAB (fromE v.1)) (projAB (fromE v.1)) +
      coeffDistinctAC a b c * frob (projAC (fromE v.1)) (projAC (fromE v.1)) +
      coeffDistinctBC a b c * frob (projBC (fromE v.1)) (projBC (fromE v.1)) +
      coeffDistinctTriple a b c * frob (projABC (fromE v.1)) (projABC (fromE v.1))) ∧
    (∀ v : S.V, fromE v.1 ∈ Vab a b c → ⟪C v, v⟫ = coeffDistinctAB a b c * ⟪v.1, v.1⟫) ∧
    (∀ v : S.V, fromE v.1 ∈ Vac a b c → ⟪C v, v⟫ = coeffDistinctAC a b c * ⟪v.1, v.1⟫) ∧
    (∀ v : S.V, fromE v.1 ∈ Vbc a b c → ⟪C v, v⟫ = coeffDistinctBC a b c * ⟪v.1, v.1⟫) ∧
    (∀ v : S.V, fromE v.1 ∈ Vabc a b c → ⟪C v, v⟫ = coeffDistinctTriple a b c * ⟪v.1, v.1⟫) := by
  have hpos := positivePoint_of_marginLimits hlim
  have hV : ∀ v : E (a * b * c), v ∈ S.V ↔ fromE v ∈ oneWayKer a b c := fun v =>
    (mem_V_iff_of_positive S hpos v).trans (oneWayMat_ker_iff v)
  have hquad : ∀ v : S.V, ⟪C v, v⟫ = (4 * (sDistinct a b c : ℝ))⁻¹ * quadDistinct a b c (fromE v.1) := by
    intro v
    rw [nondegenerateFormula_of_positive S Λ hpos hC v v]
    have hprob : (threeWayMoveData ha hb hc).prob = (4 * (sDistinct a b c : ℝ))⁻¹ := by
      unfold MoveData.prob
      rw [threeWayMoveData_s ha hb hc, one_div]
    rw [hprob]
    congr 1
    rw [← threeWayMoveData_quad_eq ha hb hc v.1]
    exact sum_congr rfl fun g _ => (sq _).symm
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hquad v]
    exact quadDistinct_decomp (by omega) (by omega) (by omega) ((hV v.1).mp v.2)
  · intro v hv
    rw [hquad v, quadDistinct_on_Vab hv, inner_eq_frob]
    unfold coeffDistinctAB; ring
  · intro v hv
    rw [hquad v, quadDistinct_on_Vac hv, inner_eq_frob]
    unfold coeffDistinctAC; ring
  · intro v hv
    rw [hquad v, quadDistinct_on_Vbc hv, inner_eq_frob]
    unfold coeffDistinctBC; ring
  · intro v hv
    rw [hquad v, quadDistinct_on_Vabc hv, inner_eq_frob]
    unfold coeffDistinctTriple; ring

/-- The hypotheses of Theorem A follow from strictly positive limiting one-way margins alone: the
scaled fibers converge to the full constrained body `{x ≥ 0 : A x = A q} - q`, no coordinate stays
bounded, and the effective matrix exists and is the limit of the finite-width matrices. Its
coefficients are given by `effective_threeWay_distinct`. -/
theorem exists_effective_threeWay {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    {F : FiberFamily (threeWayMoveData ha hb hc)} (hlim : HasPositiveMarginLimits F) :
    ∃ (q : E (a * b * c)) (S : ScalingLimit F) (Λ : BoundedLabels F) (C : S.V →L[ℝ] S.V),
      (∀ j, 0 < q j) ∧
      S.K = (fun x => x - q) '' LimitBody.body (threeWayMoveData ha hb hc) q ∧
      Λ.H = ∅ ∧ IsEffective S Λ C ∧
      ∀ v, Tendsto (fun k => S.widthForm k v) atTop (𝓝 ⟪C v, v⟫) := by
  obtain ⟨p, q, h⟩ := approx_of_marginLimits hlim
  obtain ⟨S, hS⟩ := h.exists_scalingLimit
  obtain ⟨C, hC, hw⟩ := Cell.theoremA S h.labels
  exact ⟨q, S, h.labels, C, h.pos, hS, rfl, hC, hw⟩

/-- Pythagoras for the four components. -/
theorem frob_self_decomp {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {v : Arr a b c}
    (hv : v ∈ oneWayKer a b c) :
    frob v v = frob (projAB v) (projAB v) + frob (projAC v) (projAC v) +
      frob (projBC v) (projBC v) + frob (projABC v) (projABC v) := by
  have h1 := projAB_mem hv
  have h2 := projAC_mem hv
  have h3 := projBC_mem hv
  have h4 := projABC_mem ha hb hc hv
  conv_lhs => rw [decomp_eq v]
  simp only [frob_add_left, frob_add_right]
  rw [frob_comm (projAC v) (projAB v), frob_comm (projBC v) (projAB v),
    frob_comm (projBC v) (projAC v), frob_comm (projABC v) (projAB v),
    frob_comm (projABC v) (projAC v), frob_comm (projABC v) (projBC v),
    frob_Vab_Vac h1 h2, frob_Vab_Vbc h1 h3, frob_Vab_Vabc h1 h4, frob_Vac_Vbc h2 h3,
    frob_Vac_Vabc h2 h4, frob_Vbc_Vabc h3 h4]
  ring

/-! ### Connection to 42 (`RawWeights`): multiplicity-weighted walk for the three flattened lists -/

/-- The fixed proposal weights on `threeWayMoveData` induced by drawing uniformly from the
three flattened lists with duplicates retained (`w(g) = listMult(g) / s_+`). -/
def multWeights {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    FiberMix.Weights (Gaussian.fmMoves (threeWayMoveData ha hb hc)) where
  w := fun g => (listMult a b c (unsigned (fromFinInt g.1)) : ℝ) / (sPlus a b c : ℝ)
  nonneg := fun g => by positivity
  total := by
    have hs_pos : 0 < sPlus a b c := by
      unfold sPlus
      have h1 : 0 < a.choose 2 * (b * c).choose 2 :=
        Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos (by nlinarith))
      omega
    have hs_ne : (sPlus a b c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    rw [← sum_div]
    have hcoe : ∑ g : ↥(Gaussian.fmMoves (threeWayMoveData ha hb hc)).val,
        (listMult a b c (unsigned (fromFinInt g.1)) : ℝ) =
        ∑ g ∈ (threeWayMoveData ha hb hc).moves,
          (listMult a b c (unsigned (fromFinInt g)) : ℝ) :=
      Finset.sum_coe_sort (Gaussian.fmMoves (threeWayMoveData ha hb hc)).val
        (fun g => (listMult a b c (unsigned (fromFinInt g)) : ℝ))
    have hsum : ∑ g ∈ (threeWayMoveData ha hb hc).moves,
        (listMult a b c (unsigned (fromFinInt g)) : ℝ) = (sPlus a b c : ℝ) := by
      unfold threeWayMoveData
      dsimp only
      rw [sum_image]
      · have heq : ∀ u ∈ U_all a b c,
            (listMult a b c (unsigned (fromFinInt (toFinInt (repOfUnsigned u)))) : ℝ) =
            (listMult a b c u : ℝ) := by
          intro u hu
          rw [fromFinInt_toFinInt, ← repOfUnsigned_spec hu]
        rw [sum_congr rfl heq, ← Nat.cast_sum, sum_listMult]
      · intro u hu v hv huv
        have hrep : repOfUnsigned u = repOfUnsigned v := toFinInt_injective a b c huv
        rw [repOfUnsigned_spec hu, repOfUnsigned_spec hv, hrep]
    rw [hcoe, hsum, div_self hs_ne]

/-- Every distinct direction has multiplicity `1` or `2`, hence weight at least `1 / s_+ > 0`. -/
theorem multWeights_ge_inv_sPlus {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (g : ↥(Gaussian.fmMoves (threeWayMoveData ha hb hc)).val) :
    (sPlus a b c : ℝ)⁻¹ ≤ (multWeights ha hb hc).w g := by
  have hmem : g.1 ∈ (threeWayMoveData ha hb hc).moves := g.2
  obtain ⟨u, hu, hgu⟩ := mem_image.mp hmem
  have hu_eq : unsigned (fromFinInt g.1) = u := by
    rw [← hgu, fromFinInt_toFinInt, ← repOfUnsigned_spec hu]
  have h1 : (1 : ℝ) ≤ (listMult a b c u : ℝ) := by
    rcases listMult_mem_one_two hu with h | h <;> rw [h] <;> norm_num
  have hs_pos : (0 : ℝ) < (sPlus a b c : ℝ) := by
    have hnat : 0 < sPlus a b c := by
      unfold sPlus
      have h2 : 0 < a.choose 2 * (b * c).choose 2 :=
        Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos (by nlinarith))
      omega
    exact_mod_cast hnat
  change (sPlus a b c : ℝ)⁻¹ ≤ (listMult a b c (unsigned (fromFinInt g.1)) : ℝ) / (sPlus a b c : ℝ)
  rw [hu_eq, ← one_div]
  exact div_le_div_of_nonneg_right h1 hs_pos.le

/-- The weighted outer-product quadratic form `(1/4) ∑ w(g) ⟨v, g⟩^2` for `multWeights` equals
`(4 s_+)⁻¹ quadPlus`, acting by `2abc/(4s_+)` on pair spaces and `3abc/(4s_+)` on `V_{abc}`. -/
theorem multWeights_quad_eq {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (v : E (a * b * c)) :
    (4 : ℝ)⁻¹ * ∑ g : ↥(Gaussian.fmMoves (threeWayMoveData ha hb hc)).val,
      (multWeights ha hb hc).w g * ⟪v, toE g.1⟫ ^ 2 =
    (4 * (sPlus a b c : ℝ))⁻¹ * quadPlus a b c (fromE v) := by
  have hcoe : ∑ g : ↥(Gaussian.fmMoves (threeWayMoveData ha hb hc)).val,
      (multWeights ha hb hc).w g * ⟪v, toE g.1⟫ ^ 2 =
      ∑ g ∈ (threeWayMoveData ha hb hc).moves,
        ((listMult a b c (unsigned (fromFinInt g)) : ℝ) / (sPlus a b c : ℝ)) * ⟪v, toE g⟫ ^ 2 :=
    Finset.sum_coe_sort (Gaussian.fmMoves (threeWayMoveData ha hb hc)).val
      (fun g => ((listMult a b c (unsigned (fromFinInt g)) : ℝ) / (sPlus a b c : ℝ)) * ⟪v, toE g⟫ ^ 2)
  rw [hcoe]
  have hsum : ∑ g ∈ (threeWayMoveData ha hb hc).moves,
      ((listMult a b c (unsigned (fromFinInt g)) : ℝ) / (sPlus a b c : ℝ)) * ⟪v, toE g⟫ ^ 2 =
      (sPlus a b c : ℝ)⁻¹ * quadPlus a b c (fromE v) := by
    unfold threeWayMoveData
    dsimp only
    rw [sum_image]
    · rw [← sum_listMult_quadUnsigned, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [fromFinInt_toFinInt, ← repOfUnsigned_spec hu, inner_toE_eq_frob,
          ← quadUnsigned_unsigned (repOfUnsigned_ne_zero hu), ← repOfUnsigned_spec hu]
      ring
    · intro u hu w hw huw
      have hrep : repOfUnsigned u = repOfUnsigned w := toFinInt_injective a b c huw
      rw [repOfUnsigned_spec hu, repOfUnsigned_spec hw, hrep]
  rw [hsum]
  ring

/-- Uniform `Θ(D^2)` gap and mixing time estimates for the multiplicity-weighted walk (both
half-lazy `P_w` and rejection-only `K_w`) via RawWeights (`RawWeights.fixed`). -/
theorem multWeights_mixing {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ c₀ C₀ d₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < d₀ ∧
      RawWeights.Both (multWeights ha hb hc) c₀ C₀ d₀ := by
  refine RawWeights.fixed (multWeights ha hb hc) fun g => ?_
  have hs_pos : (0 : ℝ) < (sPlus a b c : ℝ) := by
    have hnat : 0 < sPlus a b c := by
      unfold sPlus
      have h2 : 0 < a.choose 2 * (b * c).choose 2 :=
        Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos (by nlinarith))
      omega
    exact_mod_cast hnat
  exact lt_of_lt_of_le (inv_pos.mpr hs_pos) (multWeights_ge_inv_sPlus ha hb hc g)

/-! ### Binary `2 × 2 × 2` check (special.tex Ch. 51 §4, families.tex Ch. 12 §2) -/

/-- At `a = b = c = 2`: each flattened list has 6 directions, each duplicate family has 2,
`s_+ = 18`, and `s = 12`. -/
theorem binary_counts :
    (idxA 2 2 2).card = 6 ∧
    (idxB 2 2 2).card = 6 ∧
    (idxC 2 2 2).card = 6 ∧
    (dupAB 2 2 2).card = 2 ∧
    (dupAC 2 2 2).card = 2 ∧
    (dupBC 2 2 2).card = 2 ∧
    sPlus 2 2 2 = 18 ∧
    sDistinct 2 2 2 = 12 := by
  rw [card_idxA, card_idxB, card_idxC, card_dupAB, card_dupAC, card_dupBC]
  unfold sDistinct sPlus
  decide

/-- At `a = b = c = 2`: deduplication gives isotropic speed `1/4` on all four contrast dimensions,
while keeping duplicates gives `2/9` on pair directions and `1/3` on the triple direction.
Both operators have trace `1`. -/
theorem binary_coefficients :
    coeffDistinctAB 2 2 2 = 1 / 4 ∧
    coeffDistinctAC 2 2 2 = 1 / 4 ∧
    coeffDistinctBC 2 2 2 = 1 / 4 ∧
    coeffDistinctTriple 2 2 2 = 1 / 4 ∧
    coeffPlusPair 2 2 2 = 2 / 9 ∧
    coeffPlusTriple 2 2 2 = 1 / 3 ∧
    (3 * coeffPlusPair 2 2 2 + coeffPlusTriple 2 2 2 = 1) ∧
    (coeffDistinctAB 2 2 2 + coeffDistinctAC 2 2 2 +
      coeffDistinctBC 2 2 2 + coeffDistinctTriple 2 2 2 = 1) := by
  have h18 : sPlus 2 2 2 = 18 := binary_counts.2.2.2.2.2.2.1
  have h12 : sDistinct 2 2 2 = 12 := binary_counts.2.2.2.2.2.2.2
  unfold coeffDistinctAB coeffDistinctAC coeffDistinctBC coeffDistinctTriple
    coeffPlusPair coeffPlusTriple
  rw [h18, h12]
  norm_num

/-- In the binary cube the effective matrix of the deduplicated walk is `1/4` times the identity on
the whole four-dimensional contrast space. -/
theorem binary_effective {F : FiberFamily (threeWayMoveData (le_refl 2) (le_refl 2) (le_refl 2))}
    (hlim : HasPositiveMarginLimits F) (S : ScalingLimit F) (Λ : BoundedLabels F)
    {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) (v : S.V) :
    ⟪C v, v⟫ = 1 / 4 * ⟪v.1, v.1⟫ := by
  obtain ⟨hV, hq, -⟩ := effective_threeWay_distinct _ _ _ hlim S Λ hC
  obtain ⟨h1, h2, h3, h4, -⟩ := binary_coefficients
  rw [hq v, h1, h2, h3, h4, inner_eq_frob,
    frob_self_decomp two_pos two_pos two_pos ((hV v.1).1 v.2)]
  ring

/-- In the binary cube the outer products weighted by the three lists with duplicates act by `2/9` on
the pair components and `1/3` on the triple component. -/
theorem binary_multWeights_quad (v : E (2 * 2 * 2)) (hv : fromE v ∈ oneWayKer 2 2 2) :
    (4 : ℝ)⁻¹ * ∑ g : ↥(Gaussian.fmMoves
        (threeWayMoveData (le_refl 2) (le_refl 2) (le_refl 2))).val,
      (multWeights (le_refl 2) (le_refl 2) (le_refl 2)).w g * ⟪v, toE g.1⟫ ^ 2 =
    2 / 9 * (frob (projAB (fromE v)) (projAB (fromE v)) +
      frob (projAC (fromE v)) (projAC (fromE v)) + frob (projBC (fromE v)) (projBC (fromE v))) +
    1 / 3 * frob (projABC (fromE v)) (projABC (fromE v)) := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := binary_coefficients
  rw [multWeights_quad_eq, quadPlus_decomp two_pos two_pos two_pos hv, h5, h6]

/-! ### Fixed two-way margins and the alternating `2 × 2 × 2` generator (special.tex Ch. 51 §4) -/

/-- `V_{abc}` is the real kernel of the matrix of all three two-way margins. -/
theorem mem_twoWayKer_iff {a b c : ℕ} (v : Arr a b c) :
    v ∈ twoWayKer a b c ↔
      (FiberMix.pairMargins (Fin a) (Fin b) (Fin c) ℝ).mulVec v = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext r
    rcases r with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩
    · simpa using h3 i j
    · simpa using h2 i k
    · simpa using h1 j k
  · intro h
    refine ⟨fun j k => ?_, fun i k => ?_, fun i j => ?_⟩
    · simpa using congrFun h (Sum.inr (Sum.inr (j, k)))
    · simpa using congrFun h (Sum.inr (Sum.inl (i, k)))
    · simpa using congrFun h (Sum.inl (i, j))

/-- When all three two-way margins are fixed, only `V_{abc}` survives in the real kernel:
its intersection with `V_{ab} + V_{ac} + V_{bc}` is `{0}`. -/
theorem twoWayKer_inf_pairs_eq_bot (a b c : ℕ) :
    twoWayKer a b c ⊓ (Vab a b c ⊔ Vac a b c ⊔ Vbc a b c) = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hv_abc, hv_pairs⟩
  change v ∈ Vab a b c ⊔ Vac a b c ⊔ Vbc a b c at hv_pairs
  rw [Submodule.mem_sup] at hv_pairs
  obtain ⟨u₁₂, hu₁₂, u₃, hu₃, rfl⟩ := hv_pairs
  rw [Submodule.mem_sup] at hu₁₂
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu₁₂
  have hsum : u₁ + u₂ + u₃ + (-(u₁ + u₂ + u₃)) = 0 := by abel
  have hneg : -(u₁ + u₂ + u₃) ∈ Vabc a b c := (Vabc a b c).neg_mem hv_abc
  obtain ⟨h1, h2, h3, _⟩ := decomp_unique hu₁ hu₂ hu₃ hneg hsum
  simp [h1, h2, h3]

/-- Explicit parity formula for `HigherMargins.alt222Vec`: `(-1)^(i + j + k)`. -/
theorem alt222Vec_parity (i j k : Fin 2) :
    HigherMargins.alt222Vec (i, j, k) = (-1 : ℤ) ^ (i.val + j.val + k.val) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- `HigherMargins.alt222Vec` has support size `8` and squared Frobenius norm `8`. -/
theorem alt222Vec_supp_and_norm :
    (dirSupp HigherMargins.alt222Vec).card = 8 ∧
    frob (toArr HigherMargins.alt222Vec) (toArr HigherMargins.alt222Vec) = 8 := by
  refine ⟨by decide, ?_⟩
  rw [frob_self_eq_sum_sq]
  have hval : ∀ p : Cell 2 2 2, toArr HigherMargins.alt222Vec p ^ 2 = 1 := by
    rintro ⟨i, j, k⟩
    simp only [toArr, alt222Vec_parity]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
  simp_rw [hval]
  simp

/-- The alternating generator `alt222Vec` is distinct (even up to sign) from every 4-cell
one-way exchange switch in `U_all 2 2 2`. -/
theorem alt222Vec_not_mem_U_all :
    unsigned HigherMargins.alt222Vec ∉ U_all 2 2 2 := by
  intro hu
  have hsupp4 : (dirSupp HigherMargins.alt222Vec).card = 4 := by
    simp only [U_all, mem_union, U_A, U_B, U_C, mem_image] at hu
    rcases hu with (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩) | ⟨x, hx, heq⟩
    · simp only [idxA, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
      have hcard := (switchA_supp_card_and_norm (ne_of_lt hx.1)
        (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))).1
      rcases unsigned_eq_iff.mp heq.symm with h | h
      · rw [h]; exact hcard
      · rw [h, dirSupp_neg]; exact hcard
    · simp only [idxB, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
      have hcard := (switchB_supp_card_and_norm (ne_of_lt hx.1)
        (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))).1
      rcases unsigned_eq_iff.mp heq.symm with h | h
      · rw [h]; exact hcard
      · rw [h, dirSupp_neg]; exact hcard
    · simp only [idxC, mem_product, ltPairs, mem_filter, mem_univ, true_and] at hx
      have hcard := (switchC_supp_card_and_norm (ne_of_lt hx.1)
        (finProdFinEquiv.symm.injective.ne (ne_of_lt hx.2))).1
      rcases unsigned_eq_iff.mp heq.symm with h | h
      · rw [h]; exact hcard
      · rw [h, dirSupp_neg]; exact hcard
  have hsupp8 := alt222Vec_supp_and_norm.1
  omega

/-- On `2 × 2 × 2` with fixed two-way margins, every nonempty fiber is an integer interval
in the coefficient of `alt222Vec` (determined solely by nonnegativity of the 8 entries). -/
theorem twoWay222_fiber_interval (b : FiberMix.PairRow (Fin 2) (Fin 2) (Fin 2) → ℤ)
    (x₀ : FiberMix.State (FiberMix.pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) b) :
    ∃ (tMin tMax : ℤ), tMin ≤ 0 ∧ 0 ≤ tMax ∧
      (∀ x : FiberMix.State (FiberMix.pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) b,
        ∃! t : ℤ, tMin ≤ t ∧ t ≤ tMax ∧ x.val = x₀.val + t • HigherMargins.alt222Vec) ∧
      (∀ t : ℤ, tMin ≤ t → t ≤ tMax →
        ∃ x : FiberMix.State (FiberMix.pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) b,
          x.val = x₀.val + t • HigherMargins.alt222Vec) := by
  let Spos : Finset (Cell 2 2 2) := univ.filter fun p => HigherMargins.alt222Vec p = 1
  let Sneg : Finset (Cell 2 2 2) := univ.filter fun p => HigherMargins.alt222Vec p = -1
  have hSpos : Spos.Nonempty := ⟨(0, 0, 0), by simp [Spos, alt222Vec_parity]⟩
  have hSneg : Sneg.Nonempty := ⟨(0, 0, 1), by simp [Sneg, alt222Vec_parity]⟩
  let tMin : ℤ := -(Spos.inf' hSpos fun p => x₀.val p)
  let tMax : ℤ := Sneg.inf' hSneg fun p => x₀.val p
  have htMin0 : tMin ≤ 0 := by
    have h0 : 0 ≤ Spos.inf' hSpos fun p => x₀.val p :=
      Finset.le_inf' hSpos _ fun p _ => x₀.property.1 p
    omega
  have htMax0 : 0 ≤ tMax := Finset.le_inf' hSneg _ fun p _ => x₀.property.1 p
  have hpm : ∀ p : Cell 2 2 2, HigherMargins.alt222Vec p = 1 ∨ HigherMargins.alt222Vec p = -1 := by
    rintro ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hfeas : ∀ t : ℤ,
      (∀ p : Cell 2 2 2, 0 ≤ x₀.val p + t * HigherMargins.alt222Vec p) ↔
      (tMin ≤ t ∧ t ≤ tMax) := by
    intro t
    constructor
    · intro hnn
      refine ⟨?_, ?_⟩
      · have hle : -t ≤ Spos.inf' hSpos fun p => x₀.val p := by
          refine Finset.le_inf' hSpos _ fun p hp => ?_
          have hp1 : HigherMargins.alt222Vec p = 1 := (mem_filter.mp hp).2
          have h := hnn p
          rw [hp1, mul_one] at h
          omega
        omega
      · refine Finset.le_inf' hSneg _ fun p hp => ?_
        have hp1 : HigherMargins.alt222Vec p = -1 := (mem_filter.mp hp).2
        have h := hnn p
        rw [hp1] at h
        omega
    · rintro ⟨hlo, hhi⟩ p
      rcases hpm p with hp1 | hp1
      · have hmem : p ∈ Spos := mem_filter.mpr ⟨mem_univ p, hp1⟩
        have hle : Spos.inf' hSpos (fun q => x₀.val q) ≤ x₀.val p :=
          Finset.inf'_le (fun q => x₀.val q) hmem
        rw [hp1, mul_one]; omega
      · have hmem : p ∈ Sneg := mem_filter.mpr ⟨mem_univ p, hp1⟩
        have hle : Sneg.inf' hSneg (fun q => x₀.val q) ≤ x₀.val p :=
          Finset.inf'_le (fun q => x₀.val q) hmem
        rw [hp1]; omega
  have hker_alt : (FiberMix.pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ).mulVec HigherMargins.alt222Vec = 0 :=
    (HigherMargins.alt222Moves.property.2 _ (mem_singleton_self _)).2.1
  have hdiff_eq : ∀ d : Cell 2 2 2 → ℤ,
      d ∈ FiberMix.lineKer (Fin 2) (Fin 2) (Fin 2) ℤ →
      d = d (0, 0, 0) • HigherMargins.alt222Vec := by
    intro d hd
    have heq := FiberMix.eq_extend_of_mem (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) hd
    have hfun : (fun f : FiberMix.FreeBox (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) =>
        d (f.1.1, f.2.1.1, f.2.2.1)) = d (0, 0, 0) • (fun _ => (1 : ℤ)) := by
      funext ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      simp [hi0, hj0, hk0]
    funext p
    have hsmul := congrFun ((FiberMix.extendₗ (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)).map_smul
      (d (0, 0, 0)) (fun _ => (1 : ℤ))) p
    calc d p = FiberMix.extend (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)
          (fun f => d (f.1.1, f.2.1.1, f.2.2.1)) p := congrFun heq p
      _ = FiberMix.extend (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)
          (d (0, 0, 0) • fun _ => (1 : ℤ)) p := by rw [hfun]
      _ = (d (0, 0, 0) • HigherMargins.alt222Vec) p := by
          simpa [FiberMix.extendₗ, HigherMargins.alt222Vec] using hsmul
  refine ⟨tMin, tMax, htMin0, htMax0, ?_, ?_⟩
  · intro x
    have hdk : x.val - x₀.val ∈ FiberMix.lineKer (Fin 2) (Fin 2) (Fin 2) ℤ := by
      rw [FiberMix.mem_lineKer, Matrix.mulVec_sub, x.property.2, x₀.property.2, sub_self]
    let t : ℤ := (x.val - x₀.val) (0, 0, 0)
    have hxt : x.val = x₀.val + t • HigherMargins.alt222Vec := by
      have h1 := hdiff_eq (x.val - x₀.val) hdk
      funext p
      have hp := congrFun h1 p
      change x.val p - x₀.val p = t * HigherMargins.alt222Vec p at hp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    have hbounds : tMin ≤ t ∧ t ≤ tMax := by
      rw [← hfeas t]
      intro p
      have hp := x.property.1 p
      rw [hxt] at hp
      simpa using hp
    refine ⟨t, ⟨hbounds.1, hbounds.2, hxt⟩, fun t' ⟨_, _, ht'⟩ => ?_⟩
    have h0 := congrFun (ht'.symm.trans hxt) (0, 0, 0)
    have halt0 : HigherMargins.alt222Vec (0, 0, 0) = 1 := by decide
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, halt0, mul_one] at h0
    omega
  · intro t hlo hhi
    refine ⟨⟨x₀.val + t • HigherMargins.alt222Vec, ?_, ?_⟩, rfl⟩
    · intro p
      have := (hfeas t).mpr ⟨hlo, hhi⟩ p
      simpa using this
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, x₀.property.2, hker_alt, smul_zero, add_zero]

/-- For the single-generator half-lazy walk `{alt222Vec}` (`s = 1`), the per-direction weight is
`1 / (4 s) = 1 / 4`, giving parameter diffusion speed `1 / 4` (and `8 / 4 = 2` in the ambient
array Frobenius norm since `‖alt222Vec‖^2 = 8`). -/
theorem twoWay222_parameter_speed :
    HigherMargins.alt222Moves.val.card = 1 ∧
    (1 : ℝ) / (4 * (HigherMargins.alt222Moves.val.card : ℝ)) = 1 / 4 ∧
    (1 : ℝ) / (4 * (HigherMargins.alt222Moves.val.card : ℝ)) *
      frob (toArr HigherMargins.alt222Vec) (toArr HigherMargins.alt222Vec) = 2 := by
  have hc : HigherMargins.alt222Moves.val.card = 1 := by
    simp [HigherMargins.alt222Moves]
  refine ⟨hc, ?_, ?_⟩
  · rw [hc]; norm_num
  · rw [hc, alt222Vec_supp_and_norm.2]; norm_num

end ReflectedFiber.Multiplicity
