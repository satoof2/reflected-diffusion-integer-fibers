module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Orthogonal decomposition of the one-way margin kernel on three-way tables

Implements Chapter 51 §1 ("The orthogonal decomposition") of `paper/special.tex`
for `a × b × c` arrays:

* `oneWayKer a b c`: displacements preserving all three one-way margins.
* `twoWayKer a b c` (= `Vabc a b c`): displacements preserving all three two-way margins.
* `Vab a b c`, `Vac a b c`, `Vbc a b c`, `Vabc a b c`: pairwise orthogonal subspaces
  with `oneWayKer = Vab ⊕ Vac ⊕ Vbc ⊕ Vabc`.
* `sum_sq_sub_lt`: the 1D identity `∑_{i < j} (x i - x j)^2 = n ∑ x_i^2 - (∑ x_i)^2`.
* `rect_quad_sum`: the 2D rectangle-switch outer-product quadratic form identity.
-/

@[expose] public section

noncomputable section

open Finset

namespace ReflectedFiber.Multiplicity

/-- Cells of an `a × b × c` three-way array. -/
abbrev Cell (a b c : ℕ) := Fin a × Fin b × Fin c

/-- Real `a × b × c` arrays. -/
abbrev Arr (a b c : ℕ) := Cell a b c → ℝ

/-- Frobenius inner product on `a × b × c` arrays. -/
def frob {a b c : ℕ} (u v : Arr a b c) : ℝ :=
  ∑ p : Cell a b c, u p * v p

theorem frob_comm {a b c : ℕ} (u v : Arr a b c) : frob u v = frob v u := by
  unfold frob
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem frob_add_left {a b c : ℕ} (u₁ u₂ v : Arr a b c) :
    frob (u₁ + u₂) v = frob u₁ v + frob u₂ v := by
  simp only [frob, Pi.add_apply, add_mul, sum_add_distrib]

theorem frob_add_right {a b c : ℕ} (u v₁ v₂ : Arr a b c) :
    frob u (v₁ + v₂) = frob u v₁ + frob u v₂ := by
  simp only [frob, Pi.add_apply, mul_add, sum_add_distrib]

theorem frob_smul_left {a b c : ℕ} (r : ℝ) (u v : Arr a b c) :
    frob (r • u) v = r * frob u v := by
  simp only [frob, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

theorem frob_smul_right {a b c : ℕ} (r : ℝ) (u v : Arr a b c) :
    frob u (r • v) = r * frob u v := by
  rw [frob_comm, frob_smul_left, frob_comm]

theorem frob_self_eq_sum_sq {a b c : ℕ} (u : Arr a b c) :
    frob u u = ∑ p : Cell a b c, u p ^ 2 := by
  unfold frob
  exact sum_congr rfl fun _ _ => (sq _).symm

theorem frob_self_eq_zero {a b c : ℕ} {u : Arr a b c} (h : frob u u = 0) : u = 0 := by
  rw [frob_self_eq_sum_sq] at h
  funext p
  have hp := (sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg (u q)).mp h p (mem_univ p)
  exact sq_eq_zero_iff.mp hp

theorem frob_eq_sum_ijk {a b c : ℕ} (u v : Arr a b c) :
    frob u v = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, u (i, j, k) * v (i, j, k) := by
  unfold frob
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

/-! ### Subspaces of `Arr a b c` -/

/-- Displacements preserving all three one-way margins (`ker A`). -/
def oneWayKer (a b c : ℕ) : Submodule ℝ (Arr a b c) where
  carrier := {v |
    (∀ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, v (i, j, k) = 0) ∧
    (∀ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, v (i, j, k) = 0) ∧
    (∀ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, v (i, j, k) = 0)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv =>
    ⟨fun i => by simp [sum_add_distrib, hu.1 i, hv.1 i],
     fun j => by simp [sum_add_distrib, hu.2.1 j, hv.2.1 j],
     fun k => by simp [sum_add_distrib, hu.2.2 k, hv.2.2 k]⟩
  smul_mem' := fun r {v} hv =>
    ⟨fun i => by simp [← mul_sum, hv.1 i],
     fun j => by simp [← mul_sum, hv.2.1 j],
     fun k => by simp [← mul_sum, hv.2.2 k]⟩

/-- Pair interaction `V_{ab} = U_a ⊗ U_b ⊗ E_c`: constant in `k`, zero sums in `i` and `j`. -/
def Vab (a b c : ℕ) : Submodule ℝ (Arr a b c) where
  carrier := {v |
    (∀ i j k₁ k₂, v (i, j, k₁) = v (i, j, k₂)) ∧
    (∀ j k, ∑ i : Fin a, v (i, j, k) = 0) ∧
    (∀ i k, ∑ j : Fin b, v (i, j, k) = 0)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv =>
    ⟨fun i j k₁ k₂ => by simp [hu.1 i j k₁ k₂, hv.1 i j k₁ k₂],
     fun j k => by simp [sum_add_distrib, hu.2.1 j k, hv.2.1 j k],
     fun i k => by simp [sum_add_distrib, hu.2.2 i k, hv.2.2 i k]⟩
  smul_mem' := fun r {v} hv =>
    ⟨fun i j k₁ k₂ => by simp [hv.1 i j k₁ k₂],
     fun j k => by simp [← mul_sum, hv.2.1 j k],
     fun i k => by simp [← mul_sum, hv.2.2 i k]⟩

/-- Pair interaction `V_{ac} = U_a ⊗ E_b ⊗ U_c`: constant in `j`, zero sums in `i` and `k`. -/
def Vac (a b c : ℕ) : Submodule ℝ (Arr a b c) where
  carrier := {v |
    (∀ i j₁ j₂ k, v (i, j₁, k) = v (i, j₂, k)) ∧
    (∀ j k, ∑ i : Fin a, v (i, j, k) = 0) ∧
    (∀ i j, ∑ k : Fin c, v (i, j, k) = 0)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv =>
    ⟨fun i j₁ j₂ k => by simp [hu.1 i j₁ j₂ k, hv.1 i j₁ j₂ k],
     fun j k => by simp [sum_add_distrib, hu.2.1 j k, hv.2.1 j k],
     fun i j => by simp [sum_add_distrib, hu.2.2 i j, hv.2.2 i j]⟩
  smul_mem' := fun r {v} hv =>
    ⟨fun i j₁ j₂ k => by simp [hv.1 i j₁ j₂ k],
     fun j k => by simp [← mul_sum, hv.2.1 j k],
     fun i j => by simp [← mul_sum, hv.2.2 i j]⟩

/-- Pair interaction `V_{bc} = E_a ⊗ U_b ⊗ U_c`: constant in `i`, zero sums in `j` and `k`. -/
def Vbc (a b c : ℕ) : Submodule ℝ (Arr a b c) where
  carrier := {v |
    (∀ i₁ i₂ j k, v (i₁, j, k) = v (i₂, j, k)) ∧
    (∀ i k, ∑ j : Fin b, v (i, j, k) = 0) ∧
    (∀ i j, ∑ k : Fin c, v (i, j, k) = 0)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv =>
    ⟨fun i₁ i₂ j k => by simp [hu.1 i₁ i₂ j k, hv.1 i₁ i₂ j k],
     fun i k => by simp [sum_add_distrib, hu.2.1 i k, hv.2.1 i k],
     fun i j => by simp [sum_add_distrib, hu.2.2 i j, hv.2.2 i j]⟩
  smul_mem' := fun r {v} hv =>
    ⟨fun i₁ i₂ j k => by simp [hv.1 i₁ i₂ j k],
     fun i k => by simp [← mul_sum, hv.2.1 i k],
     fun i j => by simp [← mul_sum, hv.2.2 i j]⟩

/-- Triple interaction `V_{abc} = U_a ⊗ U_b ⊗ U_c`: all three two-way margins vanish. -/
def Vabc (a b c : ℕ) : Submodule ℝ (Arr a b c) where
  carrier := {v |
    (∀ j k, ∑ i : Fin a, v (i, j, k) = 0) ∧
    (∀ i k, ∑ j : Fin b, v (i, j, k) = 0) ∧
    (∀ i j, ∑ k : Fin c, v (i, j, k) = 0)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv =>
    ⟨fun j k => by simp [sum_add_distrib, hu.1 j k, hv.1 j k],
     fun i k => by simp [sum_add_distrib, hu.2.1 i k, hv.2.1 i k],
     fun i j => by simp [sum_add_distrib, hu.2.2 i j, hv.2.2 i j]⟩
  smul_mem' := fun r {v} hv =>
    ⟨fun j k => by simp [← mul_sum, hv.1 j k],
     fun i k => by simp [← mul_sum, hv.2.1 i k],
     fun i j => by simp [← mul_sum, hv.2.2 i j]⟩

/-- Alias emphasizing that `Vabc` is the real kernel of all three two-way margins. -/
abbrev twoWayKer (a b c : ℕ) := Vabc a b c

/-! ### Inclusion into `oneWayKer` -/

theorem Vab_le_oneWayKer (a b c : ℕ) : Vab a b c ≤ oneWayKer a b c := by
  intro v hv
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · rw [sum_comm]; simp [hv.2.2]
  · rw [sum_comm]; simp [hv.2.1]
  · simp [hv.2.2]

theorem Vac_le_oneWayKer (a b c : ℕ) : Vac a b c ≤ oneWayKer a b c := by
  intro v hv
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · simp [hv.2.2]
  · simp [hv.2.2]
  · rw [sum_comm]; simp [hv.2.1]

theorem Vbc_le_oneWayKer (a b c : ℕ) : Vbc a b c ≤ oneWayKer a b c := by
  intro v hv
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · simp [hv.2.2]
  · simp [hv.2.2]
  · simp [hv.2.1]

theorem Vabc_le_oneWayKer (a b c : ℕ) : Vabc a b c ≤ oneWayKer a b c := by
  intro v hv
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · simp [hv.2.2]
  · simp [hv.2.2]
  · simp [hv.2.1]

/-! ### Pairwise Frobenius orthogonality -/

theorem frob_Vab_Vac {a b c : ℕ} {u v : Arr a b c} (hu : u ∈ Vab a b c) (hv : v ∈ Vac a b c) :
    frob u v = 0 := by
  rw [frob_eq_sum_ijk]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hc : c = 0
  · subst hc; simp
  · let k₀ : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
    calc ∑ k : Fin c, u (i, j, k) * v (i, j, k)
        = ∑ k : Fin c, u (i, j, k₀) * v (i, j, k) :=
            sum_congr rfl fun k _ => by rw [hu.1 i j k k₀]
      _ = u (i, j, k₀) * ∑ k : Fin c, v (i, j, k) := (mul_sum _ _ _).symm
      _ = 0 := by rw [hv.2.2 i j, mul_zero]

theorem frob_Vab_Vbc {a b c : ℕ} {u v : Arr a b c} (hu : u ∈ Vab a b c) (hv : v ∈ Vbc a b c) :
    frob u v = 0 := by
  rw [frob_eq_sum_ijk]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hc : c = 0
  · subst hc; simp
  · let k₀ : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
    calc ∑ k : Fin c, u (i, j, k) * v (i, j, k)
        = ∑ k : Fin c, u (i, j, k₀) * v (i, j, k) :=
            sum_congr rfl fun k _ => by rw [hu.1 i j k k₀]
      _ = u (i, j, k₀) * ∑ k : Fin c, v (i, j, k) := (mul_sum _ _ _).symm
      _ = 0 := by rw [hv.2.2 i j, mul_zero]

theorem frob_Vab_Vabc {a b c : ℕ} {u v : Arr a b c} (hu : u ∈ Vab a b c) (hv : v ∈ Vabc a b c) :
    frob u v = 0 := by
  rw [frob_eq_sum_ijk]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hc : c = 0
  · subst hc; simp
  · let k₀ : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
    calc ∑ k : Fin c, u (i, j, k) * v (i, j, k)
        = ∑ k : Fin c, u (i, j, k₀) * v (i, j, k) :=
            sum_congr rfl fun k _ => by rw [hu.1 i j k k₀]
      _ = u (i, j, k₀) * ∑ k : Fin c, v (i, j, k) := (mul_sum _ _ _).symm
      _ = 0 := by rw [hv.2.2 i j, mul_zero]

theorem frob_Vac_Vbc {a b c : ℕ} {u v : Arr a b c} (hu : u ∈ Vac a b c) (hv : v ∈ Vbc a b c) :
    frob u v = 0 := by
  rw [frob_eq_sum_ijk]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  by_cases hb : b = 0
  · subst hb; simp
  · let j₀ : Fin b := ⟨0, Nat.pos_of_ne_zero hb⟩
    calc ∑ j : Fin b, u (i, j, k) * v (i, j, k)
        = ∑ j : Fin b, u (i, j₀, k) * v (i, j, k) :=
            sum_congr rfl fun j _ => by rw [hu.1 i j j₀ k]
      _ = u (i, j₀, k) * ∑ j : Fin b, v (i, j, k) := (mul_sum _ _ _).symm
      _ = 0 := by rw [hv.2.1 i k, mul_zero]

theorem frob_Vac_Vabc {a b c : ℕ} {u v : Arr a b c} (hu : u ∈ Vac a b c) (hv : v ∈ Vabc a b c) :
    frob u v = 0 := by
  rw [frob_eq_sum_ijk]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  by_cases hb : b = 0
  · subst hb; simp
  · let j₀ : Fin b := ⟨0, Nat.pos_of_ne_zero hb⟩
    calc ∑ j : Fin b, u (i, j, k) * v (i, j, k)
        = ∑ j : Fin b, u (i, j₀, k) * v (i, j, k) :=
            sum_congr rfl fun j _ => by rw [hu.1 i j j₀ k]
      _ = u (i, j₀, k) * ∑ j : Fin b, v (i, j, k) := (mul_sum _ _ _).symm
      _ = 0 := by rw [hv.2.1 i k, mul_zero]

theorem frob_Vbc_Vabc {a b c : ℕ} {u v : Arr a b c} (hu : u ∈ Vbc a b c) (hv : v ∈ Vabc a b c) :
    frob u v = 0 := by
  rw [frob_eq_sum_ijk, sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  by_cases ha : a = 0
  · subst ha; simp
  · let i₀ : Fin a := ⟨0, Nat.pos_of_ne_zero ha⟩
    calc ∑ i : Fin a, u (i, j, k) * v (i, j, k)
        = ∑ i : Fin a, u (i₀, j, k) * v (i, j, k) :=
            sum_congr rfl fun i _ => by rw [hu.1 i i₀ j k]
      _ = u (i₀, j, k) * ∑ i : Fin a, v (i, j, k) := (mul_sum _ _ _).symm
      _ = 0 := by rw [hv.1 j k, mul_zero]

/-! ### Orthogonal projections onto `Vab`, `Vac`, `Vbc`, `Vabc` -/

/-- Projection onto `V_{ab}` (for `v ∈ oneWayKer`, equals averaging over axis 3). -/
def projAB {a b c : ℕ} (v : Arr a b c) : Arr a b c :=
  fun p => (c : ℝ)⁻¹ * ∑ k : Fin c, v (p.1, p.2.1, k)

/-- Projection onto `V_{ac}` (for `v ∈ oneWayKer`, equals averaging over axis 2). -/
def projAC {a b c : ℕ} (v : Arr a b c) : Arr a b c :=
  fun p => (b : ℝ)⁻¹ * ∑ j : Fin b, v (p.1, j, p.2.2)

/-- Projection onto `V_{bc}` (for `v ∈ oneWayKer`, equals averaging over axis 1). -/
def projBC {a b c : ℕ} (v : Arr a b c) : Arr a b c :=
  fun p => (a : ℝ)⁻¹ * ∑ i : Fin a, v (i, p.2.1, p.2.2)

/-- Projection onto `V_{abc}` (for `v ∈ oneWayKer`, the remainder after subtracting the three pair
projections). -/
def projABC {a b c : ℕ} (v : Arr a b c) : Arr a b c :=
  v - projAB v - projAC v - projBC v

theorem projAB_mem {a b c : ℕ} {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    projAB v ∈ Vab a b c := by
  refine ⟨fun i j k₁ k₂ => rfl, fun j k => ?_, fun i k => ?_⟩
  · simp only [projAB, ← mul_sum]
    rw [hv.2.1 j, mul_zero]
  · simp only [projAB, ← mul_sum]
    rw [hv.1 i, mul_zero]

theorem projAC_mem {a b c : ℕ} {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    projAC v ∈ Vac a b c := by
  refine ⟨fun i j₁ j₂ k => rfl, fun j k => ?_, fun i j => ?_⟩
  · simp only [projAC, ← mul_sum]
    rw [hv.2.2 k, mul_zero]
  · simp only [projAC, ← mul_sum]
    rw [sum_comm, hv.1 i, mul_zero]

theorem projBC_mem {a b c : ℕ} {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    projBC v ∈ Vbc a b c := by
  refine ⟨fun i₁ i₂ j k => rfl, fun i k => ?_, fun i j => ?_⟩
  · simp only [projBC, ← mul_sum]
    rw [sum_comm, hv.2.2 k, mul_zero]
  · simp only [projBC, ← mul_sum]
    rw [sum_comm, hv.2.1 j, mul_zero]

theorem projABC_mem {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : Arr a b c} (hv : v ∈ oneWayKer a b c) :
    projABC v ∈ Vabc a b c := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  refine ⟨fun j k => ?_, fun i k => ?_, fun i j => ?_⟩
  · simp only [projABC, Pi.sub_apply, sum_sub_distrib, projAB, projAC, projBC,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hv.2.1 j, hv.2.2 k]
    field_simp
    ring
  · simp only [projABC, Pi.sub_apply, sum_sub_distrib, projAB, projAC, projBC,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hv.1 i, sum_comm, hv.2.2 k]
    field_simp
    ring
  · simp only [projABC, Pi.sub_apply, sum_sub_distrib, projAB, projAC, projBC,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_comm, hv.1 i, sum_comm, hv.2.1 j]
    field_simp
    ring

/-- Orthogonal decomposition `v = v_{ab} + v_{ac} + v_{bc} + v_{abc}` on `oneWayKer`. -/
theorem decomp_eq {a b c : ℕ} (v : Arr a b c) :
    v = projAB v + projAC v + projBC v + projABC v := by
  funext p
  simp [projABC]

/-- Uniqueness of the orthogonal decomposition `V = V_{ab} ⊕ V_{ac} ⊕ V_{bc} ⊕ V_{abc}`. -/
theorem decomp_unique {a b c : ℕ} {u₁ u₂ u₃ u₄ : Arr a b c}
    (h₁ : u₁ ∈ Vab a b c) (h₂ : u₂ ∈ Vac a b c) (h₃ : u₃ ∈ Vbc a b c) (h₄ : u₄ ∈ Vabc a b c)
    (hsum : u₁ + u₂ + u₃ + u₄ = 0) :
    u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 := by
  have hf1 : frob u₁ u₁ = 0 := by
    have h0 : frob u₁ (u₁ + u₂ + u₃ + u₄) = 0 := by rw [hsum]; simp [frob]
    simp only [frob_add_right, frob_Vab_Vac h₁ h₂, frob_Vab_Vbc h₁ h₃, frob_Vab_Vabc h₁ h₄,
      add_zero] at h0
    exact h0
  have hf2 : frob u₂ u₂ = 0 := by
    have h0 : frob u₂ (u₁ + u₂ + u₃ + u₄) = 0 := by rw [hsum]; simp [frob]
    simp only [frob_add_right, frob_comm u₂ u₁, frob_Vab_Vac h₁ h₂, frob_Vac_Vbc h₂ h₃,
      frob_Vac_Vabc h₂ h₄, zero_add, add_zero] at h0
    exact h0
  have hf3 : frob u₃ u₃ = 0 := by
    have h0 : frob u₃ (u₁ + u₂ + u₃ + u₄) = 0 := by rw [hsum]; simp [frob]
    simp only [frob_add_right, frob_comm u₃ u₁, frob_comm u₃ u₂, frob_Vab_Vbc h₁ h₃,
      frob_Vac_Vbc h₂ h₃, frob_Vbc_Vabc h₃ h₄, zero_add, add_zero] at h0
    exact h0
  have hf4 : frob u₄ u₄ = 0 := by
    have h0 : frob u₄ (u₁ + u₂ + u₃ + u₄) = 0 := by rw [hsum]; simp [frob]
    simp only [frob_add_right, frob_comm u₄ u₁, frob_comm u₄ u₂, frob_comm u₄ u₃,
      frob_Vab_Vabc h₁ h₄, frob_Vac_Vabc h₂ h₄, frob_Vbc_Vabc h₃ h₄, zero_add] at h0
    exact h0
  exact ⟨frob_self_eq_zero hf1, frob_self_eq_zero hf2, frob_self_eq_zero hf3, frob_self_eq_zero hf4⟩

/-- The one-way margin kernel equals the internal sum `V_{ab} + V_{ac} + V_{bc} + V_{abc}`. -/
theorem oneWayKer_eq_sup {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    oneWayKer a b c = Vab a b c ⊔ Vac a b c ⊔ Vbc a b c ⊔ Vabc a b c := by
  apply le_antisymm
  · intro v hv
    rw [decomp_eq v]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (projAB_mem hv))))
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (projAC_mem hv)))))
        (Submodule.mem_sup_left (Submodule.mem_sup_right (projBC_mem hv))))
      (Submodule.mem_sup_right (projABC_mem ha hb hc hv))
  · exact sup_le (sup_le (sup_le (Vab_le_oneWayKer a b c) (Vac_le_oneWayKer a b c))
      (Vbc_le_oneWayKer a b c)) (Vabc_le_oneWayKer a b c)

/-! ### 1D and 2D quadratic form identities for outer-product sums -/

/-- The 1D identity `∑_{i < j} (x i - x j)^2 = n ∑ x_i^2 - (∑ x_i)^2`
(equivalent to `∑_{i < j} (e_i - e_j)(e_i - e_j)^T = n P_n`). -/
theorem sum_sq_sub_lt {n : ℕ} (x : Fin n → ℝ) :
    ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (x p.1 - x p.2) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2 := by
  have hall : ∑ p : Fin n × Fin n, (x p.1 - x p.2) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
        (n : ℝ) * x i ^ 2 - 2 * x i * (∑ j : Fin n, x j) + ∑ j : Fin n, x j ^ 2 := by
      intro i
      have hexp : ∀ j : Fin n, (x i - x j) ^ 2 = x i ^ 2 - 2 * x i * x j + x j ^ 2 :=
        fun j => by ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum]
    ring
  have hsplit : ∑ p : Fin n × Fin n, (x p.1 - x p.2) ^ 2 =
      ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (x p.1 - x p.2) ^ 2 +
      ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1), (x p.1 - x p.2) ^ 2 := by
    have hpart : ∑ p : Fin n × Fin n, (x p.1 - x p.2) ^ 2 =
        ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (x p.1 - x p.2) ^ 2 +
        ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2), (x p.1 - x p.2) ^ 2 :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hpart]
    congr 1
    symm
    refine sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact not_lt.mpr hp.le
    · simp only [mem_filter, mem_univ, true_and, not_lt] at hp hnot
      have heq : p.1 = p.2 := le_antisymm hnot hp
      rw [heq, sub_self, zero_pow two_ne_zero]
  have hsymm :
      ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1), (x p.1 - x p.2) ^ 2 =
      ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (x p.1 - x p.2) ^ 2 := by
    refine sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
      exact hq
    · intro p _
      dsimp only [Prod.swap]
      ring
  linarith

/-- The 2D rectangle-switch quadratic form identity over `Fin m × Fin n`:
`∑_{i₁ < i₂} ∑_{j₁ < j₂} (v(i₁,j₁) + v(i₂,j₂) - v(i₁,j₂) - v(i₂,j₁))^2` equals
`m n ∑ v^2 - m ∑_i (∑_j v)^2 - n ∑_j (∑_i v)^2 + (∑_{i,j} v)^2`. -/
theorem rect_quad_sum {m n : ℕ} (v : Fin m → Fin n → ℝ) :
    ∑ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
        (v p.1 q.1 + v p.2 q.2 - v p.1 q.2 - v p.2 q.1) ^ 2 =
      (m : ℝ) * (n : ℝ) * (∑ i : Fin m, ∑ j : Fin n, v i j ^ 2) -
      (m : ℝ) * (∑ i : Fin m, (∑ j : Fin n, v i j) ^ 2) -
      (n : ℝ) * (∑ j : Fin n, (∑ i : Fin m, v i j) ^ 2) +
      (∑ i : Fin m, ∑ j : Fin n, v i j) ^ 2 := by
  rw [sum_comm]
  have hinner : ∀ q : Fin n × Fin n,
      ∑ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        (v p.1 q.1 + v p.2 q.2 - v p.1 q.2 - v p.2 q.1) ^ 2 =
      (m : ℝ) * ∑ i : Fin m, (v i q.1 - v i q.2) ^ 2 -
        (∑ i : Fin m, v i q.1 - ∑ i : Fin m, v i q.2) ^ 2 := by
    intro q
    have hrw : ∀ p : Fin m × Fin m,
        (v p.1 q.1 + v p.2 q.2 - v p.1 q.2 - v p.2 q.1) ^ 2 =
        ((v p.1 q.1 - v p.1 q.2) - (v p.2 q.1 - v p.2 q.2)) ^ 2 := fun _ => by ring
    simp_rw [hrw]
    rw [sum_sq_sub_lt (fun i => v i q.1 - v i q.2), sum_sub_distrib]
  simp_rw [hinner, sum_sub_distrib, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2))
    (t := (univ : Finset (Fin m)))]
  simp_rw [fun i => sum_sq_sub_lt (fun j => v i j)]
  rw [sum_sq_sub_lt (fun j => ∑ i : Fin m, v i j)]
  rw [sum_sub_distrib, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))]
  ring

end ReflectedFiber.Multiplicity
