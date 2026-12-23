module

public import ReflectedFiber.Applications.WidthObstructions.Simplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slack presentation and the fixed matrix of unbounded width

`paper/geometry.tex`, "An obstruction at unbounded width". The variables are ordered as
`(u, v, w, s₁, s₂, s₃, s₄)`, followed by `(j, j')` in the product.

* `slackMatrix`, `kerSlackEquiv`, `slack_chart`: the integer kernel is `{(z, H z)}`, and the
  obstruction in this presentation.
* `matrix`, `rhs`, `kerEquiv`: the product with `j + j' = N`; the kernel has rank four.
* `mem_fiber_iff`, `state`: the fiber consists of the `4 (N + 1)` points `state a N i j`.
* `mem_diffs`, `index_fiber`, `chart`: for `N ≥ 1` the differences still have index `a`, and no
  integral coordinates of the kernel connect the fiber by coordinate neighbors.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.WidthObstructions

open Module

/-- The matrix `H` of the four inequalities. -/
def ineqMatrix (a : ℕ) : Matrix (Fin 4) (Fin 3) ℤ := !![0, 0, 1; a, 0, -1; 0, a, -1; -a, -a, 1]

/-- The rows of `s - H v₀`. -/
def slackMatrix (a : ℕ) : Matrix (Fin 4) (Fin 7) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0;
     -a, 0, 1, 0, 1, 0, 0;
     0, -a, 1, 0, 0, 1, 0;
     a, a, -1, 0, 0, 0, 1]

/-- The rows of `s - H v₀` and the row `j + j'`. -/
def matrix (a : ℕ) : Matrix (Fin 5) (Fin 9) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0;
     -a, 0, 1, 0, 1, 0, 0, 0, 0;
     0, -a, 1, 0, 0, 1, 0, 0, 0;
     a, a, -1, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- The right hand side `(0, 0, 0, a)`. -/
def slackRhs (a : ℕ) : Fin 4 → ℤ := ![0, 0, 0, a]

/-- The right hand side `(0, 0, 0, a, N)`. -/
def rhs (a N : ℕ) : Fin 5 → ℤ := ![0, 0, 0, a, N]

theorem slackMatrix_mulVec (a : ℕ) (z : Fin 7 → ℤ) : (slackMatrix a).mulVec z =
    (fun i => z (Fin.natAdd 3 i)) - (ineqMatrix a).mulVec fun i => z (Fin.castAdd 4 i) := by
  ext i
  fin_cases i <;> simp [slackMatrix, ineqMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

theorem slackMatrix_eq_iff {a : ℕ} {z : Fin 7 → ℤ} {c : ℤ} :
    (slackMatrix a).mulVec z = ![0, 0, 0, c] ↔ z 3 = z 2 ∧ z 4 = a * z 0 - z 2 ∧
      z 5 = a * z 1 - z 2 ∧ z 6 = c - a * z 0 - a * z 1 + z 2 := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ, slackMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem matrix_eq_iff {a : ℕ} {z : Fin 9 → ℤ} {c d : ℤ} :
    (matrix a).mulVec z = ![0, 0, 0, c, d] ↔ z 3 = z 2 ∧ z 4 = a * z 0 - z 2 ∧
      z 5 = a * z 1 - z 2 ∧ z 6 = c - a * z 0 - a * z 1 + z 2 ∧ z 7 + z 8 = d := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ, matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_ker_slack {a : ℕ} {z : Fin 7 → ℤ} : z ∈ ker (slackMatrix a) ↔ z 3 = z 2 ∧
    z 4 = a * z 0 - z 2 ∧ z 5 = a * z 1 - z 2 ∧ z 6 = 0 - a * z 0 - a * z 1 + z 2 := by
  rw [mem_ker, ← slackMatrix_eq_iff]
  exact Eq.congr_right (by ext i; fin_cases i <;> rfl)

theorem mem_ker_matrix {a : ℕ} {z : Fin 9 → ℤ} : z ∈ ker (matrix a) ↔ z 3 = z 2 ∧
    z 4 = a * z 0 - z 2 ∧ z 5 = a * z 1 - z 2 ∧ z 6 = 0 - a * z 0 - a * z 1 + z 2 ∧
      z 7 + z 8 = 0 := by
  rw [mem_ker, ← matrix_eq_iff]
  exact Eq.congr_right (by ext i; fin_cases i <;> rfl)

/-! ### The slack presentation of the simplex -/

/-- Projection onto the original coordinates is a lattice isomorphism with inverse
`z ↦ (z, H z)`. -/
def kerSlackEquiv (a : ℕ) : ker (slackMatrix a) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun z := ![z.1 0, z.1 1, z.1 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun p := ⟨![p 0, p 1, p 2, p 2, a * p 0 - p 2, a * p 1 - p 2, 0 - a * p 0 - a * p 1 + p 2],
    mem_ker_slack.2 ⟨rfl, rfl, rfl, rfl⟩⟩
  left_inv z := by
    obtain ⟨h3, h4, h5, h6⟩ := mem_ker_slack.1 z.2
    ext i
    fin_cases i
    exacts [rfl, rfl, rfl, h3.symm, h4.symm, h5.symm, h6.symm]
  right_inv p := by ext i; fin_cases i <;> rfl

/-- The inverse of the projection is `z ↦ (z, H z)`. -/
theorem kerSlackEquiv_symm_apply (a : ℕ) (p : Fin 3 → ℤ) :
    ((kerSlackEquiv a).symm p : Fin 7 → ℤ) = Fin.append p ((ineqMatrix a).mulVec p) := by
  ext i
  fin_cases i <;>
    simp [kerSlackEquiv, ineqMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.append,
      Fin.addCases] <;> ring

/-- The nonnegative solutions of `s - H v₀ = (0, 0, 0, a)`. -/
def slackFiber (a : ℕ) : Set (Fin 7 → ℤ) := {z | 0 ≤ z ∧ (slackMatrix a).mulVec z = slackRhs a}

/-- A vertex with its slacks. -/
def slackVert (a : ℕ) (i : Fin 4) : Fin 7 → ℤ :=
  ![vert a i 0, vert a i 1, vert a i 2, vert a i 2, a * vert a i 0 - vert a i 2,
    a * vert a i 1 - vert a i 2, a - a * vert a i 0 - a * vert a i 1 + vert a i 2]

theorem vert_nonneg (a : ℕ) (i : Fin 4) (j : Fin 3) : 0 ≤ vert a i j := by
  fin_cases i <;> fin_cases j <;> simp [vert]

theorem slackVert_mem (a : ℕ) (i : Fin 4) : slackVert a i ∈ slackFiber a := by
  obtain ⟨h0, h1, h2, h3⟩ := vert_mem a i
  refine ⟨fun j => ?_, slackMatrix_eq_iff.2 ⟨rfl, rfl, rfl, rfl⟩⟩
  fin_cases j
  exacts [vert_nonneg a i 0, vert_nonneg a i 1, h0, h0, h1, h2, h3]

theorem slackFiber_eq {a : ℕ} (ha : 1 ≤ a) : slackFiber a = Set.range (slackVert a) := by
  ext z
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨h3, h4, h5, h6⟩ := slackMatrix_eq_iff.1 h
    obtain ⟨i, e0, e1, e2⟩ := lattice_points ha (h0 2) (h4 ▸ h0 4) (h5 ▸ h0 5) (h6 ▸ h0 6)
    refine ⟨i, ?_⟩
    ext j
    fin_cases j <;> simp [slackVert, *]
  · rintro ⟨i, rfl⟩
    exact slackVert_mem a i

theorem mem_diffs_slack {a : ℕ} (ha : 1 ≤ a) (z : Fin 7 → ℤ) :
    z ∈ diffs (slackFiber a) ↔ z ∈ ker (slackMatrix a) ∧ (a : ℤ) ∣ z 2 := by
  constructor
  · let H : AddSubgroup (Fin 7 → ℤ) := (ker (slackMatrix a)).toAddSubgroup ⊓
      (AddSubgroup.zmultiples (a : ℤ)).comap (Pi.evalAddMonoidHom _ 2)
    have hH (y) : y ∈ H ↔ y ∈ ker (slackMatrix a) ∧ (a : ℤ) ∣ y 2 :=
      and_congr Iff.rfl Int.mem_zmultiples_iff
    rw [← hH]
    refine fun h => (AddSubgroup.closure_le H).2 ?_ h
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, hH]
    refine ⟨mem_ker.2 (by rw [Matrix.mulVec_sub, hx.2, hy.2, sub_self]), ?_⟩
    rw [slackFiber_eq ha] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    fin_cases i <;> fin_cases j <;> simp [slackVert, vert]
  · rintro ⟨hz, t, ht⟩
    obtain ⟨h3, h4, h5, h6⟩ := mem_ker_slack.1 hz
    have e : z = (z 0 - t) • (slackVert a 1 - slackVert a 0) +
        (z 1 - t) • (slackVert a 2 - slackVert a 0) + t • (slackVert a 3 - slackVert a 0) := by
      ext j
      fin_cases j <;> simp [slackVert, vert, h3, h4, h5, h6, ht] <;> ring
    rw [e]
    have h (i) := sub_mem_diffs (slackVert_mem a 0) (slackVert_mem a i)
    exact add_mem (add_mem (zsmul_mem (h 1) _) (zsmul_mem (h 2) _)) (zsmul_mem (h 3) _)

theorem index_slack {a : ℕ} (ha : 1 ≤ a) :
    (diffs (slackFiber a)).relIndex (ker (slackMatrix a)).toAddSubgroup = a :=
  relIndex_eq (Pi.evalAddMonoidHom _ 2) (mem_diffs_slack ha)
    ⟨_, ((kerSlackEquiv a).symm (Pi.single 2 1)).2, by simp [kerSlackEquiv]⟩

/-- The obstruction survives in the slack presentation. -/
theorem slack_chart {a : ℕ} (ha : 2 ≤ a) {ι : Type*} (b : Basis ι ℤ (ker (slackMatrix a))) :
    ¬ (chartGraph b (slackFiber a)).Preconnected := by
  have h := index_slack (show 1 ≤ a by omega)
  exact not_preconnected b (by omega) (by omega)

/-! ### The product with a long interval -/

/-- The integer kernel is `{(z, H z, t, -t)}`. -/
def kerEquiv (a : ℕ) : ker (matrix a) ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun z := ![z.1 0, z.1 1, z.1 2, z.1 7]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun p := ⟨![p 0, p 1, p 2, p 2, a * p 0 - p 2, a * p 1 - p 2, 0 - a * p 0 - a * p 1 + p 2,
    p 3, -p 3], mem_ker_matrix.2 ⟨rfl, rfl, rfl, rfl, add_neg_cancel (p 3)⟩⟩
  left_inv z := by
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_ker_matrix.1 z.2
    ext i
    fin_cases i
    exacts [rfl, rfl, rfl, h3.symm, h4.symm, h5.symm, h6.symm, rfl,
      (eq_neg_of_add_eq_zero_right h7).symm]
  right_inv p := by ext i; fin_cases i <;> rfl

theorem finrank_ker (a : ℕ) : finrank ℤ (ker (matrix a)) = 4 := by
  rw [(kerEquiv a).finrank_eq, finrank_fin_fun]

/-- The state over the vertex `i` with `j` units in the first variable of the pair. -/
def state (a N : ℕ) (i : Fin 4) (j : ℤ) : Fin 9 → ℤ :=
  ![vert a i 0, vert a i 1, vert a i 2, vert a i 2, a * vert a i 0 - vert a i 2,
    a * vert a i 1 - vert a i 2, a - a * vert a i 0 - a * vert a i 1 + vert a i 2, j, N - j]

/-- The nonnegative solutions of the enlarged system. -/
def fiber (a N : ℕ) : Set (Fin 9 → ℤ) := {z | 0 ≤ z ∧ (matrix a).mulVec z = rhs a N}

theorem state_mem {a N : ℕ} (i : Fin 4) {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ N) :
    state a N i j ∈ fiber a N := by
  obtain ⟨g0, g1, g2, g3⟩ := vert_mem a i
  refine ⟨fun l => ?_, matrix_eq_iff.2 ⟨rfl, rfl, rfl, rfl, add_sub_cancel j (N : ℤ)⟩⟩
  fin_cases l
  exacts [vert_nonneg a i 0, vert_nonneg a i 1, g0, g0, g1, g2, g3, h0, sub_nonneg.2 h1]

theorem mem_fiber_iff {a N : ℕ} (ha : 1 ≤ a) {z : Fin 9 → ℤ} :
    z ∈ fiber a N ↔ ∃ i, ∃ j : ℤ, 0 ≤ j ∧ j ≤ N ∧ state a N i j = z := by
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨h3, h4, h5, h6, h7⟩ := matrix_eq_iff.1 h
    obtain ⟨i, e0, e1, e2⟩ := lattice_points ha (h0 2) (h4 ▸ h0 4) (h5 ▸ h0 5) (h6 ▸ h0 6)
    have h8 : z 8 = N - z 7 := by linarith
    have g8 : 0 ≤ z 8 := h0 8
    refine ⟨i, z 7, h0 7, by linarith, ?_⟩
    ext j
    fin_cases j <;> simp [state, *]
  · rintro ⟨i, j, h0, h1, rfl⟩
    exact state_mem i h0 h1

theorem state_injective {a N : ℕ} {i i' : Fin 4} {j j' : ℤ}
    (h : state a N i j = state a N i' j') : i = i' ∧ j = j' := by
  have h0 : vert a i 0 = vert a i' 0 := congrFun h 0
  have h1 : vert a i 1 = vert a i' 1 := congrFun h 1
  refine ⟨?_, congrFun h 7⟩
  fin_cases i <;> fin_cases i' <;> simp [vert] at h0 h1 ⊢

/-- The fiber as `4 × (N + 1)` points. -/
def stateEquiv {a : ℕ} (ha : 1 ≤ a) (N : ℕ) : Fin 4 × Fin (N + 1) ≃ fiber a N :=
  Equiv.ofBijective (fun p => ⟨state a N p.1 (p.2 : ℕ), state_mem _ (by omega) (by omega)⟩) <| by
    constructor
    · intro p q h
      obtain ⟨h1, h2⟩ := state_injective (congrArg Subtype.val h)
      exact Prod.ext h1 (Fin.ext (by exact_mod_cast h2))
    · rintro ⟨z, hz⟩
      obtain ⟨i, j, h0, h1, rfl⟩ := (mem_fiber_iff ha).1 hz
      exact ⟨(i, ⟨j.toNat, by omega⟩), Subtype.ext (by simp [Int.toNat_of_nonneg h0])⟩

theorem mem_diffs {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) (z : Fin 9 → ℤ) :
    z ∈ diffs (fiber a N) ↔ z ∈ ker (matrix a) ∧ (a : ℤ) ∣ z 2 := by
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  constructor
  · let H : AddSubgroup (Fin 9 → ℤ) := (ker (matrix a)).toAddSubgroup ⊓
      (AddSubgroup.zmultiples (a : ℤ)).comap (Pi.evalAddMonoidHom _ 2)
    have hH (y) : y ∈ H ↔ y ∈ ker (matrix a) ∧ (a : ℤ) ∣ y 2 :=
      and_congr Iff.rfl Int.mem_zmultiples_iff
    rw [← hH]
    refine fun h => (AddSubgroup.closure_le H).2 ?_ h
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, hH]
    refine ⟨mem_ker.2 (by rw [Matrix.mulVec_sub, hx.2, hy.2, sub_self]), ?_⟩
    obtain ⟨i, _, _, _, rfl⟩ := (mem_fiber_iff ha).1 hx
    obtain ⟨j, _, _, _, rfl⟩ := (mem_fiber_iff ha).1 hy
    fin_cases i <;> fin_cases j <;> simp [state, vert]
  · rintro ⟨hz, t, ht⟩
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_ker_matrix.1 hz
    have h8 : z 8 = -z 7 := by linarith
    have e : z = (z 0 - t) • (state a N 1 0 - state a N 0 0) +
        (z 1 - t) • (state a N 2 0 - state a N 0 0) + t • (state a N 3 0 - state a N 0 0) +
        z 7 • (state a N 0 1 - state a N 0 0) := by
      ext j
      fin_cases j <;> simp [state, vert, h3, h4, h5, h6, h8, ht] <;> ring
    rw [e]
    have h0 := state_mem (a := a) (N := N) 0 le_rfl (by omega)
    have h (i) := sub_mem_diffs h0 (state_mem (a := a) (N := N) i le_rfl (by omega))
    exact add_mem (add_mem (add_mem (zsmul_mem (h 1) _) (zsmul_mem (h 2) _)) (zsmul_mem (h 3) _))
      (zsmul_mem (sub_mem_diffs h0 (state_mem 0 zero_le_one hN')) _)

/-- The index does not depend on the length `N` of the interval. -/
theorem index_fiber {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    (diffs (fiber a N)).relIndex (ker (matrix a)).toAddSubgroup = a :=
  relIndex_eq (Pi.evalAddMonoidHom _ 2) (mem_diffs ha hN)
    ⟨_, ((kerEquiv a).symm (Pi.single 2 1)).2, by simp [kerEquiv]⟩

/-- **The obstruction at every width.** The basis of the kernel may depend on `N`. -/
theorem chart {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N) {ι : Type*} (b : Basis ι ℤ (ker (matrix a))) :
    ¬ (chartGraph b (fiber a N)).Preconnected := by
  have h := index_fiber (show 1 ≤ a by omega) hN
  exact not_preconnected b (by omega) (by omega)

end ReflectedFiber.WidthObstructions
