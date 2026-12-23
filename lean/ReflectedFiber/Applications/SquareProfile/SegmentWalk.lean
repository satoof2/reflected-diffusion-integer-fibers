import ReflectedFiber.Applications.SquareMesh.Family
import ReflectedFiber.Applications.Interval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The finite chain of `prop:segment` (`paper/square.tex`, lines 289–309): for `k = 2` the tables
with margin `n` form the half-lazy rejected walk on `n+1` points, with the cosine eigenbasis. -/
noncomputable section
namespace ReflectedFiber.SquareProfile
open FiberMix FiberMix.Rect Finset SquareMesh Matrix Test Prescribed Applications

/-- The first row of a `2 × 2` table determines it. -/
def firstRow (n : ℕ) : Point 2 n ≃ segData.fiber (segRhs n) where
  toFun x := ⟨![x.val (0,0), x.val (0,1)], mem_seg.2 ⟨Table.nonneg x _, Table.nonneg x _, by
    have := Table.row x 0
    simpa [Fin.sum_univ_two, margin] using this⟩⟩
  invFun z := ⟨fun p => if p.1 = p.2 then z.1 0 else z.1 1, by
    obtain ⟨h0,h1,h2⟩ := mem_seg.1 z.2
    refine (mem_fiber_iff _ _ _).2 ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
    · split_ifs <;> assumption
    · fin_cases i <;> simp [Fin.sum_univ_two, margin] <;> omega
    · fin_cases j <;> simp [Fin.sum_univ_two, margin] <;> omega⟩
  left_inv x := by
    have r0 := Table.row x 0
    have r1 := Table.row x 1
    have c0 := Table.col x 0
    simp only [Fin.sum_univ_two, margin] at r0 r1 c0
    apply Subtype.ext
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp <;> omega
  right_inv z := by
    apply Subtype.ext
    funext j
    fin_cases j <;> simp

@[simp] theorem firstRow_zero {n : ℕ} (x : Point 2 n) : (firstRow n x).1 0 = x.val (0,0) := rfl

private theorem mem_rect {v : Fin 2 × Fin 2 → ℤ} :
    v ∈ (rectMoves (Fin 2) (Fin 2)).val ↔ v = rect 0 1 0 1 := by
  classical
  simp only [rectMoves, rectSet, quads, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨i,k⟩,⟨j,l⟩⟩,⟨h1,h2⟩,rfl⟩
    have a : i = 0 ∧ k = 1 := by
      change i < k at h1; omega
    have b : j = 0 ∧ l = 1 := by
      change j < l at h2; omega
    simp [a, b]
  · rintro rfl
    exact ⟨((0,1),(0,1)), by decide, rfl⟩

private theorem diff_iff {n : ℕ} (x y : Point 2 n) :
    y.val - x.val = rect 0 1 0 1 ↔ (firstRow n y).1 - (firstRow n x).1 = ![1,-1] := by
  have a := Table.row x 0
  have b := Table.row x 1
  have c := Table.col x 0
  have a' := Table.row y 0
  have b' := Table.row y 1
  have c' := Table.col y 0
  simp only [Fin.sum_univ_two, margin] at a b c a' b' c'
  have r0 : rect (0:Fin 2) 1 (0:Fin 2) 1 (0,0) = 1 := by decide
  have r1 : rect (0:Fin 2) 1 (0:Fin 2) 1 (0,1) = -1 := by decide
  have r2 : rect (0:Fin 2) 1 (0:Fin 2) 1 (1,0) = -1 := by decide
  have r3 : rect (0:Fin 2) 1 (0:Fin 2) 1 (1,1) = 1 := by decide
  constructor
  · intro h
    have h0 : y.val (0,0) - x.val (0,0) = 1 := (congrFun h (0,0)).trans r0
    funext j
    fin_cases j
    · exact h0
    · change y.val (0,1) - x.val (0,1) = -1
      omega
  · intro h
    have h0 : y.val (0,0) - x.val (0,0) = 1 := congrFun h 0
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact h0.trans r0.symm
    · refine Eq.trans (?_ : y.val (0,1) - x.val (0,1) = -1) r1.symm
      omega
    · refine Eq.trans (?_ : y.val (1,0) - x.val (1,0) = -1) r2.symm
      omega
    · refine Eq.trans (?_ : y.val (1,1) - x.val (1,1) = 1) r3.symm
      omega

/-- The rectangle walk at `k = 2` is the walk on `n+1` points of Interval. -/
theorem firstRow_P {n : ℕ} (hn : 0 < n) (x y : Point 2 n) :
    (mesh 2 n hn).P x y = segData.P (segRhs n) (firstRow n x) (firstRow n y) := by
  classical
  let e := firstRow n
  let _ : Fintype (segData.fiber (segRhs n)) := Fintype.ofEquiv _ e
  let Q : Matrix (segData.fiber (segRhs n)) (segData.fiber (segRhs n)) ℝ :=
    fun z w => (mesh 2 n hn).P (e.symm z) (e.symm w)
  have hadj (z w : segData.fiber (segRhs n)) : (segData.fiberGraph (segRhs n)).Adj z w ↔
      Adj (rectMoves (Fin 2) (Fin 2)) (e.symm z) (e.symm w) := by
    have h1 := diff_iff (e.symm z) (e.symm w)
    have h2 := diff_iff (e.symm w) (e.symm z)
    change _ ↔ (e (e.symm w)).1 - (e (e.symm z)).1 = _ at h1
    change _ ↔ (e (e.symm z)).1 - (e (e.symm w)).1 = _ at h2
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1 h2
    have hm (g : Fin 2 → ℤ) : g ∈ segData.moves ↔ g = ![1,-1] := by simp [segData]
    rw [MoveData.fiberGraph_adj, hm, hm, Adj, mem_signed, mem_rect, mem_rect, neg_sub, h1, h2]
  have h : Q = Walk.transition segData (segRhs n) := by
    refine Walk.eq_transition (fun z w hzw => ?_) fun z => ?_
    · split_ifs with ha
      · refine (edgeWeight 2 n hn _ _ ((hadj z w).1 ha)).trans ?_
        norm_num [MoveData.s, segData]
      · exact slice_P_eq_zero_of_not_adj (mesh 2 n hn) (e.symm.injective.ne hzw)
          fun h => ha ((hadj z w).2 ((graph_adj _ _ _).1 h))
    · exact (e.symm.sum_comp fun y => (mesh 2 n hn).P (e.symm z) y).trans
        ((mesh 2 n hn).P.row_sum _)
  rw [Gaussian.P_eq_transition, ← h]
  change _ = (mesh 2 n hn).P (e.symm (e x)) (e.symm (e y))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem pow_transport {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (e : X ≃ Y) (A : Matrix X X ℝ) (B : Matrix Y Y ℝ)
    (h : ∀ x y, A x y = B (e x) (e y)) (t : ℕ) (x y : X) : (A^t) x y = (B^t) (e x) (e y) := by
  induction t generalizing y with
  | zero => simp only [pow_zero, Matrix.one_apply, e.injective.eq_iff]
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    exact sum_congr rfl fun v _ => by rw [ih v, h]

/-- The transition matrix of the tables with `k = 2`. -/
def chain {n : ℕ} (hn : 0 < n) : Matrix (Point 2 n) (Point 2 n) ℝ :=
  fun x y => (mesh 2 n hn).P x y

/-- The states of the interval family at index `m` have margin `m+1`. -/
def row (m : ℕ) : Point 2 (m+1) ≃ segFamily.State m := firstRow (m+1)

theorem row_pow (m i : ℕ) (x y : Point 2 (m+1)) :
    ((mesh 2 (m+1) m.succ_pos).P ^ i) x y = (segFamily.P m ^ i) (row m x) (row m y) :=
  pow_transport (row m) _ _ (firstRow_P m.succ_pos) i x y

/-- The eigenvalue `cos²(jπ/(2(n+1)))`. -/
def eigen (n j : ℕ) : ℝ := Real.cos (j * Real.pi / (2*((n:ℝ)+1)))^2

/-- The vector `f_j(l) = cos(jπ(l+1/2)/(n+1))`, `l` the upper left entry. -/
def cosVec (n j : ℕ) (x : Point 2 n) : ℝ :=
  Real.cos (j * Real.pi * ((x.val (0,0) : ℝ) + 1/2) / ((n:ℝ)+1))

theorem eigen_eq_rate (m j : ℕ) : eigen (m+1) j = Interval.rate m j := by
  rw [eigen, Interval.rate, Real.cos_sq]
  congr 2
  push_cast
  have : (m:ℝ)+2 ≠ 0 := by positivity
  have h : (m:ℝ)+1+1 = m+2 := by ring
  rw [h]
  field_simp

private theorem cosVec_eq (m j : ℕ) (x : Point 2 (m+1)) :
    cosVec (m+1) j x = Interval.wave m j (row m x) := by
  rw [cosVec, Interval.wave, Interval.cosine]
  congr 1
  change _ = (((x.val (0,0) : ℤ):ℝ) + 1/2) * _
  push_cast
  have h : (m:ℝ)+1+1 = m+2 := by ring
  rw [h]
  ring

/-- `f_j` is an eigenvector, both endpoints included. -/
theorem cosVec_eigen {n : ℕ} (hn : 0 < n) (j : ℕ) (x : Point 2 n) :
    ∑ y, chain hn x y * cosVec n j y = eigen n j * cosVec n j x := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have h := congrFun (Interval.cosine_eigen m j) (row m x)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [← (row m).sum_comp] at h
  rw [cosVec_eq, eigen_eq_rate]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) h
  rw [cosVec_eq]
  exact congrArg (· * _) (firstRow_P hn x y)

theorem eigen_strictAnti (n : ℕ) : StrictAnti fun j : Fin (n+1) => eigen n j := by
  intro i j h
  have hn : (0:ℝ) < 2*((n:ℝ)+1) := by positivity
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have hlt : (j.val:ℝ) * Real.pi / (2*((n:ℝ)+1)) < Real.pi/2 := by
    rw [div_lt_div_iff₀ hn two_pos]
    nlinarith [Real.pi_pos]
  have hij : (i.val:ℝ) * Real.pi / (2*((n:ℝ)+1)) < j.val * Real.pi / (2*((n:ℝ)+1)) := by
    have : (i.val:ℝ) < j.val := by exact_mod_cast h
    gcongr
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) hlt.le hij
  exact pow_lt_pow_left₀ hc
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, show
      (0:ℝ) ≤ (j.val:ℝ) * Real.pi / (2*((n:ℝ)+1)) by positivity]) hlt.le) two_ne_zero

open Polynomial in
/-- **The full spectrum with multiplicities**: the characteristic polynomial of the chain. The
values are distinct by `eigen_strictAnti`. -/
theorem segment_charpoly [DecidableEq (Point 2 n)] (hn : 0 < n) :
    (chain hn).charpoly = ∏ j : Fin (n+1), (X - C (eigen n j)) := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hc : Fintype.card (segFamily.State m) = m+2 := card_seg m
  have e' := Fintype.equivOfCardEq (show Fintype.card (segFamily.State m) =
    Fintype.card (Fin (m+2)) by rw [hc, Fintype.card_fin])
  let e := (row m).trans e'
  let S := (Interval.synthesis m).submatrix e'.symm id
  let A := (Interval.analysisMatrix m).submatrix id e'.symm
  let Λ : Matrix (Fin (m+2)) (Fin (m+2)) ℝ := diagonal fun j => eigen (m+1) j
  obtain ⟨b1,b2⟩ := Interval.cosine_basis m
  have hAS : A * S = 1 := by
    rw [← b1]
    exact (Matrix.submatrix_mul_equiv _ _ _ e'.symm _)
  have hSA : S * A = 1 := by
    rw [show S * A = (Interval.synthesis m * Interval.analysisMatrix m).submatrix e'.symm e'.symm
      from (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm, b2]
    exact Matrix.submatrix_one_equiv _
  have hPS : reindex e e (chain hn) * S = S * Λ := by
    ext i j
    rw [Matrix.mul_apply, mul_diagonal, ← e.sum_comp]
    have h := cosVec_eigen hn j (e.symm i)
    have hS (y : Point 2 (m+1)) : S (e y) j = cosVec (m+1) j y := by
      rw [cosVec_eq]
      change Interval.wave m j (e'.symm (e' (row m y))) = _
      rw [Equiv.symm_apply_apply]
    have hi : S i j = cosVec (m+1) j (e.symm i) := by rw [← hS, Equiv.apply_symm_apply]
    simp only [hS, hi, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rw [h, mul_comm]
  have hP : reindex e e (chain hn) = S * (Λ * A) := by
    rw [← Matrix.mul_assoc, ← hPS, Matrix.mul_assoc, hSA, Matrix.mul_one]
  rw [← charpoly_reindex e, hP, charpoly_mul_comm, Matrix.mul_assoc, hAS, Matrix.mul_one,
    charpoly_diagonal]

end ReflectedFiber.SquareProfile
