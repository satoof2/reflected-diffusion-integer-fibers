import ReflectedFiber.Applications.SquareMesh.Base

/-! `eq:metric` (meshes.tex 41–44) and the diameter (45–49), with the constants of the paper. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open FiberMix FiberMix.Rect Finset

variable (k : ℕ)

/-- The Frobenius distance of two unscaled integer tables. -/
def frob {n : ℕ} (x y : Point k n) : ℝ := √(∑ p, ((x.val p : ℝ) - y.val p)^2)

theorem frob_eq_dist {n : ℕ} (hn : 0 < n) (x y : Point k n) :
    frob k x y = n * dist (scaled k x) (scaled k y) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [frob, EuclideanSpace.dist_eq, ← Real.sqrt_sq h0.le, ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Real.dist_eq, sq_abs]
  change _ = (n:ℝ)^2 * ((x.val p : ℝ)/n - (y.val p : ℝ)/n)^2
  field_simp

private theorem frob_triangle {n : ℕ} (hn : 0 < n) (x y z : Point k n) :
    frob k x z ≤ frob k x y + frob k y z := by
  simp only [frob_eq_dist k hn, ← mul_add]
  gcongr
  exact dist_triangle _ _ _

/-- One unit move has Frobenius length two. -/
theorem frob_step [Nontrivial (Fin k)] {n : ℕ} {x y : Point k n}
    (h : Adj (rectMoves (Fin k) (Fin k)) x y) : frob k x y = 2 := by
  have sq_rect (i j a b : Fin k) (hij : i ≠ j) (hab : a ≠ b) :
      ∑ p, (rect i j a b p : ℝ)^2 = 4 := by
    have aux (i j : Fin k) (hij : i ≠ j) : ∑ t, ((ind i t - ind j t : ℤ) : ℝ)^2 = 2 := by
      have (t : Fin k) : ((ind i t - ind j t : ℤ) : ℝ)^2 =
          (if t = i then 1 else 0) + (if t = j then 1 else 0) := by
        unfold ind
        by_cases h1 : t = i <;> by_cases h2 : t = j <;> simp_all
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      norm_num
    rw [Fintype.sum_prod_type]
    simp only [rect, Int.cast_mul, mul_pow, ← mul_sum, ← sum_mul]
    rw [aux i j hij, aux a b hab]; norm_num
  have e : ∑ p, ((x.val p : ℝ) - y.val p)^2 = 4 := by
    unfold Adj at h
    rw [mem_signed] at h
    rcases h with h | h <;> obtain ⟨i,j,a,b,hij,hab,e⟩ := mem_rectSet.1 h <;>
      rw [← sq_rect i j a b hij.ne hab.ne] <;> refine sum_congr rfl fun p _ => ?_ <;>
      have ep := congrFun e p <;>
      simp only [Pi.neg_apply, Pi.sub_apply] at ep <;> rw [ep] <;> push_cast <;> ring
  rw [frob, e, show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **`eq:metric`.** `|a-b|/2 ≤ ρ_n(a,b) ≤ (k/2)|a-b|`. -/
theorem metric [Nontrivial (Fin k)] {n : ℕ} (hn : 0 < n) (x y : Point k n) :
    1/2 * frob k x y ≤ (mesh k n hn).d x y ∧ ((mesh k n hn).d x y : ℝ) ≤ k/2 * frob k x y := by
  constructor
  · obtain ⟨p,hp⟩ : ∃ p : (graph (marginMat (Fin k) (Fin k)) (rectMoves (Fin k) (Fin k))
        (margins (margin k n) (margin k n))).Walk x y, p.length = (mesh k n hn).d x y :=
      (mesh k n hn).connected.exists_walk_length_eq_dist x y
    have key : ∀ {x y : Point k n}
        (p : (graph (marginMat (Fin k) (Fin k)) (rectMoves (Fin k) (Fin k))
          (margins (margin k n) (margin k n))).Walk x y), frob k x y ≤ 2 * p.length := by
      intro x y p
      induction p with
      | nil => simp [frob]
      | @cons u v w h p ih =>
        refine (frob_triangle k hn u v w).trans ?_
        rw [frob_step k ((graph_adj _ _ _).1 h), SimpleGraph.Walk.length_cons]
        push_cast; linarith
    have := key p
    have hp' : ((mesh k n hn).d x y : ℝ) = p.length := by exact_mod_cast hp.symm
    rw [hp']
    linarith
  · have h1 : (2 * (mesh k n hn).d x y : ℝ) ≤ dist1 (y.val - x.val) := by
      exact_mod_cast two_mul_d_le x y
    have h2 : (dist1 (y.val - x.val) : ℝ) = ∑ p, |(x.val p : ℝ) - y.val p| := by
      unfold dist1
      push_cast
      exact sum_congr rfl fun p _ => by simp [Nat.cast_natAbs, abs_sub_comm]
    have h3 : ∑ p, |(x.val p : ℝ) - y.val p| ≤ k * frob k x y := by
      refine le_of_sq_le_sq ?_ (by unfold frob; positivity)
      rw [mul_pow, frob, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      simp [Fintype.card_prod, sq]
    rw [h2] at h1
    linarith

/-- `n` times a permutation matrix. -/
def permTable (n : ℕ) (σ : Equiv.Perm (Fin k)) : Point k n :=
  ⟨fun p => if σ p.1 = p.2 then n else 0, (mem_fiber_iff _ _ _).2 ⟨fun p => by split <;> positivity,
    fun i => by simp [margin], fun j => by
      simp only [margin]
      rw [Fintype.sum_eq_single (σ.symm j) (fun i hi => ite_eq_right fun h => hi (by simp [← h]))]
      simp⟩⟩

/-- Disjoint permutation matrices at scale `n` have distance `n√(2k)`. -/
theorem frob_permTable (n : ℕ) (σ τ : Equiv.Perm (Fin k)) (h : ∀ i, σ i ≠ τ i) :
    frob k (permTable k n σ) (permTable k n τ) = n * √(2*k) := by
  have e : ∑ p : Fin k × Fin k, (((permTable k n σ).val p : ℝ) - (permTable k n τ).val p)^2 =
      (n:ℝ)^2 * (2*k) := by
    have (i j : Fin k) : (((permTable k n σ).val (i,j) : ℝ) - (permTable k n τ).val (i,j))^2 =
        (if σ i = j then (n:ℝ)^2 else 0) + (if τ i = j then (n:ℝ)^2 else 0) := by
      have hi := h i
      simp only [permTable]
      by_cases h1 : σ i = j <;> by_cases h2 : τ i = j
      · exact absurd (h1.trans h2.symm) hi
      all_goals simp [h1, h2]
    simp only [Fintype.sum_prod_type, this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [frob, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]

/-- `n√(2k)/2 ≤ diam ≤ kn`. -/
theorem diameter [Nontrivial (Fin k)] {n : ℕ} (hn : 0 < n) :
    n * √(2*k) / 2 ≤ (mesh k n hn).R ∧ (mesh k n hn).R ≤ k*n := by
  constructor
  · have hk : 1 < k := by simpa using Fintype.one_lt_card (α := Fin k)
    obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
    have h (i : Fin (l+2)) : finRotate (l+2) i ≠ (1 : Equiv.Perm (Fin (l+2))) i := by
      rw [finRotate_apply]; simp
    have h1 := (metric (l+2) hn (permTable _ n (finRotate _)) (permTable _ n 1)).1
    rw [frob_permTable _ n _ _ h] at h1
    have h2 : ((mesh (l+2) n hn).d (permTable _ n (finRotate _)) (permTable _ n 1) : ℝ) ≤
      (mesh (l+2) n hn).R := by exact_mod_cast (mesh (l+2) n hn).d_le_R _ _
    linarith
  · refine Finset.sup_le fun (x : Point k n) _ => Finset.sup_le fun (y : Point k n) _ => ?_
    have h1 : 2 * FiberMix.d (rectMoves (Fin k) (Fin k)) x y ≤ dist1 (y.val - x.val) :=
      two_mul_d_le x y
    have sum_e (x : Point k n) : ∑ p, x.val p = k * n := by
      rw [Fintype.sum_prod_type]
      simp [Table.row, margin]
    have h2 : ((dist1 (y.val - x.val) : ℕ) : ℤ) ≤ 2 * (k*n) := by
      unfold dist1
      push_cast
      calc _ ≤ ∑ p, (y.val p + x.val p) := sum_le_sum fun p _ => by
            have := Table.nonneg x p
            have := Table.nonneg y p
            rw [Pi.sub_apply, abs_le]; constructor <;> linarith
        _ = _ := by
            have a := sum_e x
            have b := sum_e y
            rw [sum_add_distrib]; linarith
    have h3 : dist1 (y.val - x.val) ≤ 2 * (k*n) := by exact_mod_cast h2
    change FiberMix.d (rectMoves (Fin k) (Fin k)) x y ≤ _
    omega

end ReflectedFiber.SquareMesh
