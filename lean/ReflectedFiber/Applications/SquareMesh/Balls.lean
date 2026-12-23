import ReflectedFiber.Applications.SquareMesh.Base

/-! Cardinalities of the tables and of all graph balls, `lem:balls` (meshes.tex 66–92), the metric
comparison `eq:metric` and the diameter (meshes.tex 41–49). Every constant is chosen after the side
length `k` and before the margin `n`. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open FiberMix FiberMix.Rect Finset

/-- The rows and columns after the first determine a table. -/
theorem block_ext {k n : ℕ} {x y : Point (k+1) n}
    (b : ∀ i j : Fin k, x.val (i.succ,j.succ) = y.val (i.succ,j.succ)) : x = y := by
  have a (i : Fin k) (j : Fin (k+1)) : x.val (i.succ,j) = y.val (i.succ,j) := by
    cases j using Fin.cases with
    | succ j => exact b i j
    | zero =>
      have h := (Table.row x i.succ).trans (Table.row y i.succ).symm
      simp only [Fin.sum_univ_succ, b] at h
      exact add_right_cancel h
  apply Subtype.ext
  funext ⟨i,j⟩
  cases i using Fin.cases with
  | succ i => exact a i j
  | zero =>
    have h := (Table.col x j).trans (Table.col y j).symm
    simp only [Fin.sum_univ_succ, a] at h
    exact add_right_cancel h

/-- A set of tables whose entries differ by at most `D` has at most `(D+1)^((k-1)^2)` members. -/
theorem card_le_of_diff {k n : ℕ} (hk : 0 < k) (S : Finset (Point k n)) (D : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ p, |x.val p - y.val p| ≤ D) : S.card ≤ (D+1)^((k-1)^2) := by
  obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have := card_le_of_coord_diff S (fun x (p : Fin k × Fin k) => x.val (p.1.succ,p.2.succ))
    (fun x _ y _ e => block_ext fun i j => congrFun e (i,j)) D
    (fun x hx y hy p => h x hx y hy _)
  simpa [Fintype.card_prod, sq] using this

variable (k : ℕ) [Nontrivial (Fin k)]

theorem two_le : 2 ≤ k := by
  have : 1 < k := by simpa using Fintype.one_lt_card (α := Fin k)
  exact this

/-- `M_n ≍ n^d`, `d = (k-1)^2`. -/
theorem card_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
    c * (n : ℝ)^((k-1)^2) ≤ Fintype.card (Point k n) ∧
      (Fintype.card (Point k n) : ℝ) ≤ C * (n : ℝ)^((k-1)^2) := by
  have hk := two_le k
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  let B : ℕ := (l+1)*l^2
  have hB : 0 < B := by have : 0 < l := by omega
                        positivity
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(1/B)^(l^2), 2^(l^2), by positivity, by positivity, fun n hn => ⟨?_,?_⟩⟩
  · have h := card_lower l n (n/B) (by rw [← mul_assoc]; exact Nat.mul_div_le n B)
    have h1 : (n : ℝ)/B ≤ (n/B : ℕ) + 1 := by
      rw [div_le_iff₀ hB']
      have := Nat.lt_div_mul_add (a := n) hB
      exact_mod_cast (show n ≤ (n/B+1)*B by rw [add_mul, one_mul]; exact this.le)
    simp only [Nat.add_sub_cancel]
    rw [← mul_pow, one_div_mul_eq_div]
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    exact_mod_cast h
  · have h := card_upper l n
    simp only [Nat.add_sub_cancel]
    rw [← mul_pow]
    refine (show (Fintype.card (Point (l+1) n) : ℝ) ≤ ((n+1 : ℕ) : ℝ)^(l^2) by exact_mod_cast h).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith

omit [Nontrivial (Fin k)] in
theorem sum_entries {n : ℕ} (x : Point k n) : ∑ p, (x.val p : ℝ) = k * n := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin k) : ∑ j, (x.val (i,j) : ℝ) = n := by
    have := Table.row x i
    exact_mod_cast this
  simp [h]

omit [Nontrivial (Fin k)] in
theorem entry_nonneg {n : ℕ} (x : Point k n) (p) : (0 : ℝ) ≤ x.val p := by
  exact_mod_cast Table.nonneg x p

omit [Nontrivial (Fin k)] in
theorem cast_dist1 {n : ℕ} (x y : Point k n) :
    (dist1 (y.val - x.val) : ℝ) = ∑ p, |(y.val p : ℝ) - x.val p| := by
  unfold dist1
  push_cast
  exact sum_congr rfl fun p _ => by simp [Nat.cast_natAbs]

omit [Nontrivial (Fin k)] in
theorem sum_diff_le {n : ℕ} (x y : Point k n) :
    ∑ p, |(y.val p : ℝ) - x.val p| ≤ 2 * k * n := by
  calc _ ≤ ∑ p, ((y.val p : ℝ) + x.val p) := sum_le_sum fun p _ => by
        rw [abs_le]; constructor <;> linarith [entry_nonneg k x p, entry_nonneg k y p]
    _ = _ := by rw [sum_add_distrib, sum_entries, sum_entries]; ring

theorem coord_le {n : ℕ} (x y : Point k n) (p) :
    |(x.val p : ℝ) - y.val p| ≤ FiberMix.d (rectMoves (Fin k) (Fin k)) x y :=
  (delta_le_iff_real.mp le_rfl p).trans (by exact_mod_cast δ_le_d x y)

/-- **`lem:balls`.** Two-sided volume of every ball of radius at least one, uniformly in the
margin and the centre. The exponent is `d = (k-1)^2`. -/
theorem balls : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n (hn : 0 < n) (x : Point k n) (r : ℝ), 1 ≤ r →
    c * (min r n)^((k-1)^2) ≤ (mesh k n hn).V x r ∧
      ((mesh k n hn).V x r : ℝ) ≤ C * (min r n)^((k-1)^2) := by
  have hk := two_le k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨c,C,hc,hC,hM⟩ := card_order k
  obtain ⟨J,hJ⟩ := segments k
  set e := (k-1)^2 with he
  let K : ℝ := k*k*J + 1
  have hK : 1 ≤ K := by dsimp [K]; have : (0:ℝ) ≤ k*k*J := by positivity
                        linarith
  let a : ℝ := min (c * (1/(2*k*(2*J+1)))^e) ((1/K)^e)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, max C (3^e), ha, by positivity, fun n hn x r hr => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have hm : 0 < min r (n : ℝ) := lt_min hr0 hn0
  let S := mesh k n hn
  have memQ (y : Point k n) : y ∈ S.Q x r ↔ (FiberMix.d (rectMoves (Fin k) (Fin k)) x y : ℝ) ≤ r :=
    mem_Q _ x y r
  constructor
  · rcases le_total r K with h | h
    · have h1 : (1 : ℝ) ≤ S.V x r := by
        exact_mod_cast one_le_card_ball _ x hr0.le
      refine le_trans ?_ h1
      calc a * (min r n)^e ≤ (1/K)^e * K^e := by
            refine mul_le_mul (min_le_right _ _) ?_ (by positivity) (by positivity)
            exact pow_le_pow_left₀ hm.le ((min_le_left _ _).trans h) _
        _ = 1 := by rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
    · -- contract the whole fiber towards the centre
      let θ : ℝ := min 1 (r/(2*k*n))
      have hθ : 0 < θ := lt_min one_pos (by positivity)
      have hθ1 : θ ≤ 1 := min_le_left _ _
      choose z hz0 hz1 hz using fun y => hJ n x y
      let f (y : Point k n) := z y ⟨θ, hθ.le, hθ1⟩
      have hf (y p) : |((f y).val p : ℝ) - ((1-θ)*x.val p + θ*y.val p)| ≤ J :=
        hz y ⟨θ, hθ.le, hθ1⟩ p
      have hmem (y) (_ : y ∈ (univ : Finset (Point k n))) : f y ∈ S.Q x r := by
        rw [memQ]
        have h1 : (2 * FiberMix.d (rectMoves (Fin k) (Fin k)) x (f y) : ℝ) ≤
            dist1 ((f y).val - x.val) := by exact_mod_cast two_mul_d_le x (f y)
        rw [cast_dist1] at h1
        have h2 : ∑ p, |((f y).val p : ℝ) - x.val p| ≤
            ∑ p : Fin k × Fin k, ((J : ℝ) + θ * |(y.val p : ℝ) - x.val p|) := by
          refine sum_le_sum fun p _ => ?_
          have e1 : ((f y).val p : ℝ) - x.val p =
              (((f y).val p : ℝ) - ((1-θ)*x.val p + θ*y.val p)) + θ*((y.val p : ℝ) - x.val p) := by ring
          rw [e1]
          refine (abs_add_le _ _).trans (add_le_add (hf y p) ?_)
          rw [abs_mul, abs_of_pos hθ]
        rw [sum_add_distrib, ← mul_sum] at h2
        have h3 : ∑ _p : Fin k × Fin k, (J : ℝ) = k*k*J := by simp [Fintype.card_prod]
        have h4 : θ * ∑ p, |(y.val p : ℝ) - x.val p| ≤ r := by
          refine (mul_le_mul_of_nonneg_left (sum_diff_le k x y) hθ.le).trans ?_
          refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
          field_simp
        have h5 : (k:ℝ)*k*J ≤ r := by dsimp [K] at h; linarith
        linarith
      have hcount (w : Point k n) (_ : w ∈ S.Q x r) :
          (univ.filter fun y => f y = w).card ≤ (⌊2*J/θ⌋₊+1)^e := by
        refine card_le_of_diff (by omega) _ _ fun y hy y' hy' p => ?_
        have e1 := abs_le.1 (hf y p)
        have e2 := abs_le.1 (hf y' p)
        rw [(mem_filter.1 hy).2] at e1
        rw [(mem_filter.1 hy').2] at e2
        have h1 : |(y.val p : ℝ) - y'.val p| ≤ 2*J/θ := by
          have e3 : |(y.val p : ℝ) - y'.val p| * θ = |((y.val p : ℝ) - y'.val p) * θ| := by
            rw [abs_mul, abs_of_pos hθ]
          rw [le_div_iff₀ hθ, e3, abs_le]
          constructor <;> linarith
        have h2 : ((|y.val p - y'.val p|).toNat : ℝ) ≤ 2*J/θ := by
          refine le_trans (le_of_eq ?_) h1
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _)]
          push_cast; rfl
        have h3 := Nat.le_floor h2
        have := Int.toNat_of_nonneg (abs_nonneg (y.val p - y'.val p))
        rw [← this]
        exact_mod_cast h3
      have h1 := card_le_mul_card_image_of_maps_to hmem _ hcount
      have h2 : (Fintype.card (Point k n) : ℝ) ≤ ((2*J+1)/θ)^e * S.V x r := by
        refine le_trans (show (Fintype.card (Point k n) : ℝ) ≤
          (((⌊2*J/θ⌋₊+1)^e * S.V x r : ℕ) : ℝ) by exact_mod_cast h1) ?_
        push_cast
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
        have h3 := Nat.floor_le (show (0:ℝ) ≤ 2*J/θ by positivity)
        have h4 : 1 ≤ 1/θ := by rw [le_div_iff₀ hθ]; linarith
        rw [add_div]; linarith
      have h3 := (hM n hn).1.trans h2
      have h4 : min r n / (2*k) ≤ n*θ := by
        rw [mul_min_of_nonneg _ _ hn0.le, le_min_iff]
        have hk1 : (1:ℝ) ≤ 2*k := by
          have : (2:ℝ) ≤ k := by exact_mod_cast hk
          linarith
        constructor
        · rw [mul_one, div_le_iff₀ (by positivity)]
          exact (min_le_right _ _).trans (le_mul_of_one_le_right hn0.le hk1)
        · rw [show (n:ℝ)*(r/(2*k*n)) = r/(2*k) by field_simp]
          gcongr
          exact min_le_left _ _
      calc a * (min r n)^e ≤ c * (1/(2*k*(2*J+1)))^e * (min r n)^e := by
            gcongr; exact min_le_left _ _
        _ = c * (min r n / (2*k))^e * (1/(2*J+1))^e := by
            have e3 : min r (n:ℝ)/(2*k) * (1/(2*J+1)) = 1/(2*k*(2*J+1)) * min r n := by field_simp
            simp only [mul_assoc c, ← mul_pow, e3]
        _ ≤ c * (n*θ)^e * (1/(2*J+1))^e := by gcongr
        _ = (c * n^e) * (θ/(2*J+1))^e := by
            rw [mul_pow, div_eq_mul_one_div θ, mul_pow]; ring
        _ ≤ (((2*J+1)/θ)^e * S.V x r) * (θ/(2*J+1))^e := by gcongr
        _ = S.V x r := by
            rw [mul_right_comm, ← mul_pow, div_mul_div_cancel₀ (by positivity),
              div_self (by positivity), one_pow, one_mul]
  · rw [show min r (n:ℝ) = if r ≤ n then r else n from min_def _ _]
    split_ifs with h
    · have h1 : S.V x r ≤ (⌊2*r⌋₊+1)^e := by
        refine card_le_of_diff (by omega) _ _ fun y hy y' hy' p => ?_
        have e1 := (coord_le k x y p).trans ((memQ y).1 hy)
        have e2 := (coord_le k x y' p).trans ((memQ y').1 hy')
        rw [abs_le] at e1 e2
        have h1 : |(y.val p : ℝ) - y'.val p| ≤ 2*r := by
          rw [abs_le]; constructor <;> linarith
        have h2 : ((|y.val p - y'.val p|).toNat : ℝ) ≤ 2*r := by
          refine le_trans (le_of_eq ?_) h1
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _)]
          push_cast; rfl
        have h3 := Nat.le_floor h2
        have := Int.toNat_of_nonneg (abs_nonneg (y.val p - y'.val p))
        rw [← this]
        exact_mod_cast h3
      calc (S.V x r : ℝ) ≤ ((⌊2*r⌋₊+1 : ℕ) : ℝ)^e := by exact_mod_cast h1
        _ ≤ (3*r)^e := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := Nat.floor_le (show 0 ≤ 2*r by positivity)
            push_cast; linarith
        _ = 3^e * r^e := mul_pow _ _ _
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · have h1 : (S.V x r : ℝ) ≤ Fintype.card (Point k n) := by
        exact_mod_cast card_le_univ (S.Q x r)
      refine (h1.trans (hM n hn).2).trans ?_
      gcongr
      exact le_max_left _ _

end ReflectedFiber.SquareMesh
