import ReflectedFiber.Applications.Clocks
import ReflectedFiber.Consequences.Prescribed.Interval

/-!
# The interval check of `check_small.py`: `crossing`

`paper/interval.tex`, "Finite computations" and "What makes a useful check" (Time).

* `stored n l i j` is the integer matrix `a_ij = 4 ^ l P ^ l (i, j)` of the program, with its update
  rule. A missing neighbor is replaced by the endpoint.
* `Passed n l` is the loop condition `2 max_i ∑_j |(n + 1) a_ij - 4 ^ l| ≤ (n + 1) 4 ^ l`.
* `search` is the loop itself. It examines the times in increasing order.
* `four_pow_mul_pow`, `passed_iff`, `firstCrossing_iff`: these integers describe the walk on
  `0, …, n` for every `n = k + 1`, and the first passage is the mixing time for the threshold `1/4`.
* `crossing_values`: the six values of the table, by evaluation in the kernel.

The evaluation does not iterate the whole matrix. By folding, `a_ij = c (i - j) + c (i + j + 1)` for
one even `2 (n + 1)`-periodic sequence `c = coef (n + 1) l`, of which `n + 2` entries are stored.
Nothing here is asymptotic: each value concerns one `n`.
-/

open Finset Matrix

namespace ReflectedFiber.SmallChecks

open Test Prescribed

/-! ### The program -/

/-- The stored integers `a_ij` at time `l` on `0, …, n`. -/
def stored (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = j then 1 else 0
  | l + 1, i, j => 2 * stored n l i j + stored n l i (j - 1) + stored n l i (min (j + 1) n)

/-- The integer deviation `∑_j |(n + 1) a_ij - 4 ^ l|` of row `i`. -/
def deviation (n l i : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), (((n + 1 : ℕ) : ℤ) * stored n l i j - 4 ^ l).natAbs

/-- The integer threshold test of the program. -/
def Passed (n l : ℕ) : Prop := 2 * (range (n + 1)).sup (deviation n l) ≤ (n + 1) * 4 ^ l

instance (n l : ℕ) : Decidable (Passed n l) := Nat.decLe _ _

/-- The loop: test the times `t, t + 1, …` in this order, at most `fuel` of them. -/
def search (n : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, t => if Passed n t then some t else search n fuel (t + 1)

/-- `t` passes the test and every earlier time fails it. -/
def FirstCrossing (n t : ℕ) : Prop := Passed n t ∧ ∀ s < t, ¬ Passed n s

theorem search_eq_some_iff {n fuel t : ℕ} :
    search n fuel 0 = some t ↔ t < fuel ∧ FirstCrossing n t := by
  have key : ∀ fuel s, search n fuel s = some t ↔
      s ≤ t ∧ t < s + fuel ∧ Passed n t ∧ ∀ u, s ≤ u → u < t → ¬ Passed n u := by
    intro fuel
    induction fuel with
    | zero => intro s; simp only [search]; constructor
              · intro h; cases h
              · rintro ⟨h1, h2, -⟩; omega
    | succ f ih =>
      intro s
      rw [search]
      split_ifs with hs
      · constructor
        · intro h
          obtain rfl := Option.some.inj h
          exact ⟨le_rfl, by omega, hs, fun u h1 h2 => by omega⟩
        · rintro ⟨h1, -, -, h4⟩
          rcases h1.eq_or_lt with rfl | h
          · rfl
          · exact (h4 s le_rfl h hs).elim
      · rw [ih]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, by omega, h3, fun u h5 h6 => ?_⟩
          rcases h5.eq_or_lt with rfl | h
          · exact hs
          · exact h4 u h h6
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨?_, by omega, h3, fun u h5 h6 => h4 u (by omega) h6⟩
          rcases h1.eq_or_lt with rfl | h
          · exact (hs h3).elim
          · exact h
  rw [key]
  simp [FirstCrossing]

/-! ### Folding -/

/-- The coefficients of `(x + 2 + x⁻¹) ^ l` modulo `x ^ (2 m) = 1`. -/
def coef (m : ℕ) : ℕ → ℤ → ℕ
  | 0, k => if (2 * m : ℤ) ∣ k then 1 else 0
  | l + 1, k => 2 * coef m l k + coef m l (k - 1) + coef m l (k + 1)

theorem coef_neg (m l : ℕ) (k : ℤ) : coef m l (-k) = coef m l k := by
  induction l generalizing k with
  | zero => simp [coef]
  | succ l ih =>
    rw [coef, coef, ih, show -k - 1 = -(k + 1) by ring, show -k + 1 = -(k - 1) by ring, ih, ih]
    ring

theorem coef_period (m l : ℕ) (k : ℤ) : coef m l (k + 2 * m) = coef m l k := by
  induction l generalizing k with
  | zero => simp [coef]
  | succ l ih =>
    rw [coef, coef, ih, show k + 2 * m - 1 = k - 1 + 2 * m by ring,
      show k + 2 * m + 1 = k + 1 + 2 * m by ring, ih, ih]

/-- The folded kernel from `i`, for all integer arguments. -/
def folded (n l : ℕ) (i j : ℤ) : ℕ := coef (n + 1) l (i - j) + coef (n + 1) l (i + j + 1)

theorem folded_left (n l : ℕ) (i : ℤ) : folded n l i (-1) = folded n l i 0 := by
  simp only [folded, sub_neg_eq_add, sub_zero, add_zero]
  rw [show i + -1 + 1 = i by ring, add_comm]

theorem folded_right (n l : ℕ) (i : ℤ) : folded n l i (n + 1) = folded n l i n := by
  unfold folded
  have h1 := coef_period (n + 1) l (i - (n + 1))
  have h2 := coef_period (n + 1) l (i - n)
  rw [← h1, ← h2, add_comm]
  congr 2 <;> push_cast <;> ring

theorem folded_succ (n l : ℕ) (i j : ℤ) :
    folded n (l + 1) i j = 2 * folded n l i j + folded n l i (j - 1) + folded n l i (j + 1) := by
  simp only [folded, coef]
  rw [show i - (j - 1) = i - j + 1 by ring, show i - (j + 1) = i - j - 1 by ring,
    show i + (j - 1) + 1 = i + j + 1 - 1 by ring, show i + (j + 1) + 1 = i + j + 1 + 1 by ring]
  ring

theorem stored_eq_folded {n i j : ℕ} (l : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    stored n l i j = folded n l i j := by
  induction l generalizing j with
  | zero =>
    have h1 : ¬ (2 * ((n + 1 : ℕ) : ℤ)) ∣ (i : ℤ) + j + 1 := by
      intro h
      have := Int.le_of_dvd (by omega) h
      omega
    have h2 : (2 * ((n + 1 : ℕ) : ℤ)) ∣ (i : ℤ) - j ↔ i = j := by
      constructor
      · intro h
        by_contra hne
        have h3 := Int.le_of_dvd (show (0 : ℤ) < |(i : ℤ) - j| from abs_pos.2 (by omega))
          ((dvd_abs _ _).2 h)
        have h4 : |(i : ℤ) - j| ≤ n := abs_le.2 ⟨by omega, by omega⟩
        omega
      · rintro rfl; simp
    simp only [stored, folded, coef, h1, h2, ite_false, add_zero]
  | succ l ih =>
    rw [stored, folded_succ, ih hj, ih (show j - 1 ≤ n by omega), ih (min_le_right _ _)]
    congr 1
    · congr 1
      rcases j with _ | j
      · exact (folded_left n l i).symm
      · simp
    · rcases hj.eq_or_lt with rfl | h
      · rw [min_eq_right (Nat.le_succ _)]; exact (folded_right _ l i).symm
      · rw [min_eq_left h]; simp

/-! ### The walk -/

/-- **The stored integers are `4 ^ l P ^ l`** for the half-lazy walk on `0, …, k + 1`. -/
theorem four_pow_mul_pow (k l : ℕ) (z w : segFamily.State k) :
    4 ^ l * (segFamily.P k ^ l) z w = stored (k + 1) l (idx z).toNat (idx w).toNat := by
  have hz := idx_nonneg z
  have hz' := idx_le z
  have h : ∀ w, 4 ^ l * (segFamily.P k ^ l) z w = (folded (k + 1) l (idx z) (idx w) : ℝ) := by
    induction l with
    | zero =>
      intro w
      have hw := idx_nonneg w
      have hw' := idx_le w
      have h1 := stored_eq_folded (n := k + 1) (i := (idx z).toNat) (j := (idx w).toNat) 0
        (by omega) (by omega)
      rw [Int.toNat_of_nonneg hz, Int.toNat_of_nonneg hw] at h1
      rw [← h1, stored, pow_zero, pow_zero, one_mul, Matrix.one_apply]
      have h2 : z = w ↔ (idx z).toNat = (idx w).toNat := by
        refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
        obtain ⟨i, hi, rfl⟩ := exists_st z
        obtain ⟨j, hj, rfl⟩ := exists_st w
        simp only [idx_st, Int.toNat_natCast] at h
        subst h; rfl
      by_cases h3 : z = w
      · simp [h3]
      · rw [ite_eq_right h3, ite_eq_right (mt h2.2 h3)]; simp
    | succ l ih =>
      intro w
      have hs : ∀ u, segFamily.P k u w = segFamily.P k w u := fun u => segData.P_comm _ _
      have h1 : 4 ^ l * (segFamily.P k ^ (l + 1)) z w =
          (segFamily.P k *ᵥ fun u => (folded (k + 1) l (idx z) (idx u) : ℝ)) w := by
        rw [pow_succ, Matrix.mul_apply, mul_sum]
        simp only [mulVec, dotProduct, ← ih, hs]
        exact sum_congr rfl fun u _ => by ring
      have hr := folded_right (k + 1) l (idx z)
      push_cast at hr
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring] at hr
      rw [pow_succ', mul_assoc, h1, P_mulVec (G := fun j => (folded (k + 1) l (idx z) j : ℝ))
        (by rw [folded_left]) (by rw [hr]), folded_succ]
      push_cast
      ring
  have hw := idx_le w
  rw [h, stored_eq_folded l (by omega) (by omega), Int.toNat_of_nonneg hz,
    Int.toNat_of_nonneg (idx_nonneg w)]

theorem deviation_eq (k l : ℕ) (z : segFamily.State k) :
    (deviation (k + 1) l (idx z).toNat : ℝ) =
      2 * ((k + 2) * 4 ^ l) * segFamily.tv k l z := by
  have hN : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ l ≠ 0 := by positivity
  have h := sum_state (k := k) fun j =>
    |((k : ℝ) + 2) * stored (k + 1) l (idx z).toNat j.toNat - 4 ^ l|
  simp only [Int.toNat_natCast] at h
  rw [FiberFamily.tv, deviation, Nat.cast_sum]
  have h2 : ∀ j : ℕ, (((((k + 1 + 1 : ℕ) : ℤ) * stored (k + 1) l (idx z).toNat j - 4 ^ l).natAbs
      : ℕ) : ℝ) = |((k : ℝ) + 2) * stored (k + 1) l (idx z).toNat j - 4 ^ l| := fun j => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    congr 2
    ring
  simp only [h2]
  rw [← h, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← four_pow_mul_pow, card_seg]
  have h3 : ((k : ℝ) + 2) * (4 ^ l * (segFamily.P k ^ l) z w) - 4 ^ l =
      ((k + 2) * 4 ^ l) * ((segFamily.P k ^ l) z w - ((k + 2 : ℕ) : ℝ)⁻¹) := by
    push_cast
    field_simp
  rw [h3, abs_mul, abs_of_nonneg (by positivity)]
  ring

/-- The integer test decides `d(l) ≤ 1/4`, over all starting states. -/
theorem passed_iff (k l : ℕ) : Passed (k + 1) l ↔ segFamily.worstTV k l ≤ 1 / 4 := by
  have hpos : (0 : ℝ) < (k + 2) * 4 ^ l := by positivity
  have h1 : ∀ z : segFamily.State k,
      2 * deviation (k + 1) l (idx z).toNat ≤ (k + 1 + 1) * 4 ^ l ↔ segFamily.tv k l z ≤ 1 / 4 := by
    intro z
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    rw [deviation_eq]
    constructor <;> intro h <;> nlinarith
  have h2 : segFamily.worstTV k l ≤ 1 / 4 ↔ ∀ z, segFamily.tv k l z ≤ 1 / 4 :=
    ciSup_le_iff (Set.finite_range _).bddAbove
  rw [h2, Passed]
  constructor
  · intro h z
    refine (h1 z).1 (le_trans (Nat.mul_le_mul_left 2 (le_sup (f := deviation (k + 1) l) ?_)) h)
    have := idx_le z
    exact mem_range.2 (by omega)
  · intro h
    obtain ⟨i, hi, he⟩ := exists_mem_eq_sup (range (k + 1 + 1)) (by simp) (deviation (k + 1) l)
    rw [he]
    have hi' : i ≤ k + 1 := by have := mem_range.1 hi; omega
    simpa using (h1 (st k i hi')).2 (h _)

/-- The test at time `l` decides whether the mixing time is at most `l`. -/
theorem passed_iff_mixTime_le (k l : ℕ) : Passed (k + 1) l ↔ segFamily.mixTime k (1 / 4) ≤ l :=
  (passed_iff k l).trans
    ((segFamily.single k).mixTime_P_le_iff (by norm_num : (0 : ℝ) < 1 / 4)).symm

/-- **The first crossing is the mixing time** `mix (1/4)` of the half-lazy walk on `0, …, k + 1`,
counted in proposals. -/
theorem firstCrossing_iff (k t : ℕ) :
    FirstCrossing (k + 1) t ↔ segFamily.mixTime k (1 / 4) = t := by
  simp only [FirstCrossing, passed_iff_mixTime_le, not_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.antisymm (not_lt.1 fun h => lt_irrefl _ (h2 _ h))
  · rintro rfl
    exact ⟨le_rfl, fun _ h => h⟩

/-- The loop terminates and returns the mixing time as soon as the fuel exceeds it. -/
theorem search_eq_mixTime {k fuel : ℕ} (h : segFamily.mixTime k (1 / 4) < fuel) :
    search (k + 1) fuel 0 = some (segFamily.mixTime k (1 / 4)) :=
  search_eq_some_iff.2 ⟨h, (firstCrossing_iff k _).2 rfl⟩

/-! ### Evaluation

The vector `v` holds `coef m l 0, …, coef m l m`. -/

/-- The updated entries after the first, where `p` is the old left neighbor. The last entry reads
its left neighbor twice. -/
def stepTail : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, [x] => [2 * x + p + p]
  | p, x :: y :: v => (2 * x + p + y) :: stepTail x (y :: v)

/-- One update. The first entry reads its right neighbor twice. -/
def stepVec : List ℕ → List ℕ
  | [] => []
  | [x] => [4 * x]
  | x :: y :: v => (2 * x + y + y) :: stepTail x (y :: v)

/-- `t` updates. The test on the sum has equal branches; it only makes the kernel evaluate the
entries at each time. -/
def iterVec : ℕ → List ℕ → List ℕ
  | 0, v => v
  | t + 1, v => bif Nat.beq v.sum 0 then iterVec t (stepVec v) else iterVec t (stepVec v)

/-- `|a - b|` by truncated subtraction. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- The matrix entry `a_ij` from the vector. -/
def entry (m : ℕ) (v : List ℕ) (i j : ℕ) : ℕ :=
  v.getD (natDist i j) 0 + v.getD (min (i + j + 1) (2 * m - (i + j + 1))) 0

/-- `∑ j < n, f j`. -/
def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun j s => s + f j) n

/-- The deviation of row `i`, with `d = 4 ^ l`. -/
def rowDev (m d : ℕ) (v : List ℕ) (i : ℕ) : ℕ := sumTo m fun j => natDist (m * entry m v i j) d

/-- All rows `i < N` pass at the time with `d = 4 ^ l`. -/
def rowsPass (m d : ℕ) (v : List ℕ) (N : ℕ) : Bool :=
  Nat.rec true (fun i b => b && Nat.ble (2 * rowDev m d v i) (m * d)) N

/-- Row `0` fails at time `t`, and all rows pass at time `t + 1`. -/
def crossingCert (m t : ℕ) : Bool :=
  (fun v => Nat.blt (m * 4 ^ t) (2 * rowDev m (4 ^ t) v 0) &&
    rowsPass m (4 ^ (t + 1)) (stepVec v) m) (iterVec t (1 :: List.replicate m 0))

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem natDist_eq (a b : ℕ) : natDist a b = ((a : ℤ) - b).natAbs := by unfold natDist; omega

theorem length_stepTail (p : ℕ) (v : List ℕ) : (stepTail p v).length = v.length := by
  induction v generalizing p with
  | nil => rfl
  | cons x v ih => cases v with
    | nil => rfl
    | cons y v => simp only [stepTail, List.length_cons, ih]

/-- The entry to the left of position `i`, where `p` precedes the list. -/
def leftOf (p : ℕ) (v : List ℕ) (i : ℕ) : ℕ := (p :: v).getD i 0

theorem getD_stepTail (p : ℕ) (v : List ℕ) {i : ℕ} (hi : i < v.length) :
    (stepTail p v).getD i 0 = 2 * v.getD i 0 + leftOf p v i +
      (if i + 1 < v.length then v.getD (i + 1) 0 else leftOf p v i) := by
  induction v generalizing p i with
  | nil => simp at hi
  | cons x v ih => cases v with
    | nil =>
      obtain rfl : i = 0 := by simpa using hi
      simp [stepTail, leftOf]
    | cons y v => cases i with
      | zero => simp [stepTail, leftOf]
      | succ i =>
        have h := ih (p := x) (i := i) (by simpa using hi)
        simp only [stepTail, List.getD_cons_succ, h, leftOf, List.length_cons,
          Nat.add_lt_add_iff_right]

/-- The list holds the first `m + 1` coefficients at time `l`. -/
def Holds (m l : ℕ) (v : List ℕ) : Prop :=
  v.length = m + 1 ∧ ∀ i ≤ m, v.getD i 0 = coef m l i

theorem holds_init {m : ℕ} (hm : 0 < m) : Holds m 0 (1 :: List.replicate m 0) := by
  refine ⟨by simp, fun i hi => ?_⟩
  cases i with
  | zero => simp [coef]
  | succ i =>
    have h : ¬ (2 * m : ℤ) ∣ ((i + 1 : ℕ) : ℤ) := fun h => by
      have := Int.le_of_dvd (by omega) h
      omega
    rw [coef, ite_eq_right h, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

theorem Holds.step {m l : ℕ} (hm : 0 < m) {v : List ℕ} (h : Holds m l v) :
    Holds m (l + 1) (stepVec v) := by
  obtain ⟨hlen, hv⟩ := h
  match v, hlen, hv with
  | [_], hlen, _ => simp at hlen; omega
  | x :: y :: v, hlen, hv =>
    refine ⟨by simpa [stepVec, length_stepTail] using hlen, fun i hi => ?_⟩
    have hlen' : v.length + 1 = m := by simpa using hlen
    cases i with
    | zero =>
      have h0 := hv 0 (by omega)
      have h1 := hv 1 (by omega)
      have h2 := coef_neg m l 1
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      simp only [stepVec, List.getD_cons_zero, coef]
      push_cast at h0 h1 ⊢
      rw [h2, h0, h1]
    | succ i =>
      have h0 := hv i (by omega)
      have h1 := hv (i + 1) hi
      have hg := getD_stepTail x (y :: v) (i := i) (by simp; omega)
      simp only [leftOf, List.length_cons] at hg
      simp only [stepVec, List.getD_cons_succ, coef] at hg h1 ⊢
      rw [hg, h0, h1]
      push_cast
      rw [show (i : ℤ) + 1 - 1 = i by ring]
      split_ifs with h3
      · have h2 := hv (i + 2) (by omega)
        simp only [List.getD_cons_succ] at h2
        rw [h2]
        push_cast
        rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]
      · have h4 : (m : ℤ) = i + 1 := by omega
        have h5 := coef_period m l (-(i : ℤ))
        rw [coef_neg, show -(i : ℤ) + 2 * m = i + 1 + 1 by rw [h4]; ring] at h5
        rw [h5]

theorem Holds.iter {m : ℕ} (hm : 0 < m) (t : ℕ) {l : ℕ} {v : List ℕ} (h : Holds m l v) :
    Holds m (l + t) (iterVec t v) := by
  induction t generalizing l v with
  | zero => exact h
  | succ t ih =>
    rw [iterVec, Bool.cond_self, show l + (t + 1) = l + 1 + t by ring]
    exact ih (h.step hm)

theorem Holds.entry_eq {n l : ℕ} {v : List ℕ} (h : Holds (n + 1) l v) {i j : ℕ} (hi : i ≤ n)
    (hj : j ≤ n) : entry (n + 1) v i j = stored n l i j := by
  have h1 : coef (n + 1) l (natDist i j : ℕ) = coef (n + 1) l (i - j) := by
    rw [natDist_eq, Int.natCast_natAbs]
    rcases abs_choice ((i : ℤ) - j) with e | e <;> rw [e]
    exact coef_neg _ _ _
  have h2 : coef (n + 1) l (min (i + j + 1) (2 * (n + 1) - (i + j + 1)) : ℕ) =
      coef (n + 1) l (i + j + 1) := by
    rcases le_total (i + j + 1) (2 * (n + 1) - (i + j + 1)) with e | e
    · rw [min_eq_left e]; push_cast; rfl
    · rw [min_eq_right e, ← coef_neg, ← coef_period]
      congr 1
      push_cast [show i + j + 1 ≤ 2 * (n + 1) by omega]
      ring
  rw [entry, h.2 _ (by rw [natDist_eq]; omega), h.2 _ (by omega), h1, h2,
    stored_eq_folded l hi hj, folded]

theorem Holds.rowDev_eq {n l : ℕ} {v : List ℕ} (h : Holds (n + 1) l v) {i : ℕ} (hi : i ≤ n) :
    rowDev (n + 1) (4 ^ l) v i = deviation n l i := by
  rw [rowDev, sumTo_eq, deviation]
  refine sum_congr rfl fun j hj => ?_
  rw [h.entry_eq hi (by have := mem_range.1 hj; omega), natDist_eq]
  push_cast
  rfl

theorem rowsPass_spec {m d N i : ℕ} {v : List ℕ} (h : rowsPass m d v N = true) (hi : i < N) :
    2 * rowDev m d v i ≤ m * d := by
  induction N with
  | zero => omega
  | succ N ih =>
    have h' : rowsPass m d v N = true ∧ Nat.ble (2 * rowDev m d v N) (m * d) = true :=
      (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h'.1 hi
    · exact Nat.le_of_ble_eq_true h'.2

/-- A successful evaluation gives the first crossing. The earlier times fail because the worst
distance does not increase. -/
theorem firstCrossing_of_cert {k t : ℕ} (h : crossingCert (k + 2) t = true) :
    FirstCrossing (k + 1) (t + 1) := by
  have hv : Holds (k + 1 + 1) t (iterVec t (1 :: List.replicate (k + 2) 0)) := by
    simpa using (holds_init (m := k + 2) (by omega)).iter (by omega) t
  have hw := hv.step (by omega)
  simp only [crossingCert, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  rw [show k + 2 = k + 1 + 1 from rfl, hv.rowDev_eq (Nat.zero_le _)] at h1'
  have hfail : ¬ Passed (k + 1) t := by
    intro hp
    have := (Nat.mul_le_mul_left 2 (le_sup (f := deviation (k + 1) t)
      (mem_range.2 (Nat.succ_pos (k + 1))))).trans hp
    omega
  have hpass : Passed (k + 1) (t + 1) := by
    obtain ⟨i, hi, he⟩ := exists_mem_eq_sup (range (k + 1 + 1)) (by simp)
      (deviation (k + 1) (t + 1))
    rw [Passed, he, ← hw.rowDev_eq (by have := mem_range.1 hi; omega)]
    exact rowsPass_spec h2 (mem_range.1 hi)
  refine ⟨hpass, fun s hs hp => hfail ?_⟩
  rw [passed_iff_mixTime_le] at hp ⊢
  omega

/-- **The table of `paper/interval.tex`**: the first crossings for `n = 1, 2, 4, 8, 16, 32`. -/
theorem crossing_values :
    FirstCrossing 1 1 ∧ FirstCrossing 2 3 ∧ FirstCrossing 4 9 ∧ FirstCrossing 8 31 ∧
      FirstCrossing 16 110 ∧ FirstCrossing 32 413 :=
  ⟨firstCrossing_of_cert (by decide +kernel), firstCrossing_of_cert (by decide +kernel),
    firstCrossing_of_cert (by decide +kernel), firstCrossing_of_cert (by decide +kernel),
    firstCrossing_of_cert (by decide +kernel), firstCrossing_of_cert (by decide +kernel)⟩

/-- The same values as mixing times. The index is `k = n - 1`. -/
theorem mixTime_values :
    segFamily.mixTime 0 (1 / 4) = 1 ∧ segFamily.mixTime 1 (1 / 4) = 3 ∧
      segFamily.mixTime 3 (1 / 4) = 9 ∧ segFamily.mixTime 7 (1 / 4) = 31 ∧
      segFamily.mixTime 15 (1 / 4) = 110 ∧ segFamily.mixTime 31 (1 / 4) = 413 := by
  simpa only [← firstCrossing_iff] using crossing_values

end ReflectedFiber.SmallChecks
