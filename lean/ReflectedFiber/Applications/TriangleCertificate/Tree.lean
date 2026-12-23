module

public import ReflectedFiber.Applications.TriangleCertificate.Average
public import ReflectedFiber.Applications.TriangleCertificate.Digits
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD

/-!
# Correctness of the recursion

* `node_eq`: the middle digit is the bilinear form at the center.
* `cell_near`: `absSum (cellValue c x y)` is the sum over the `1024` points of a block of side `32`.
* `visit_near`: the recursion returns the sum of the absolute values over the block, with error at
  most `2^(-43)` per point. The error does not depend on the number of visited blocks.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

noncomputable section

/-! ### Sizes -/

theorem RNear.abs_le {a : ℤ} {x : ℝ} (h : RNear 4096 a x) (hx : |x| ≤ 1) :
    |a| ≤ 2 ^ 64 + 4096 := by
  have h1 : |(a : ℝ) / 2 ^ 64| ≤ 1 + ((4096 : ℕ) : ℝ) / 2 ^ 64 := by
    have := abs_add_le ((a : ℝ) / 2 ^ 64 - x) x
    rw [sub_add_cancel] at this
    unfold RNear at h
    linarith
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)] at h1
  have h2 : ((|a| : ℤ) : ℝ) ≤ ((2 ^ 64 + 4096 : ℤ) : ℝ) := by
    push_cast
    refine h1.trans (le_of_eq ?_)
    norm_num
  exact_mod_cast h2

theorem lin_mul_le {c : ℤ} {k : ℕ} {X Y : ℕ → ℤ} (hc : ∀ i < 9, ∀ j < 9, |coef c k i j| ≤ 2 ^ 64 +
    4096)
    (hX : ∀ i < 9, |X i| ≤ 2 ^ 64 + 4096) (hY : ∀ i < 9, |Y i| ≤ 2 ^ 64 + 4096) :
    ∀ i < 9, ∀ j < 9, |lin c k X i * Y j| ≤ 2 ^ 196 := by
  intro i hi j hj
  have h1 : |lin c k X i| ≤ 9 * ((2 ^ 64 + 4096) * (2 ^ 64 + 4096)) := by
    rw [lin_eq]
    calc _ ≤ ∑ j ∈ range 9, |coef c k i j * X j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range 9, ((2 ^ 64 + 4096) * (2 ^ 64 + 4096) : ℤ) := sum_le_sum fun j hj => by
          rw [mem_range] at hj
          rw [abs_mul]
          exact mul_le_mul (hc i hi j hj) (hX j hj) (abs_nonneg _) (by norm_num)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  rw [abs_mul]
  exact (mul_le_mul h1 (hY j hj) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem node_eq {c : ℤ} {k : ℕ} {x y : Pt}
    (hc : ∀ i < 9, ∀ j < 9, |coef c k i j| ≤ 2 ^ 64 + 4096)
    (hX : ∀ i < 9, |feat x i| ≤ 2 ^ 64 + 4096) (hY : ∀ i < 9, |feat y i| ≤ 2 ^ 64 + 4096) :
    (middle (nodeU c k x) (nodeV y) : ℤ) = bilinear c k (feat x) (feat y) + 2 ^ 200 :=
  middle_eq (lin_mul_le hc hX hY)

/-! ### Blocks of side 32 -/

theorem pack_eq (W : ℤ) (l : List ℤ) : pack W l = ∑ a ∈ range l.length, l.getD a 0 * W ^ a := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    rw [List.length_cons, sum_range_succ', add_comm]
    change x + W * pack W l = _
    rw [ih, mul_sum]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
    congr 1
    exact sum_congr rfl fun a _ => by ring

/-- The phases of the points of a block of side `32` relative to the center. -/
def offsetPt (a : ℕ) : Pt := (phases 5 Pt.one).getD a Pt.one

theorem offsetPack_eq (W : ℤ) (i : ℕ) :
    offsetPack W i = ∑ a ∈ range 32, feat (offsetPt a) i * W ^ a := by
  have hl : ((phases 5 Pt.one).map fun x => feat x i).length = 32 := by
    rw [List.length_map, length_phases]
    rfl
  rw [offsetPack, pack_eq, hl]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  have h1 : a < (phases 5 Pt.one).length := by rw [length_phases]; exact ha
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact ha), List.getElem_map, offsetPt,
    List.getD_eq_getElem _ _ h1]

theorem offsetPt_near {a : ℕ} (ha : a < 32) : Near 55 (offsetPt a) (phase (offset 5 a)) := by
  have h := phases_near (k := 5) (n := 0) (m := 0) (by norm_num) (by norm_num)
    (by rw [phase_zero]; exact Near.one) (a := a) (by omega)
  refine (congrArg (Near 55 _) (congrArg phase ?_)).mp (h.mono (by norm_num))
  exact zero_add _

/-- The features of the point number `a` in a segment with center `x`. -/
def pointFeat (x : Pt) (a i : ℕ) : ℤ :=
  if i ≤ 4 then ((power x i).mul (power (offsetPt a) i)).re
  else ((power x (i - 4)).mul (power (offsetPt a) (i - 4))).im

theorem pointFeat_near {n : ℕ} (hn : n ≤ 900) {x : Pt} {m : ℤ} (h : Near n x (phase m)) {a : ℕ}
    (ha : a < 32) {i : ℕ} (hi : i < 9) :
    RNear 4096 (pointFeat x a i) (featR (phase (m + offset 5 a)) i) := by
  have key : ∀ j ≤ 4, Near 4096 ((power x j).mul (power (offsetPt a) j))
      (phase (m + offset 5 a) ^ j) := fun j hj => by
    rw [phase_add, mul_pow]
    exact ((power_near (by omega) (norm_phase _) h hj).mul
      (power_near (by norm_num) (norm_phase _) (offsetPt_near ha) hj)
      (norm_pow_phase (norm_phase _) _) (norm_pow_phase (norm_phase _) _)
      (mul_small (by omega) (by norm_num))).mono (by omega)
  rw [pointFeat, featR]
  split
  · exact (key _ ‹_›).re
  · exact (key _ (by omega)).im

theorem abs_part_le {n : ℕ} (hn : n ≤ 900) {x : Pt} {z : ℂ} (hz : ‖z‖ = 1) (h : Near n x z) {j : ℕ}
    (hj : j ≤ 4) : |(power x j).re| ≤ 2 ^ 64 + 4096 ∧ |(power x j).im| ≤ 2 ^ 64 + 4096 := by
  have := (power_near (by omega) hz h hj).mono (m := 4096) (by omega)
  have hp := norm_pow_phase hz j
  exact ⟨this.re.abs_le ((Complex.abs_re_le_norm _).trans hp.le),
    this.im.abs_le ((Complex.abs_im_le_norm _).trans hp.le)⟩

theorem abs_mul_add_mul_le {a b c d : ℤ} (ha : |a| ≤ 2 ^ 64 + 4096) (hb : |b| ≤ 2 ^ 64 + 4096)
    (hc : |c| ≤ 2 ^ 64 + 4096) (hd : |d| ≤ 2 ^ 64 + 4096) :
    |a * b + c * d| ≤ 2 ^ 130 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hc hd (abs_nonneg _) (by norm_num)
  refine (add_le_add h1 h2).trans (by norm_num)

theorem segment_eq {w : ℕ} (hw : 132 ≤ w) {n : ℕ} (hn : n ≤ 900) {x : Pt} {z : ℂ} (hz : ‖z‖ = 1)
    (h : Near n x z) {i : ℕ} (hi : i < 9) :
    segment (2 ^ w) x i = ∑ a ∈ range 32, pointFeat x a i * ((2 ^ w : ℕ) : ℤ) ^ a := by
  have hx := fun j (hj : j ≤ 4) => abs_part_le hn hz h hj
  have ho := fun a (ha : a < 32) j (hj : j ≤ 4) =>
    abs_part_le (by norm_num) (norm_phase _) (offsetPt_near ha) hj
  have hre : ∀ j, 1 ≤ j → j ≤ 4 → digitDiv (2 ^ w) (Int.sub
      (Int.mul (feat x j) (offsetPack (Int.ofNat (2 ^ w)) j))
      (Int.mul (feat x (j + 4)) (offsetPack (Int.ofNat (2 ^ w)) (j + 4)))) =
      ∑ a ∈ range 32, ((power x j).mul (power (offsetPt a) j)).re * ((2 ^ w : ℕ) : ℤ) ^ a := by
    intro j h1 h4
    refine digitDiv_eq hw (f := fun a => (power x j).re * (power (offsetPt a) j).re -
      (power x j).im * (power (offsetPt a) j).im) ?_ fun a ha => ?_
    · rw [offsetPack_eq, offsetPack_eq]
      simp only [feat_le _ h4, feat_gt _ (by omega : 4 < j + 4), Nat.add_sub_cancel]
      change (power x j).re * _ - (power x j).im * _ = _
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by
        change _ = _ * (Int.ofNat (2 ^ w)) ^ a
        ring
    · have := abs_mul_add_mul_le (hx j h4).1 (ho a ha j h4).1
        (by rw [abs_neg]; exact (hx j h4).2 : |-(power x j).im| ≤ _) (ho a ha j h4).2
      rwa [neg_mul, ← sub_eq_add_neg] at this
  have him : ∀ j, 1 ≤ j → j ≤ 4 → digitDiv (2 ^ w) (Int.add
      (Int.mul (feat x j) (offsetPack (Int.ofNat (2 ^ w)) (j + 4)))
      (Int.mul (feat x (j + 4)) (offsetPack (Int.ofNat (2 ^ w)) j))) =
      ∑ a ∈ range 32, ((power x j).mul (power (offsetPt a) j)).im * ((2 ^ w : ℕ) : ℤ) ^ a := by
    intro j h1 h4
    refine digitDiv_eq hw (f := fun a => (power x j).re * (power (offsetPt a) j).im +
      (power x j).im * (power (offsetPt a) j).re) ?_ fun a ha => ?_
    · rw [offsetPack_eq, offsetPack_eq]
      simp only [feat_le _ h4, feat_gt _ (by omega : 4 < j + 4), Nat.add_sub_cancel]
      change (power x j).re * _ + (power x j).im * _ = _
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by
        change _ = _ * (Int.ofNat (2 ^ w)) ^ a
        ring
    · exact abs_mul_add_mul_le (hx j h4).1 (ho a ha j h4).2 (hx j h4).2 (ho a ha j h4).1
  rcases i with _ | j
  · have h1 : segment (2 ^ w) x 0 = ((digits (2 ^ w) 32 fun _ => 18446744073709551616 : ℕ) : ℤ) :=
        by
      rw [← mul_ones (two_le_pow (by omega))]
      rfl
    have h2 : ∀ a, pointFeat x a 0 = 18446744073709551616 := fun a => rfl
    rw [h1, digits]
    simp only [h2]
    push_cast
    rfl
  · by_cases h4 : j + 1 ≤ 4
    · simp only [segment, ble_true h4, pointFeat, h4, ite_true]
      exact hre (j + 1) (by omega) h4
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 3 + 1 := ⟨j - 4, by omega⟩
      simp only [segment, ble_false (not_le.1 h4), pointFeat, h4, ite_false]
      exact him (l + 1) (by omega) (by omega)

/-- The value at the point `(a, b)` of a block. -/
def pointValue (c : ℤ) (x y : Pt) (a b : ℕ) : ℤ := bilinear c 0 (pointFeat x a) (pointFeat y b)

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (n m : ℕ) (f : ℕ → M) :
    ∑ p ∈ range (n * m), f p = ∑ b ∈ range m, ∑ a ∈ range n, f (n * b + a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem dot_map (l : List ℕ) (f g : ℕ → ℤ) :
    dot (l.map f) (l.map g) = (l.map fun i => f i * g i).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

theorem cellValue_eq (c : ℤ) {n : ℕ} (hn : n ≤ 900) {x y : Pt} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ =
    1)
    (hx : Near n x z) (hy : Near n y w) : cellValue c x y =
      ∑ p ∈ range 1024, pointValue c x y (p % 32) (p / 32) * (baseX : ℤ) ^ p := by
  have hX : ∀ i < 9, segment baseX x i = ∑ a ∈ range 32, pointFeat x a i * (baseX : ℤ) ^ a :=
    fun i hi => segment_eq (w := 208) (by norm_num) hn hz hx hi
  have hY : ∀ i < 9, segment baseY y i = ∑ b ∈ range 32, pointFeat y b i * (baseX : ℤ) ^ (32 * b) :=
      by
    intro i hi
    have e : baseY = 2 ^ (208 * 32) := by
      change baseX ^ 32 = _
      rw [baseX_eq, ← pow_mul]
    rw [e, segment_eq (by norm_num) hn hw hy hi]
    refine sum_congr rfl fun b _ => ?_
    rw [baseX_eq, pow_mul, pow_mul]
    push_cast
    rfl
  have h1 : cellValue c x y = ∑ i ∈ range 9, lin c 0 (segment baseX x) i * segment baseY y i := by
    rw [cellValue, dot_map]
    simp only [sum_range_succ, sum_range_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  have h2 : ∀ i, lin c 0 (segment baseX x) i =
      ∑ a ∈ range 32, lin c 0 (pointFeat x a) i * (baseX : ℤ) ^ a := by
    intro i
    simp only [lin_eq, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [hX j (mem_range.1 hj), mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, show 1024 = 32 * 32 from rfl, sum_range_mul]
  calc _ = ∑ i ∈ range 9, ∑ b ∈ range 32, ∑ a ∈ range 32,
        lin c 0 (pointFeat x a) i * pointFeat y b i * (baseX : ℤ) ^ (32 * b + a) := by
        refine sum_congr rfl fun i hi => ?_
        rw [h2, hY i (mem_range.1 hi), sum_mul_sum, sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [pow_add]; ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a ha => ?_
        have h3 : (32 * b + a) % 32 = a := by have := mem_range.1 ha; omega
        have h4 : (32 * b + a) / 32 = b := by have := mem_range.1 ha; omega
        rw [h3, h4, pointValue, bilinear, sum_mul]

/-- The hypotheses on the multiplier. -/
structure Admissible (c : ℤ) (t : ℝ) : Prop where
  near : RNear 4 c (multiplier t)
  le : multiplier t ≤ 1 / 4

theorem Admissible.coef_le {c : ℤ} {t : ℝ} (h : Admissible c t) {k : ℕ} (hk : k ≤ 13) :
    ∀ i < 9, ∀ j < 9, |coef c k i j| ≤ 2 ^ 64 + 4096 := fun _ hi _ hj =>
  (coef_near h.near (multiplier_pos t).le h.le hk hi hj).abs_le
    (abs_coefR (multiplier_pos t).le h.le _ _ _)

theorem pointValue_near {c : ℤ} {t : ℝ} (hc : Admissible c t) {n : ℕ} (hn : n ≤ 900) {x y : Pt}
    {m m' : ℤ} (hx : Near n x (phase m)) (hy : Near n y (phase m')) {a b : ℕ} (ha : a < 32)
    (hb : b < 32) :
    |(pointValue c x y a b : ℝ) / 2 ^ 192 -
      wave (multiplier t) (m + offset 5 a) (m' + offset 5 b)| ≤ 1 / 2 ^ 43 :=
  bilinear_near hc.near (multiplier_pos t).le hc.le (by norm_num) (norm_phase _) (norm_phase _)
    (fun _ hi => pointFeat_near hn hx ha hi) fun _ hi => pointFeat_near hn hy hb hi

theorem abs_wave_le {t : ℝ} (ht : multiplier t ≤ 1 / 4) (m n : ℤ) :
    |wave (multiplier t) m n| ≤ 6 / 5 := by
  rw [← truncated_grid, truncated]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp => ?_).trans sum_frequencies)
  rw [abs_mul, exp_form, abs_of_pos (pow_pos (multiplier_pos t) _)]
  have h1 : multiplier t ^ (form p).toNat ≤ (1 / 4) ^ (form p).toNat :=
    pow_le_pow_left₀ (multiplier_pos t).le ht _
  have h2 : (1 : ℝ) ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
    have h3 : (1 : ℤ) ≤ |p.1| + |p.2| := by
      have := (mem_retained.1 hp).1
      rw [Positive] at this
      have h4 := le_abs_self p.1
      have h5 := le_abs_self p.2
      have h6 := abs_nonneg p.1
      have h7 := abs_nonneg p.2
      omega
    exact_mod_cast h3
  calc _ ≤ (1 / 4 : ℝ) ^ (form p).toNat * 1 :=
        mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ ≤ (1 / 4 : ℝ) ^ (form p).toNat * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) := by gcongr
    _ = _ := mul_comm _ _

/-- The leaves of side `32`: all points are evaluated. -/
theorem cell_near {c : ℤ} {t : ℝ} (hc : Admissible c t) {n : ℕ} (hn : n ≤ 900) {x y : Pt}
    {m m' : ℤ} (hx : Near n x (phase m)) (hy : Near n y (phase m')) :
    |(absSum (cellValue c x y) : ℝ) / 2 ^ 192 - blockSum (multiplier t) 5 m m'| ≤
      4 ^ 5 * (1 / 2 ^ 43) := by
  have hnear := fun a (ha : a < 32) b (hb : b < 32) => pointValue_near hc hn hx hy ha hb
  have hsmall : ∀ a < 32, ∀ b < 32, |pointValue c x y a b| < 2 ^ 194 := by
    intro a ha b hb
    have h1 := hnear a ha b hb
    have h2 := abs_wave_le hc.le (m + offset 5 a) (m' + offset 5 b)
    have h3 := abs_add_le ((pointValue c x y a b : ℝ) / 2 ^ 192 -
      wave (multiplier t) (m + offset 5 a) (m' + offset 5 b))
      (wave (multiplier t) (m + offset 5 a) (m' + offset 5 b))
    rw [sub_add_cancel, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)] at h3
    have h4 : |(pointValue c x y a b : ℝ)| / 2 ^ 192 < 4 := by
      refine h3.trans_lt ((add_le_add h1 h2).trans_lt ?_)
      norm_num
    rw [div_lt_iff₀ (by positivity)] at h4
    have h5 : ((|pointValue c x y a b| : ℤ) : ℝ) < ((2 ^ 194 : ℤ) : ℝ) := by
      push_cast
      refine h4.trans_eq ?_
      norm_num
    exact_mod_cast h5
  have h1 : absSum (cellValue c x y) =
      ∑ b ∈ range 32, ∑ a ∈ range 32, (pointValue c x y a b).natAbs := by
    rw [absSum_eq (cellValue_eq c hn (norm_phase _) (norm_phase _) hx hy) fun p hp =>
      hsmall _ (Nat.mod_lt _ (by norm_num)) _ (by omega), show 1024 = 32 * 32 from rfl,
          sum_range_mul]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a ha => ?_
    have h3 : (32 * b + a) % 32 = a := by have := mem_range.1 ha; omega
    have h4 : (32 * b + a) / 32 = b := by have := mem_range.1 ha; omega
    rw [h3, h4]
  have h2 : (absSum (cellValue c x y) : ℝ) / 2 ^ 192 - blockSum (multiplier t) 5 m m' =
      ∑ a ∈ range 32, ∑ b ∈ range 32, (|(pointValue c x y a b : ℝ) / 2 ^ 192| -
        |wave (multiplier t) (m + offset 5 a) (m' + offset 5 b)|) := by
    rw [h1, sum_comm, blockSum]
    simp only [Nat.cast_sum, sum_div, sum_sub_distrib]
    refine congrArg₂ _ (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_) rfl
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192), Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  calc _ ≤ ∑ _a ∈ range 32, ∑ _b ∈ range 32, (1 / 2 ^ 43 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_))
        exact (abs_abs_sub_abs_le _ _).trans (hnear a (mem_range.1 ha) b (mem_range.1 hb))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num

/-! ### The recursion -/

/-- A node that passes the test. -/
theorem node_near {c : ℤ} {t : ℝ} (hc : Admissible c t) {n : ℕ} (hn : n ≤ 900) {k : ℕ} (hk : k ≤ 13)
    {x y : Pt} {m m' : ℤ} (hx : Near n x (phase m)) (hy : Near n y (phase m')) {v : ℕ}
    (hv : (v : ℤ) = |(middle (nodeU c k x) (nodeV y) : ℤ) - 2 ^ 200|) (hlarge : threshold k < v) :
    |((v * 4 ^ k : ℕ) : ℝ) / 2 ^ 192 - blockSum (multiplier t) k m m'| ≤ 4 ^ k * (1 / 2 ^ 43) := by
  have fx : ∀ i < 9, RNear 4096 (feat x i) (featR (phase m) i) := fun i hi =>
    (feat_near (by omega) (norm_phase _) hx hi).mono (by omega)
  have fy : ∀ i < 9, RNear 4096 (feat y i) (featR (phase m') i) := fun i hi =>
    (feat_near (by omega) (norm_phase _) hy hi).mono (by omega)
  rw [node_eq (hc.coef_le hk) (fun i hi => (fx i hi).abs_le (abs_featR (norm_phase _) _))
    fun i hi => (fy i hi).abs_le (abs_featR (norm_phase _) _), add_sub_cancel_right] at hv
  have h1 := bilinear_near hc.near (multiplier_pos t).le hc.le hk (norm_phase m)
      (norm_phase m') fx fy
  set A := averageR (multiplier t) k (phase m) (phase m')
  have hv' : (v : ℝ) / 2 ^ 192 = |(bilinear c k (feat x) (feat y) : ℝ) / 2 ^ 192| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192), ← Int.cast_abs, ← hv,
      Int.cast_natCast]
  have h2 : |(v : ℝ) / 2 ^ 192 - (|A|)| ≤ 1 / 2 ^ 43 := by
    rw [hv']
    exact (abs_abs_sub_abs_le _ _).trans h1
  have h3 : 8 * ((2 : ℝ) ^ k / 2 ^ 16) < (v : ℝ) / 2 ^ 192 := by
    have h4 : 2 ^ 179 * 2 ^ k < v := hlarge
    have h5 : (2 : ℝ) ^ 179 * 2 ^ k < v := by exact_mod_cast h4
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_eq_of_lt ?_ h5
    ring
  have h6 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h7 : 754 / 100 * ((2 : ℝ) ^ k / 2 ^ 16) < |A| := by
    have := (abs_le.1 h2).2
    linarith
  rw [block_of_large hc.le h7]
  have e : ((v * 4 ^ k : ℕ) : ℝ) / 2 ^ 192 - 4 ^ k * |A| = 4 ^ k * ((v : ℝ) / 2 ^ 192 - |A|) := by
    push_cast
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)]
  gcongr

/-- One step of the recursion. -/
theorem step_near {c : ℤ} {t : ℝ} (hc : Admissible c t) {n : ℕ} (hn : n ≤ 900) {k : ℕ} (hk : k ≤ 13)
    {x y : Pt} {m m' : ℤ} (hx : Near n x (phase m)) (hy : Near n y (phase m')) {r : ℕ}
    (hr : |(r : ℝ) / 2 ^ 192 - blockSum (multiplier t) k m m'| ≤ 4 ^ k * (1 / 2 ^ 43)) :
    |((match Nat.blt (Nat.add (Nat.pow 2 200) (threshold k)) (middle (nodeU c k x) (nodeV y)) with
      | true => Nat.mul (Nat.sub (middle (nodeU c k x) (nodeV y)) (Nat.pow 2 200)) (Nat.pow 4 k)
      | false =>
        match Nat.blt (middle (nodeU c k x) (nodeV y)) (Nat.sub (Nat.pow 2 200) (threshold k)) with
        | true => Nat.mul (Nat.sub (Nat.pow 2 200) (middle (nodeU c k x) (nodeV y))) (Nat.pow 4 k)
        | false => r : ℕ) : ℝ) / 2 ^ 192 - blockSum (multiplier t) k m m'| ≤
      4 ^ k * (1 / 2 ^ 43) := by
  have key : ∀ v : ℕ, (v : ℤ) = |(middle (nodeU c k x) (nodeV y) : ℤ) - (Nat.pow 2 200 : ℕ)| →
      threshold k < v → |((v * 4 ^ k : ℕ) : ℝ) / 2 ^ 192 - blockSum (multiplier t) k m m'| ≤
        4 ^ k * (1 / 2 ^ 43) := fun v hv => by
    refine node_near hc hn hk hx hy (hv.trans ?_)
    have : ((Nat.pow 2 200 : ℕ) : ℤ) = 2 ^ 200 := Nat.cast_pow 2 200
    rw [this]
  generalize Nat.pow 2 200 = P at key ⊢
  generalize middle (nodeU c k x) (nodeV y) = z at key ⊢
  generalize threshold k = T at key ⊢
  split
  · rename_i h
    have h' : P + T < z := Nat.le_of_ble_eq_true h
    exact key (z - P) (by rw [abs_of_nonneg] <;> omega) (by omega)
  · split
    · rename_i h
      have h' : z < P - T := Nat.le_of_ble_eq_true h
      exact key (P - z) (by rw [abs_of_nonpos] <;> omega) (by omega)
    · exact hr

theorem visit_near {c : ℤ} {t : ℝ} (hc : Admissible c t) {j : ℕ} (hj : j ≤ 8) {n : ℕ}
    (hn : n + 11 * j ≤ 900) {x y : Pt} {m m' : ℤ} (hx : Near n x (phase m))
    (hy : Near n y (phase m')) :
    |(visit c j x y : ℝ) / 2 ^ 192 - blockSum (multiplier t) (j + 5) m m'| ≤
      4 ^ (j + 5) * (1 / 2 ^ 43) := by
  induction j generalizing n x y m m' with
  | zero => exact step_near hc hn (by norm_num) hx hy (cell_near hc hn hx hy)
  | succ j ih =>
    refine step_near hc (by omega) (k := j + 6) (by omega) hx hy ?_
    have l : ∀ {x : Pt} {m : ℤ}, Near n x (phase m) →
        Near (n + 11) (x.mul (rot (j + 5)).conj) (phase (m - 2 ^ (j + 5))) := fun h =>
      child_left (by omega) (by omega) h
    have r : ∀ {x : Pt} {m : ℤ}, Near n x (phase m) →
        Near (n + 11) (x.mul (rot (j + 5))) (phase (m + 2 ^ (j + 5))) := fun h =>
      child_right (by omega) (by omega) h
    have h1 := abs_le.1 (ih (by omega) (by omega) (l hx) (l hy))
    have h2 := abs_le.1 (ih (by omega) (by omega) (l hx) (r hy))
    have h3 := abs_le.1 (ih (by omega) (by omega) (r hx) (l hy))
    have h4 := abs_le.1 (ih (by omega) (by omega) (r hx) (r hy))
    rw [blockSum_succ, pow_succ (4 : ℝ)]
    have e : ∀ a b c d : ℕ, ((Nat.add (Nat.add a b) (Nat.add c d) : ℕ) : ℝ) / 2 ^ 192 =
        (a : ℝ) / 2 ^ 192 + b / 2 ^ 192 + (c / 2 ^ 192 + d / 2 ^ 192) := fun a b c d => by
      change ((a + b + (c + d) : ℕ) : ℝ) / 2 ^ 192 = _
      push_cast
      ring
    rw [e, abs_le]
    constructor <;> linarith

/-- The center of the block number `a` of side `2^12`. -/
def center (a : ℕ) : ℤ := (2 * a + 1 : ℕ) * 2 ^ 12

theorem block_near {c : ℤ} {t : ℝ} (hc : Admissible c t) {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    |(block c a b : ℝ) / 2 ^ 192 - blockSum (multiplier t) 12 (center a) (center b)| ≤
      4 ^ 12 * (1 / 2 ^ 43) :=
  visit_near hc (j := 7) (n := 341) (by norm_num) (by norm_num)
    ((pow_near (by norm_num) (by omega)).mono (by omega))
    ((pow_near (by norm_num) (by omega)).mono (by omega))

end

end ReflectedFiber.TriangleCertificate
