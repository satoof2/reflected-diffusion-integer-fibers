import ReflectedFiber.Applications.Clocks.Test
import ReflectedFiber.Applications.UniformOrder

/-!
# Changing the target measure

`paper/interval.tex`, "Changing the target measure". The states, the graph and the proposal are those
of the interval `x + y = n`. The target has masses proportional to `2 ^ (-j)`: decreases are
accepted, increases are accepted with probability `1 / 2` (`geo_eq_metropolis`).

* Lost hypothesis: the uniform target. The stationary law is `geoLaw`, and total variation and the
  mixing time are taken with respect to it (`tvTo`, `worstTo`, `mixTo`).
* Unchanged: the fiber, its graph, its width `n`, one proposal per unit of time.
* Failing conclusion: `mix (1 / 4) ≥ c D ^ 2`. In fact `n ≤ mix (1 / 4) ≤ 32 n` (`geo_order`).

The coupling of the paper with common increments is used through its two consequences: the updates
`down` and `up` preserve the order, and `alive n t i` is the probability that the upper chain started
from `i` has not reached zero at time `t`.
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open ReflectedFiber.Test (segData segRhs segState segFiber exists_segState mem_seg)
open SingleFiber

/-! ### Distances to an arbitrary target -/

section Law

variable {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) (μ : S.State → ℝ)
  (Q : Matrix S.State S.State ℝ)

/-- Total variation distance of `Q ^ t (z, ·)` and the law `μ`. -/
def tvTo (t : ℕ) (z : S.State) : ℝ := 1 / 2 * ∑ w, |(Q ^ t) z w - μ w|

/-- The worst distance over the starting states. -/
def worstTo (t : ℕ) : ℝ := ⨆ z, tvTo S μ Q t z

/-- The first time at which the worst distance to `μ` is at most `ε`. -/
def mixTo (ε : ℝ) : ℕ := sInf {t | worstTo S μ Q t ≤ ε}

/-- For the uniform target these are the quantities of Chapter 7. -/
theorem mixTo_uniform (ε : ℝ) : mixTo S (fun _ => (S.card : ℝ)⁻¹) Q ε = S.mixTime Q ε := rfl

end Law

/-! ### The interval -/

variable {n : ℕ}

/-- The states of the interval. -/
abbrev Seg (n : ℕ) : Type := (segFiber n).State

/-- The position `j` of the state `(j, n - j)`. -/
def pos (z : Seg n) : ℕ := (z.1 0).toNat

@[simp] theorem pos_segState {i : ℕ} (h : i ≤ n) : pos (segState n i h : Seg n) = i := by
  simp [pos, segState]

theorem pos_le (z : Seg n) : pos z ≤ n := by
  obtain ⟨i, hi, rfl⟩ := exists_segState z
  exact (pos_segState hi).trans_le hi

theorem pos_injective : Function.Injective (pos (n := n)) := fun z w h => by
  obtain ⟨i, hi, rfl⟩ := exists_segState z
  obtain ⟨j, hj, rfl⟩ := exists_segState w
  have h' : i = j := (pos_segState hi).symm.trans (h.trans (pos_segState hj))
  subst h'
  rfl

theorem sum_pos_eq (F : ℕ → ℝ) : ∑ z : Seg n, F (pos z) = ∑ i ∈ range (n + 1), F i := by
  refine sum_bij (fun z _ => pos z) (fun z _ => mem_range.2 (Nat.lt_succ_iff.2 (pos_le z)))
    (fun z _ w _ h => pos_injective h) (fun i hi => ?_) fun _ _ => rfl
  exact ⟨segState n i (Nat.lt_succ_iff.1 (mem_range.1 hi)), mem_univ _, pos_segState _⟩

/-- One unit towards zero, rejected at `0`. -/
def down (z : Seg n) : Seg n := segData.step z (-![1, -1])

/-- One unit away from zero, rejected at `n`. -/
def up (z : Seg n) : Seg n := segData.step z ![1, -1]

theorem step_val {m n : ℕ} {D : MoveData m n} {b : Fin m → ℤ} (z : D.fiber b) {g : Fin n → ℤ}
    (h : z.1 + g ∈ D.fiber b) : (D.step z g).1 = z.1 + g := by
  unfold MoveData.step
  rw [dite_eq_left h]

theorem step_rejected {m n : ℕ} {D : MoveData m n} {b : Fin m → ℤ} (z : D.fiber b)
    {g : Fin n → ℤ} (h : z.1 + g ∉ D.fiber b) : D.step z g = z := by
  unfold MoveData.step
  rw [dite_eq_right h]

theorem pos_up (z : Seg n) : pos (up z) = min (pos z + 1) n := by
  obtain ⟨i, hi, rfl⟩ := exists_segState z
  have h := Test.seg_add_mem hi
  rw [pos_segState hi]
  by_cases hlt : i < n
  · refine (congrArg (fun v : Fin 2 → ℤ => (v 0).toNat) (step_val _ (h.2 hlt))).trans ?_
    simp only [segState, Pi.add_apply, cons_val_zero]
    omega
  · refine (congrArg pos (step_rejected _ (mt h.1 hlt))).trans ?_
    exact (pos_segState hi).trans (by omega)

theorem pos_down (z : Seg n) : pos (down z) = pos z - 1 := by
  obtain ⟨i, hi, rfl⟩ := exists_segState z
  have h := Test.seg_sub_mem hi
  rw [show (![-1, 1] : Fin 2 → ℤ) = -![1, -1] by simp] at h
  rw [pos_segState hi]
  by_cases hlt : 0 < i
  · refine (congrArg (fun v : Fin 2 → ℤ => (v 0).toNat) (step_val _ (h.2 hlt))).trans ?_
    simp only [segState, Pi.add_apply, Pi.neg_apply, cons_val_zero]
    omega
  · refine (congrArg pos (step_rejected _ (mt h.1 hlt))).trans ?_
    exact (pos_segState hi).trans (by omega)

/-! ### The walk and its stationary law -/

variable (n) in
/-- Decreases are proposed and accepted with probability `1 / 4`; increases are proposed with
probability `1 / 4` and accepted with probability `1 / 2`. -/
def geo : Matrix (Seg n) (Seg n) ℝ := fun z w =>
  1 / 4 * (if down z = w then 1 else 0) + 1 / 8 * (if up z = w then 1 else 0) +
    5 / 8 * if z = w then 1 else 0

variable (n) in
/-- The total mass `∑ 2 ^ (-j)`. -/
def geoMass : ℝ := ∑ z : Seg n, (1 / 2 : ℝ) ^ pos z

/-- The law proportional to `2 ^ (-j)`. -/
def geoLaw (z : Seg n) : ℝ := (1 / 2 : ℝ) ^ pos z / geoMass n

theorem geoMass_pos : 0 < geoMass n := sum_pos (fun _ _ => by positivity) univ_nonempty

theorem geoLaw_pos (z : Seg n) : 0 < geoLaw z := div_pos (by positivity) geoMass_pos

theorem sum_geoLaw : ∑ z : Seg n, geoLaw z = 1 := by
  simp only [geoLaw, ← sum_div]
  exact div_self geoMass_pos.ne'

theorem P_seg_of_ne {z w : segData.fiber (segRhs n)} (h : z ≠ w) : segData.P (segRhs n) z w =
    1 / 4 * ((if segData.step z ![1, -1] = w then 1 else 0) +
      if segData.step z (-![1, -1]) = w then 1 else 0) := by
  have hm : segData.moves = {![1, -1]} := rfl
  unfold MoveData.P
  rw [ite_eq_right h, zero_add, hm, sum_singleton, MoveData.prob, Test.seg_s]
  by_cases h1 : segData.step z ![1, -1] = w <;>
    by_cases h2 : segData.step z (-![1, -1]) = w <;> simp only [h1, h2, ite_true, ite_false] <;>
    norm_num

/-- The walk is the proposal of the interval walk filtered by `min (1, π w / π z)`. -/
theorem geo_eq_metropolis {z w : Seg n} (h : z ≠ w) :
    geo n z w = (segFiber n).P z w * min 1 (geoLaw w / geoLaw z) := by
  have hr : geoLaw w / geoLaw z = (1 / 2 : ℝ) ^ pos w / (1 / 2 : ℝ) ^ pos z := by
    have := (geoMass_pos (n := n)).ne'
    unfold geoLaw
    field_simp
  have hP : (segFiber n).P z w =
      1 / 4 * ((if up z = w then 1 else 0) + if down z = w then 1 else 0) := P_seg_of_ne h
  rw [hP, geo, ite_eq_right h, hr]
  by_cases hd : down z = w
  · have h1 := pos_down z
    rw [hd] at h1
    have h2 : pos w ≠ pos z := fun e => h (pos_injective e.symm)
    have hu : up z ≠ w := fun e => by
      have := pos_up z
      rw [e] at this
      have := pos_le z
      omega
    have h3 : pos z = pos w + 1 := by omega
    have h4 : (1 / 2 : ℝ) ^ pos w / (1 / 2 : ℝ) ^ pos z = 2 := by
      rw [h3, pow_succ]
      field_simp
    rw [ite_eq_left hd, ite_eq_right hu, h4]
    norm_num
  · by_cases hu : up z = w
    · have h1 := pos_up z
      rw [hu] at h1
      have h2 : pos w ≠ pos z := fun e => h (pos_injective e.symm)
      have h3 : pos w = pos z + 1 := by
        have := pos_le z
        omega
      have h4 : (1 / 2 : ℝ) ^ pos w / (1 / 2 : ℝ) ^ pos z = 1 / 2 := by
        rw [h3, pow_succ]
        field_simp
      rw [ite_eq_right hd, ite_eq_left hu, h4]
      norm_num
    · rw [ite_eq_right hd, ite_eq_right hu]
      norm_num

theorem geo_mulVec (f : Seg n → ℝ) (z : Seg n) :
    (geo n *ᵥ f) z = 1 / 4 * f (down z) + 1 / 8 * f (up z) + 5 / 8 * f z := by
  simp only [mulVec, dotProduct, geo, add_mul, sum_add_distrib, mul_assoc, ite_mul, one_mul,
    zero_mul, ← mul_sum, sum_ite_eq, mem_univ, ite_true]

theorem sum_geo (z : Seg n) : ∑ w, geo n z w = 1 := by
  have := geo_mulVec (fun _ => 1) z
  simp only [mulVec, dotProduct, mul_one] at this
  rw [this]
  norm_num

/-- Detailed balance. -/
theorem geoLaw_balance (z w : Seg n) : geoLaw z * geo n z w = geoLaw w * geo n w z := by
  by_cases h : z = w
  · rw [h]
  have hz := geoLaw_pos z
  have hw := geoLaw_pos w
  have hc : (segFiber n).P w z = (segFiber n).P z w := segData.P_comm w z
  rw [geo_eq_metropolis h, geo_eq_metropolis (Ne.symm h), hc, mul_left_comm,
    mul_left_comm (geoLaw w), mul_min_of_nonneg _ _ hz.le, mul_min_of_nonneg _ _ hw.le,
    mul_div_cancel₀ _ hz.ne', mul_div_cancel₀ _ hw.ne', mul_one, mul_one, min_comm]

/-- The geometric law is stationary. -/
theorem geoLaw_vecMul : geoLaw ᵥ* geo n = geoLaw := by
  ext w
  simp only [vecMul, dotProduct]
  rw [sum_congr rfl fun z _ => geoLaw_balance z w, ← mul_sum, sum_geo, mul_one]

/-- The drift towards zero: `1 / 8` at interior points, `1 / 4` at `n`. -/
theorem geo_drift (z : Seg n) (h : 0 < pos z) :
    (pos z : ℝ) - (geo n *ᵥ fun w => (pos w : ℝ)) z = if pos z < n then 1 / 8 else 1 / 4 := by
  have h1 : ((pos z - 1 : ℕ) : ℝ) = pos z - 1 := by
    rw [Nat.cast_sub h, Nat.cast_one]
  rw [geo_mulVec, pos_down, pos_up, h1]
  split_ifs with hn
  · rw [min_eq_left hn]
    push_cast
    ring
  · have : pos z = n := le_antisymm (pos_le z) (not_lt.1 hn)
    rw [min_eq_right (by omega), this]
    ring

/-! ### Coalescence -/

/-- The probability that the walk started at `i` has not reached zero by time `t`. -/
def alive (n : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 0 else 1
  | t + 1, i => if i = 0 then 0 else
      1 / 4 * alive n t (i - 1) + 1 / 8 * alive n t (min (i + 1) n) + 5 / 8 * alive n t i

theorem alive_zero (t : ℕ) : alive n t 0 = 0 := by cases t <;> simp [alive]

theorem alive_succ {i : ℕ} (hi : i ≠ 0) (t : ℕ) : alive n (t + 1) i =
    1 / 4 * alive n t (i - 1) + 1 / 8 * alive n t (min (i + 1) n) + 5 / 8 * alive n t i := by
  rw [alive, ite_eq_right hi]

theorem alive_nonneg (t : ℕ) : ∀ i, 0 ≤ alive n t i := by
  induction t with
  | zero => intro i; unfold alive; split_ifs <;> norm_num
  | succ t ih =>
    intro i
    unfold alive
    split_ifs
    · exact le_rfl
    · linarith [ih (i - 1), ih (min (i + 1) n), ih i]

theorem alive_succ_le (t : ℕ) : ∀ i, alive n (t + 1) i ≤ alive n t i := by
  have h1 (i : ℕ) : alive n 0 i ≤ 1 := by unfold alive; split_ifs <;> norm_num
  induction t with
  | zero =>
    intro i
    by_cases hi : i = 0
    · simp [alive, hi]
    · have e : alive n 0 i = 1 := by simp [alive, hi]
      rw [e, alive, ite_eq_right hi]
      linarith [h1 (i - 1), h1 (min (i + 1) n), h1 i]
  | succ t ih =>
    intro i
    by_cases hi : i = 0
    · simp [alive, hi]
    · linarith [alive_succ (n := n) hi (t + 1), alive_succ (n := n) hi t, ih (i - 1),
        ih (min (i + 1) n), ih i]

/-- The expected time before reaching zero, up to `t`, is at most `8 i`: sum the drift. -/
theorem sum_alive_le (t : ℕ) : ∀ i ≤ n, ∑ s ∈ range t, alive n s i ≤ 8 * i := by
  induction t with
  | zero => intro i _; simp
  | succ t ih =>
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [alive_zero]
    · have e (s : ℕ) : alive n (s + 1) i = 1 / 4 * alive n s (i - 1) +
          1 / 8 * alive n s (min (i + 1) n) + 5 / 8 * alive n s i := by
        rw [alive, ite_eq_right h0]
      have e0 : alive n 0 i = 1 := by simp [alive, h0]
      rw [sum_range_succ', e0, sum_congr rfl fun s _ => e s, sum_add_distrib, sum_add_distrib,
        ← mul_sum, ← mul_sum, ← mul_sum]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih (min (i + 1) n) (min_le_right _ _)
      have h3 := ih i hi
      have h4 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h5 : ((min (i + 1) n : ℕ) : ℝ) ≤ i + 1 := by exact_mod_cast min_le_left (i + 1) n
      rw [h4] at h1
      linarith

theorem alive_le {t i : ℕ} (hi : i ≤ n) : (t + 1 : ℝ) * alive n t i ≤ 8 * i := by
  have h : ∑ _s ∈ range (t + 1), alive n t i ≤ ∑ s ∈ range (t + 1), alive n s i :=
    sum_le_sum fun s hs => antitone_nat_of_succ_le (f := fun s => alive n s i)
      (fun s => alive_succ_le s i) (Nat.lt_succ_iff.1 (mem_range.1 hs))
  rw [sum_const, card_range, nsmul_eq_mul] at h
  push_cast at h
  exact h.trans (sum_alive_le (t + 1) i hi)

/-- Two chains with common increments have met once the upper one has reached zero. -/
theorem abs_geo_pow_sub_le {f : Seg n → ℝ} (hf : ∀ z w, |f z - f w| ≤ 1) (t : ℕ) :
    ∀ z w : Seg n, pos z ≤ pos w →
      |((geo n ^ t) *ᵥ f) z - ((geo n ^ t) *ᵥ f) w| ≤ alive n t (pos w) := by
  induction t with
  | zero =>
    intro z w h
    by_cases h0 : pos w = 0
    · have : z = w := pos_injective (by omega)
      simp [this, alive_nonneg]
    · simpa [alive, h0] using hf z w
  | succ t ih =>
    intro z w h
    by_cases h0 : pos w = 0
    · have : z = w := pos_injective (by omega)
      simp [this, alive_nonneg]
    · rw [pow_succ', ← mulVec_mulVec, geo_mulVec, geo_mulVec, alive, ite_eq_right h0]
      have h1 := ih (down z) (down w) (by rw [pos_down, pos_down]; omega)
      have h2 := ih (up z) (up w) (by rw [pos_up, pos_up]; omega)
      have h3 := ih z w h
      rw [pos_down] at h1
      rw [pos_up] at h2
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem sum_geo_pow (t : ℕ) (z : Seg n) : ∑ w, (geo n ^ t) z w = 1 := by
  have h : (geo n ^ t) *ᵥ (fun _ => 1) = fun _ => 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← mulVec_mulVec, ih]
      ext z
      rw [geo_mulVec]
      norm_num
  simpa [mulVec, dotProduct] using congrFun h z

theorem geoLaw_vecMul_pow (t : ℕ) : geoLaw ᵥ* geo n ^ t = geoLaw := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, geoLaw_vecMul]

/-- The difference on an event is a difference of two starting points, averaged over the target. -/
theorem event_sub_eq (A : Finset (Seg n)) (t : ℕ) (z : Seg n) :
    ∑ w ∈ A, ((geo n ^ t) z w - geoLaw w) =
      ∑ z', geoLaw z' * (((geo n ^ t) *ᵥ fun w => if w ∈ A then 1 else 0) z -
        ((geo n ^ t) *ᵥ fun w => if w ∈ A then 1 else 0) z') := by
  have e (u : Seg n) : ((geo n ^ t) *ᵥ fun w => if w ∈ A then (1 : ℝ) else 0) u =
      ∑ w ∈ A, (geo n ^ t) u w := by
    simp [mulVec, dotProduct]
  simp only [e, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_geoLaw, one_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => (congrFun (geoLaw_vecMul_pow t) w).symm

/-- The coupling bound with Markov's inequality. -/
theorem tvTo_geo_le (t : ℕ) (z : Seg n) :
    tvTo (segFiber n) geoLaw (geo n) t z ≤ 8 * n / (t + 1) := by
  have hs : ∑ w, (geo n ^ t) z w = ∑ w : Seg n, geoLaw w := by rw [sum_geo_pow, sum_geoLaw]
  have h1 : tvTo (segFiber n) geoLaw (geo n) t z = FiberMix.TV ((geo n ^ t) z) geoLaw := by
    rw [tvTo, FiberMix.TV]
    ring
  rw [h1, FiberMix.TV_eq_sum_posSet hs, event_sub_eq]
  set A := FiberMix.posSet ((geo n ^ t) z) geoLaw
  have hf (u v : Seg n) :
      |(if u ∈ A then (1 : ℝ) else 0) - if v ∈ A then 1 else 0| ≤ 1 := by
    split_ifs <;> norm_num
  have key (u : Seg n) : alive n t (pos u) ≤ 8 * n / (t + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (alive_le (pos_le u)).trans ?_
    have : (pos u : ℝ) ≤ n := by exact_mod_cast pos_le u
    linarith
  have h2 (z' : Seg n) : ((geo n ^ t) *ᵥ fun w => if w ∈ A then (1 : ℝ) else 0) z -
      ((geo n ^ t) *ᵥ fun w => if w ∈ A then 1 else 0) z' ≤ 8 * n / (t + 1) := by
    rcases le_total (pos z) (pos z') with h | h
    · exact (le_abs_self _).trans ((abs_geo_pow_sub_le hf t z z' h).trans (key z'))
    · refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact (abs_geo_pow_sub_le hf t z' z h).trans (key z)
  calc _ ≤ ∑ z', geoLaw z' * (8 * n / (t + 1)) :=
        sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (h2 z') (geoLaw_pos z').le
    _ = 8 * n / (t + 1) := by rw [← sum_mul, sum_geoLaw, one_mul]

/-! ### The far end has little mass -/

/-- The stationary mass at distance at least `k` from zero is at most `2 ^ (-k)`. -/
theorem geoLaw_tail (k : ℕ) :
    ∑ z : Seg n, (if k ≤ pos z then geoLaw z else 0) ≤ (1 / 2 : ℝ) ^ k := by
  have e (z : Seg n) : (if k ≤ pos z then geoLaw z else 0) =
      (if k ≤ pos z then (1 / 2 : ℝ) ^ pos z else 0) / geoMass n := by
    unfold geoLaw
    split_ifs <;> simp
  rw [sum_congr rfl fun z _ => e z, ← sum_div, div_le_iff₀ geoMass_pos, geoMass,
    sum_pos_eq fun i => if k ≤ i then (1 / 2 : ℝ) ^ i else 0,
    sum_pos_eq fun i => (1 / 2 : ℝ) ^ i, ← sum_filter, mul_sum]
  have h : (range (n + 1)).filter (k ≤ ·) = Ico k (n + 1) := by
    ext i
    simp [and_comm]
  rw [h, sum_Ico_eq_sum_range]
  simp only [pow_add]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun _ _ _ => by positivity

/-- The mass of the upper half tends to zero, so the two ends have no comparable mass. -/
theorem tendsto_upper_half : Filter.Tendsto
    (fun n : ℕ => ∑ z : Seg n, if n / 2 ≤ pos z then geoLaw z else 0) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n / 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  refine squeeze_zero (fun n => sum_nonneg fun z _ => ?_) (fun n => geoLaw_tail (n / 2)) h
  split_ifs
  · exact (geoLaw_pos z).le
  · exact le_rfl

/-- A step changes the position by at most one. -/
theorem geo_pow_eq_zero (t : ℕ) : ∀ z w : Seg n, pos w + t < pos z → (geo n ^ t) z w = 0 := by
  induction t with
  | zero =>
    intro z w h
    rw [pow_zero, Matrix.one_apply, ite_eq_right]
    rintro rfl
    omega
  | succ t ih =>
    intro z w h
    have e : (geo n ^ (t + 1)) z w = (geo n *ᵥ fun u => (geo n ^ t) u w) z := by
      rw [pow_succ', Matrix.mul_apply]
      rfl
    have h1 := pos_down z
    have h2 := pos_up z
    have h3 := pos_le z
    rw [e, geo_mulVec, ih (down z) w (by omega), ih (up z) w (by omega), ih z w (by omega)]
    norm_num

/-- Before time `n` the walk started at `n` is far from the target. -/
theorem half_le_worstTo {t : ℕ} (ht : t < n) :
    1 / 2 ≤ worstTo (segFiber n) geoLaw (geo n) t := by
  let z : Seg n := segState n n le_rfl
  have hz : pos z = n := pos_segState le_rfl
  have hs : ∑ w, (geo n ^ t) z w = ∑ w : Seg n, geoLaw w := by rw [sum_geo_pow, sum_geoLaw]
  have h1 := FiberMix.sum_sub_le_TV hs (univ.filter fun w => n - t ≤ pos w)
  have h2 : ∑ w ∈ univ.filter (fun w : Seg n => n - t ≤ pos w), (geo n ^ t) z w = 1 := by
    rw [← sum_geo_pow t z, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with h
    · rfl
    · exact (geo_pow_eq_zero t z w (by omega)).symm
  have h3 : ∑ w ∈ univ.filter (fun w : Seg n => n - t ≤ pos w), geoLaw w ≤ 1 / 2 := by
    rw [sum_filter]
    refine (geoLaw_tail (n - t)).trans ?_
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ n - t by omega)).trans_eq
      (pow_one _)
  rw [sum_sub_distrib, h2] at h1
  have h4 : FiberMix.TV ((geo n ^ t) z) geoLaw = tvTo (segFiber n) geoLaw (geo n) t z := by
    rw [tvTo, FiberMix.TV]
    ring
  rw [h4] at h1
  have h5 : tvTo (segFiber n) geoLaw (geo n) t z ≤ worstTo (segFiber n) geoLaw (geo n) t :=
    le_ciSup (Set.finite_range _).bddAbove z
  linarith

theorem worstTo_geo_le (n : ℕ) : worstTo (segFiber n) geoLaw (geo n) (32 * n) ≤ 1 / 4 := by
  refine ciSup_le fun z => (tvTo_geo_le (32 * n) z).trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- **The geometric target is reached in order `n` proposals.** -/
theorem geo_order (n : ℕ) : n ≤ mixTo (segFiber n) geoLaw (geo n) (1 / 4) ∧
    mixTo (segFiber n) geoLaw (geo n) (1 / 4) ≤ 32 * n := by
  refine ⟨le_csInf ⟨_, worstTo_geo_le n⟩ fun t ht => ?_, Nat.sInf_le (worstTo_geo_le n)⟩
  by_contra hlt
  have h1 := half_le_worstTo (not_le.1 hlt)
  have h2 : worstTo (segFiber n) geoLaw (geo n) t ≤ 1 / 4 := ht
  linarith

/-- **The lower bound `c D ^ 2` fails for this target**, on the same fibers. -/
theorem no_lower_bound_geo : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    c * ((segFiber n).width : ℝ) ^ 2 ≤ mixTo (segFiber n) geoLaw (geo n) (1 / 4) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (32 / c)
  have hn0 : (0 : ℝ) < n := (div_pos (by norm_num) hc).trans hn
  have h1 := h n (by exact_mod_cast hn0)
  have h2 : (mixTo (segFiber n) geoLaw (geo n) (1 / 4) : ℝ) ≤ 32 * n := by
    exact_mod_cast (geo_order n).2
  rw [Test.segFiber_width] at h1
  rw [div_lt_iff₀ hc] at hn
  nlinarith

end ReflectedFiber.Assumptions
