module

public import ReflectedFiber.Applications.TriangleCertificate.Tree
public import ReflectedFiber.Applications.TriangleCertificate.Jobs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The grid as a union of 256 blocks

* `grid_eq`: every grid point lies in exactly one of the `16 × 16` blocks of side `2^12`.
* `sum_jobs`: by the exchange of the coordinates and the reflection it is enough to evaluate the
  `72` blocks in `jobs`. The weights are the sizes of the orbits.
* `weighted_near`: the error of a weighted sum of blocks.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

noncomputable section

/-- The grid is the disjoint union of the blocks. -/
theorem grid_eq (f : ℤ → ℤ → ℝ) :
    ∑ i ∈ range (2 ^ 16), ∑ j ∈ range (2 ^ 16), f (2 * i + 1) (2 * j + 1) =
      ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ i ∈ range (2 ^ 12), ∑ j ∈ range (2 ^ 12),
        f (center a + offset 12 i) (center b + offset 12 j) := by
  have h : ∀ a i : ℕ, (2 * ((2 ^ 12 * a + i : ℕ) : ℤ) + 1) = center a + offset 12 i := fun a i => by
    simp only [center, offset]
    push_cast
    ring
  rw [show 2 ^ 16 = 2 ^ 12 * 16 by norm_num, sum_range_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := range 16)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_mul]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by rw [h, h]

theorem entryR_symm (q : ℝ) (i j : ℕ) : entryR q i j = entryR q j i := by
  have e1 : ∀ a b : ℕ, a * a + b * b = b * b + a * a := fun a b => add_comm _ _
  by_cases hi : i ≤ 4 <;> by_cases hj : j ≤ 4 <;>
    simp only [entryR, hi, hj, ite_true, ite_false, e1 i j, e1 (i - 4) (j - 4), mul_comm i j,
      mul_comm (i - 4) (j - 4)]

theorem wave_symm (q : ℝ) (m n : ℤ) : wave q m n = wave q n m := by
  have h : ∀ x y, wave q x y =
      ∑ i ∈ range 9, ∑ j ∈ range 9, entryR q i j * (featR (phase x) j * featR (phase y) i) := by
    intro x y
    simp only [wave, averageR, coefR, dampR, range_zero, prod_empty, mul_one, sum_mul, mul_assoc]
  rw [h, h, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [entryR_symm]; ring

theorem phase_period (m : ℤ) : phase (2 ^ 17 + m) = phase m := by
  have : phase (2 ^ 17) = 1 := by
    have h : phase (2 ^ 17) = phase (((4 : ℕ) : ℤ) * 2 ^ 15) := by norm_num
    rw [h, phase_mul, phase_two_pow_fifteen, Complex.I_pow_four]
  rw [phase_add, this, one_mul]

theorem wave_reflect (t : ℝ) (m n : ℤ) :
    wave (multiplier t) (2 ^ 17 + -m) (2 ^ 17 + -n) = wave (multiplier t) m n := by
  have h : wave (multiplier t) (2 ^ 17 + -m) (2 ^ 17 + -n) = wave (multiplier t) (-m) (-n) := by
    rw [wave, phase_period, phase_period]
    rfl
  rw [h, ← truncated_grid, ← truncated_grid, truncated, truncated]
  refine sum_congr rfl fun p _ => congrArg _ ?_
  rw [← Real.cos_neg]
  congr 1
  push_cast
  ring

theorem blockSum_symm (q : ℝ) (k : ℕ) (m n : ℤ) : blockSum q k m n = blockSum q k n m := by
  rw [blockSum, sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [wave_symm]

theorem offset_reflect {k a : ℕ} (ha : a < 2 ^ k) : offset k (2 ^ k - 1 - a) = -offset k a := by
  have : ((2 ^ k - 1 - a : ℕ) : ℤ) = 2 ^ k - 1 - a := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast
    ring
  rw [offset, offset, this]
  ring

theorem blockSum_reflect (t : ℝ) (k : ℕ) (m n : ℤ) :
    blockSum (multiplier t) k (2 ^ 17 + -m) (2 ^ 17 + -n) = blockSum (multiplier t) k m n := by
  rw [blockSum, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun b hb => ?_
  rw [offset_reflect (mem_range.1 ha), offset_reflect (mem_range.1 hb), add_assoc, add_assoc,
    ← neg_add, ← neg_add, wave_reflect]

theorem center_reflect {a : ℕ} (ha : a < 16) : center (15 - a) = 2 ^ 17 + -center a := by
  simp only [center]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

/-! ### Orbits -/

/-- All lists together. -/
def allJobs : List (ℕ × ℕ × ℕ) := (List.range 10).flatMap jobs

/-- The representative of the orbit of a block. -/
def representative (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 + p.2 ≤ 15 then (min p.1 p.2, max p.1 p.2)
  else (min (15 - p.1) (15 - p.2), max (15 - p.1) (15 - p.2))

theorem jobs_table :
    (range 16 ×ˢ range 16).image representative = (allJobs.map Prod.snd).toFinset ∧
    (allJobs.map Prod.snd).Nodup ∧
    ∀ x ∈ allJobs, ((range 16 ×ˢ range 16).filter fun p => representative p = x.2).card = x.1 := by
  decide +kernel

theorem sum_jobs {g : ℕ → ℕ → ℝ} (h1 : ∀ a b, g a b = g b a)
    (h2 : ∀ a < 16, ∀ b < 16, g (15 - a) (15 - b) = g a b) :
    ∑ a ∈ range 16, ∑ b ∈ range 16, g a b =
      (allJobs.map fun x => (x.1 : ℝ) * g x.2.1 x.2.2).sum := by
  have h3 : ∀ a b, g (min a b) (max a b) = g a b := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, h1]
  have h4 : ∀ p ∈ range 16 ×ˢ range 16,
      g p.1 p.2 = (fun r : ℕ × ℕ => g r.1 r.2) (representative p) := by
    intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    simp only [representative]
    split
    · exact (h3 _ _).symm
    · exact ((h3 _ _).trans (h2 _ hp.1 _ hp.2)).symm
  obtain ⟨t1, t2, t3⟩ := jobs_table
  rw [← sum_product', sum_congr rfl h4,
    sum_comp (fun r : ℕ × ℕ => g r.1 r.2) representative, t1, List.sum_toFinset _ t2, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  simp only [Function.comp_apply, nsmul_eq_mul]
  rw [t3 x hx]

theorem weighted_near {c : ℤ} {t : ℝ} (hc : Admissible c t) (l : List (ℕ × ℕ × ℕ))
    (hl : ∀ x ∈ l, x.2.1 < 16 ∧ x.2.2 < 16) :
    |(weighted c l : ℝ) / 2 ^ 192 - (l.map fun x => (x.1 : ℝ) *
      blockSum (multiplier t) 12 (center x.2.1) (center x.2.2)).sum| ≤
      (((l.map Prod.fst).sum : ℕ) : ℝ) * (4 ^ 12 * (1 / 2 ^ 43)) := by
  induction l with
  | nil => simp [weighted]
  | cons x l ih =>
    obtain ⟨w, a, b⟩ := x
    have h1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h2 := hl (w, a, b) List.mem_cons_self
    have h3 := block_near hc h2.1 h2.2
    simp only [List.map_cons, List.sum_cons] at h1 ⊢
    set B := blockSum (multiplier t) 12 (center a) (center b)
    set s := (l.map fun x => (x.1 : ℝ) *
      blockSum (multiplier t) 12 (center x.2.1) (center x.2.2)).sum
    have e : ((weighted c ((w, a, b) :: l) : ℕ) : ℝ) / 2 ^ 192 - (w * B + s) =
        w * ((block c a b : ℝ) / 2 ^ 192 - B) + ((weighted c l : ℝ) / 2 ^ 192 - s) := by
      change ((w * block c a b + weighted c l : ℕ) : ℝ) / 2 ^ 192 - _ = _
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
    push_cast at h1 ⊢
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg w)) h1

theorem weighted_append (c : ℤ) (l l' : List (ℕ × ℕ × ℕ)) :
    weighted c (l ++ l') = weighted c l + weighted c l' := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons x l ih =>
    obtain ⟨w, a, b⟩ := x
    change w * block c a b + weighted c (l ++ l') = w * block c a b + weighted c l + weighted c l'
    rw [ih, add_assoc]

theorem weighted_flatMap (c : ℤ) (l : List ℕ) :
    weighted c (l.flatMap jobs) = (l.map fun k => weighted c (jobs k)).sum := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.flatMap_cons, weighted_append, ih, List.map_cons, List.sum_cons]

/-- The sum of all blocks. -/
theorem total_near {c : ℤ} {t : ℝ} (hc : Admissible c t) :
    |(weighted c allJobs : ℝ) / 2 ^ 192 - ∑ a ∈ range 16, ∑ b ∈ range 16,
      blockSum (multiplier t) 12 (center a) (center b)| ≤ 4 ^ 16 * (1 / 2 ^ 43) := by
  rw [sum_jobs (g := fun a b => blockSum (multiplier t) 12 (center a) (center b))
    (fun a b => blockSum_symm _ _ _ _) fun a ha b hb => by
      simp only [center_reflect ha, center_reflect hb, blockSum_reflect]]
  have h1 : ∀ x ∈ allJobs, x.2.1 < 16 ∧ x.2.2 < 16 := by decide +kernel
  have h2 : (allJobs.map Prod.fst).sum = 256 := by decide +kernel
  refine (weighted_near hc allJobs h1).trans (le_of_eq ?_)
  rw [h2]
  norm_num

end

end ReflectedFiber.TriangleCertificate
