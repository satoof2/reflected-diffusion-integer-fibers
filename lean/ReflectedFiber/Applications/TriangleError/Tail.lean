module

public import ReflectedFiber.Applications.TriangleFold.Heat
public import ReflectedFiber.Applications.TriangleCertificate.Average
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The Fourier tail

`paper/triangle.tex`, paragraph "Tail".

* `sum_symmetric`: the 30 retained frequencies of the certificate, their negatives and zero are the
  frequencies with `Q ≤ 16`. The half plane of `TriangleFold.Half` is a different one, hence the
  comparison goes through the sum over all frequencies.
* `box_gap`: the excluded frequencies with `max(|h|, |l|) ≤ 4` have `Q ≥ 19`.
* `shell_form`: `Q ≥ 3 a² / 4` on the shell of radius `a`.
* `abs_series_sub_truncated`: the tail is at most `tailBound`, the expression of the paper.
* `tailBound_lt`: `tailBound < 2.49 * 10^(-10)`.
-/

@[expose] public section

open Finset
open ReflectedFiber.TriangleCertificate (form retained truncated multiplier multiplier_pos exp_form)
open ReflectedFiber.TriangleFold (Index Half P)

namespace ReflectedFiber.TriangleError

noncomputable section

theorem form_eq (k : Index) : ((form k : ℤ) : ℝ) = TriangleFold.Q k.1 k.2 := by
  simp only [form, TriangleFold.Q]; push_cast; ring

/-- One term of the torus series. -/
def term (t : ℝ) (p : P) (k : Index) : ℝ :=
  Real.exp (-2 * Real.pi ^ 2 * t * form k) * Real.cos (2 * Real.pi * (k.1 * p.1 + k.2 * p.2))

/-- The series of the appendix, over one of each pair of opposite nonzero frequencies. -/
def series (t : ℝ) (p : P) : ℝ := ∑' k : Half, term t p k

theorem abs_term_le (t : ℝ) (p : P) (k : Index) : |term t p k| ≤ TriangleFold.mult t k := by
  rw [term, abs_mul, abs_of_pos (Real.exp_pos _), form_eq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem summable_term {t : ℝ} (ht : 0 < t) (p : P) : Summable (term t p) :=
  (TriangleFold.summable_mult ht).of_norm_bounded (abs_term_le t p)

theorem tsum_term {t : ℝ} (ht : 0 < t) (p : P) : ∑' k, term t p k = 1 + 2 * series t p := by
  have h := TriangleFold.tsum_eq_half ht p
  simpa only [series, term, form_eq] using h

theorem term_neg (t : ℝ) (p : P) (k : Index) : term t p (-k) = term t p k := by
  have h1 : form (-k) = form k := by simp only [form, Prod.fst_neg, Prod.snd_neg]; ring
  rw [term, term, h1]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  rw [show 2 * Real.pi * (-(k.1 : ℝ) * p.1 + -(k.2 : ℝ) * p.2) =
    -(2 * Real.pi * (k.1 * p.1 + k.2 * p.2)) by ring, Real.cos_neg]

/-- The box of radius four. -/
def smallBox : Finset Index := Icc (-4) 4 ×ˢ Icc (-4) 4

/-- The frequencies with `Q ≤ 16`. -/
def low : Finset Index := smallBox.filter fun k => form k ≤ 16

theorem mem_smallBox {k : Index} : k ∈ smallBox ↔ max k.1.natAbs k.2.natAbs ≤ 4 := by
  rw [smallBox, mem_product, mem_Icc, mem_Icc]
  omega

theorem mem_low {k : Index} : k ∈ low ↔ form k ≤ 16 := by
  rw [low, mem_filter, and_iff_right_iff_imp]
  intro h
  rw [form] at h
  have h1 : k.1 ^ 2 < 5 ^ 2 := by nlinarith [sq_nonneg (k.1 + 2 * k.2)]
  have h2 : k.2 ^ 2 < 5 ^ 2 := by nlinarith [sq_nonneg (2 * k.1 + k.2)]
  have h3 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 (by norm_num))
  have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq h2 (by norm_num))
  rw [mem_smallBox]
  omega

theorem low_eq : low = insert 0 (retained ∪ retained.image fun k => -k) := by decide +kernel

theorem sum_symmetric (t : ℝ) (p : P) : ∑ k ∈ low, term t p k = 1 + 2 * truncated t p.1 p.2 := by
  have h0 : (0 : Index) ∉ retained ∪ retained.image fun k => -k := by decide +kernel
  have hd : Disjoint retained (retained.image fun k => -k) := by decide +kernel
  have h1 : term t p 0 = 1 := by simp [term, form]
  rw [low_eq, sum_insert h0, sum_union hd, sum_image fun _ _ _ _ h => neg_injective h, h1]
  simp only [term_neg]
  rw [truncated, two_mul]
  rfl

/-- The bound of the excluded terms when the multiplier is at most `1/4`. -/
def tailTerm (k : Index) : ℝ := if form k ≤ 16 then 0 else (1 / 4) ^ (form k).toNat

theorem tailTerm_nonneg (k : Index) : 0 ≤ tailTerm k := by
  unfold tailTerm; split_ifs <;> positivity

theorem box_gap : ∀ k ∈ smallBox, form k ≤ 16 ∨ 19 ≤ form k := by decide +kernel

/-- The excluded frequencies inside the box. -/
theorem sum_smallBox : ∑ k ∈ smallBox, tailTerm k ≤ 80 * (1 / 4) ^ 19 := by
  have h0 : tailTerm 0 = 0 := by simp [tailTerm, form]
  have hc : (smallBox.erase 0).card = 80 := by decide +kernel
  rw [← sum_erase _ h0]
  refine (sum_le_card_nsmul _ _ ((1 / 4) ^ 19) fun k hk => ?_).trans_eq ?_
  · rcases box_gap k (mem_of_mem_erase hk) with h | h
    · rw [tailTerm, ite_eq_left h]; positivity
    · rw [tailTerm, ite_eq_right (by omega)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · rw [hc, nsmul_eq_mul]; norm_num

/-- The frequencies with `max(|h|, |l|) = a`. -/
def shell (a : ℕ) : Finset Index :=
  (Icc (-a : ℤ) a ×ˢ Icc (-a : ℤ) a) \ (Icc (-a + 1 : ℤ) (a - 1) ×ˢ Icc (-a + 1 : ℤ) (a - 1))

theorem mem_shell {a : ℕ} {k : Index} : k ∈ shell a ↔ max k.1.natAbs k.2.natAbs = a := by
  rw [shell, mem_sdiff, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc, mem_Icc]
  omega

theorem card_shell {a : ℕ} (ha : 0 < a) : (shell a).card = 8 * a := by
  have h : Icc (-a + 1 : ℤ) (a - 1) ×ˢ Icc (-a + 1 : ℤ) (a - 1) ⊆ Icc (-a : ℤ) a ×ˢ Icc (-a : ℤ) a :=
    product_subset_product (Icc_subset_Icc (by omega) (by omega))
      (Icc_subset_Icc (by omega) (by omega))
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [shell, card_sdiff_of_subset h, card_product, card_product, Int.card_Icc, Int.card_Icc,
    show (((b + 1 : ℕ) : ℤ) + 1 - -((b + 1 : ℕ) : ℤ)).toNat = 2 * b + 3 by omega,
    show (((b + 1 : ℕ) : ℤ) - 1 + 1 - (-((b + 1 : ℕ) : ℤ) + 1)).toNat = 2 * b + 1 by omega]
  refine Nat.sub_eq_of_eq_add ?_
  ring

theorem shell_form {a : ℕ} {k : Index} (hk : k ∈ shell a) :
    3 * (a : ℤ) ^ 2 ≤ 4 * form k := by
  rw [mem_shell] at hk
  have h : k.1 ^ 2 = (a : ℤ) ^ 2 ∨ k.2 ^ 2 = (a : ℤ) ^ 2 := by
    rcases (by omega : k.1 = a ∨ k.1 = -a ∨ k.2 = a ∨ k.2 = -a) with h | h | h | h
    · exact .inl (by rw [h])
    · exact .inl (by rw [h, neg_sq])
    · exact .inr (by rw [h])
    · exact .inr (by rw [h, neg_sq])
  rw [form]
  rcases h with h | h
  · nlinarith [sq_nonneg (k.1 + 2 * k.2)]
  · nlinarith [sq_nonneg (2 * k.1 + k.2)]

/-- The shell of radius `a ≥ 5` has `8 a` points, that is `4 a` pairs. -/
theorem sum_shell {a : ℕ} (ha : 5 ≤ a) :
    ∑ k ∈ shell a, tailTerm k ≤ 8 * a * (1 / 4 : ℝ) ^ (3 * (a : ℝ) ^ 2 / 4) := by
  refine (sum_le_card_nsmul _ _ ((1 / 4 : ℝ) ^ (3 * (a : ℝ) ^ 2 / 4)) fun k hk => ?_).trans_eq ?_
  · have h := shell_form hk
    have h1 : (5 : ℤ) ≤ a := by exact_mod_cast ha
    have h2 : 16 < form k := by nlinarith
    rw [tailTerm, ite_eq_right (by omega), ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    have h3 : (((form k).toNat : ℤ) : ℝ) = form k := by rw [Int.toNat_of_nonneg (by omega)]
    rw [Int.cast_natCast] at h3
    have h4 : 3 * (a : ℝ) ^ 2 ≤ 4 * form k := by exact_mod_cast h
    rw [h3]
    linarith
  · rw [card_shell (by omega), nsmul_eq_mul]; push_cast; ring

/-- Successive shell bounds have ratio below `1/1000`. -/
theorem shell_geometric (b : ℕ) :
    8 * ((b + 5 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (3 * ((b + 5 : ℕ) : ℝ) ^ 2 / 4) ≤
      40 * (1 / 4 : ℝ) ^ (75 / 4 : ℝ) * (1 / 1000) ^ b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have e : (1 / 4 : ℝ) ^ (3 * ((b + 1 + 5 : ℕ) : ℝ) ^ 2 / 4) =
        (1 / 4 : ℝ) ^ (3 * ((b + 5 : ℕ) : ℝ) ^ 2 / 4) *
          (1 / 4 : ℝ) ^ (3 * (2 * (b : ℝ) + 11) / 4) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have h1 : (1 / 4 : ℝ) ^ (3 * (2 * (b : ℝ) + 11) / 4) ≤ 1 / 65536 := by
      refine (Real.rpow_le_rpow_of_exponent_ge (z := (8 : ℕ)) (by norm_num) (by norm_num) ?_).trans_eq ?_
      · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      · rw [Real.rpow_natCast]; norm_num
    rw [e, pow_succ (1 / 1000 : ℝ) b]
    have hx : 0 < (1 / 4 : ℝ) ^ (3 * ((b + 5 : ℕ) : ℝ) ^ 2 / 4) := Real.rpow_pos_of_pos (by norm_num) _
    have hy : 0 < (1 / 4 : ℝ) ^ (3 * (2 * (b : ℝ) + 11) / 4) := Real.rpow_pos_of_pos (by norm_num) _
    generalize (1 / 4 : ℝ) ^ (3 * ((b + 5 : ℕ) : ℝ) ^ 2 / 4) = x at *
    generalize (1 / 4 : ℝ) ^ (3 * (2 * (b : ℝ) + 11) / 4) = y at *
    have h2 : 8 * ((b + 1 + 5 : ℕ) : ℝ) * y ≤ 8 * ((b + 5 : ℕ) : ℝ) * (1 / 1000) := by
      push_cast
      nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    calc 8 * ((b + 1 + 5 : ℕ) : ℝ) * (x * y) = 8 * ((b + 1 + 5 : ℕ) : ℝ) * y * x := by ring
      _ ≤ 8 * ((b + 5 : ℕ) : ℝ) * (1 / 1000) * x := mul_le_mul_of_nonneg_right h2 hx.le
      _ = 8 * ((b + 5 : ℕ) : ℝ) * x * (1 / 1000) := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by norm_num)

/-- The bound of the tail in the paper: 40 pairs inside the box and the geometric series of the
shells. -/
def tailBound : ℝ := 40 * (1 / 4) ^ 19 + 20 * (1 / 4 : ℝ) ^ (75 / 4 : ℝ) * (1000 / 999)

theorem sum_tailTerm (s : Finset Index) : ∑ k ∈ s, tailTerm k ≤ 2 * tailBound := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ s, max k.1.natAbs k.2.natAbs ≤ N :=
    ⟨s.sup fun k => max k.1.natAbs k.2.natAbs, fun k hk => le_sup (f := fun k : Index =>
      max k.1.natAbs k.2.natAbs) hk⟩
  have hs : s ⊆ smallBox ∪ (range (N + 1)).biUnion fun b => shell (b + 5) := by
    intro k hk
    rw [mem_union, mem_biUnion, mem_smallBox]
    by_cases h : max k.1.natAbs k.2.natAbs ≤ 4
    · exact .inl h
    · have := hN k hk
      exact .inr ⟨max k.1.natAbs k.2.natAbs - 5, mem_range.2 (by omega), mem_shell.2 (by omega)⟩
  have hd : Disjoint smallBox ((range (N + 1)).biUnion fun b => shell (b + 5)) := by
    rw [disjoint_left]
    intro k h1 h2
    rw [mem_biUnion] at h2
    obtain ⟨b, -, h3⟩ := h2
    rw [mem_smallBox] at h1
    rw [mem_shell] at h3
    omega
  have hp : ((range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun b => shell (b + 5) := by
    intro b _ c _ hbc
    refine disjoint_left.2 fun k h1 h2 => hbc ?_
    rw [mem_shell] at h1 h2
    omega
  have hg : ∑ b ∈ range (N + 1), (1 / 1000 : ℝ) ^ b ≤ 1000 / 999 := by
    have h := (summable_geometric_of_lt_one (r := (1 / 1000 : ℝ)) (by norm_num)
      (by norm_num)).sum_le_tsum (range (N + 1)) fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    exact h.trans_eq (by norm_num)
  have hx : 0 < (1 / 4 : ℝ) ^ (75 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  calc ∑ k ∈ s, tailTerm k
      ≤ ∑ k ∈ smallBox, tailTerm k +
        ∑ b ∈ range (N + 1), ∑ k ∈ shell (b + 5), tailTerm k := by
        rw [← sum_biUnion hp, ← sum_union hd]
        exact sum_le_sum_of_subset_of_nonneg hs fun k _ _ => tailTerm_nonneg k
    _ ≤ 80 * (1 / 4) ^ 19 +
        ∑ b ∈ range (N + 1), 40 * (1 / 4 : ℝ) ^ (75 / 4 : ℝ) * (1 / 1000) ^ b :=
        add_le_add sum_smallBox (sum_le_sum fun b _ =>
          (sum_shell (by omega)).trans (shell_geometric b))
    _ ≤ 2 * tailBound := by
        rw [← mul_sum, tailBound]
        nlinarith [mul_le_mul_of_nonneg_left hg hx.le]

/-- **The Fourier tail**, uniformly in the point. -/
theorem abs_series_sub_truncated {t : ℝ} (ht : 0 < t) (hq : multiplier t ≤ 1 / 4) (p : P) :
    |series t p - truncated t p.1 p.2| ≤ tailBound := by
  let r : Index → ℝ := fun k => if k ∈ low then 0 else term t p k
  have hr (k : Index) : |r k| ≤ tailTerm k := by
    by_cases h : k ∈ low
    · simp only [r, ite_eq_left h, abs_zero]; exact tailTerm_nonneg k
    · simp only [r, ite_eq_right h, tailTerm, ite_eq_right (mem_low.not.1 h)]
      rw [term, abs_mul, exp_form, abs_of_pos (pow_pos (multiplier_pos t) _)]
      exact (mul_le_of_le_one_right (pow_pos (multiplier_pos t) _).le (Real.abs_cos_le_one _)).trans
        (pow_le_pow_left₀ (multiplier_pos t).le hq _)
  have hs := summable_term ht p
  have hsr : Summable r := hs.norm.of_norm_bounded fun k => by
    simp only [r]; split_ifs <;> simp
  have hsplit : ∑' k, term t p k = ∑ k ∈ low, term t p k + ∑' k, r k := by
    have h1 : HasSum (fun k => if k ∈ low then term t p k else 0) (∑ k ∈ low, term t p k) := by
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional Index) (s := low)
        (f := fun k => if k ∈ low then term t p k else 0) fun k hk => ite_eq_right hk
      rwa [sum_congr rfl fun k hk => ite_eq_left hk] at this
    rw [← (h1.add hsr.hasSum).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [r]; split_ifs <;> simp
  have hb : |∑' k, r k| ≤ 2 * tailBound := by
    refine (norm_tsum_le_tsum_norm hsr.norm).trans (hsr.norm.tsum_le_of_sum_le fun s => ?_)
    exact (sum_le_sum fun k _ => hr k).trans (sum_tailTerm s)
  rw [tsum_term ht, sum_symmetric] at hsplit
  have h2 : 2 * (series t p - truncated t p.1 p.2) = ∑' k, r k := by linarith
  rw [← h2, abs_mul, abs_two] at hb
  linarith

theorem tailBound_lt : tailBound < 249 / 10 ^ 12 := by
  have h : (1 / 4 : ℝ) ^ (75 / 4 : ℝ) ≤ 5145 / 10 ^ 15 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (75 / 4 * ((2 : ℕ) : ℝ)) = ((75 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [tailBound]
  norm_num at h ⊢
  linarith

end

end ReflectedFiber.TriangleError
