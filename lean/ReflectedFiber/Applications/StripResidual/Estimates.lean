import ReflectedFiber.Applications.StripResidual.Decompose
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vertical telescoping, trace estimate, and dual energy residual bound (Chapter 52)

Proves the uniform vertical oscillation bound, the left/right trace estimates, the interior
dual error `O(C_k / N)`, the endpoint dual errors `O(C_k η^(3/2))`, and the combined dual norm
upper bound `‖(A - ν_k) u_k‖_- ≤ C_k δ` uniformly for all `m ≤ n` (including `m = 1` and the
paper range `1 ≤ m ≤ n^(3/5)`).
-/

namespace ReflectedFiber.Applications.StripResidual

open Finset
open ReflectedFiber.Applications.StripSpeed

noncomputable section

/-! ### Row mean, vertical oscillation, and finite telescoping -/

/-- Transverse average `v̄_j = h⁻¹ ∑_a v_{a,j}`. -/
def rowMean {m n : ℕ} (v : Box m n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (h m)⁻¹ * ∑ a : Fin (m + 1), v (a, j)

/-- Centered vertical oscillation `w_{a,j} = v_{a,j} - v̄_j`. -/
def vertOsc {m n : ℕ} (v : Box m n → ℝ) (z : Box m n) : ℝ :=
  v z - rowMean v z.2

/-- Row maximum of `|w_{a,j}|`. -/
def maxVertOsc {m n : ℕ} (v : Box m n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty (fun a => |vertOsc v (a, j)|)

/-- Row maximum of `|v_{a,j}|`. -/
def maxRowAbs {m n : ℕ} (v : Box m n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty (fun a => |v (a, j)|)

theorem maxVertOsc_nonneg {m n : ℕ} (v : Box m n → ℝ) (j : Fin (n + 1)) :
    0 ≤ maxVertOsc v j :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun a : Fin (m + 1) => |vertOsc v (a, j)|) (mem_univ 0))

theorem abs_vertOsc_le_maxVertOsc {m n : ℕ} (v : Box m n → ℝ) (a : Fin (m + 1)) (j : Fin (n + 1)) :
    |vertOsc v (a, j)| ≤ maxVertOsc v j :=
  Finset.le_sup' (fun a : Fin (m + 1) => |vertOsc v (a, j)|) (mem_univ a)

theorem maxRowAbs_nonneg {m n : ℕ} (v : Box m n → ℝ) (j : Fin (n + 1)) :
    0 ≤ maxRowAbs v j :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun a : Fin (m + 1) => |v (a, j)|) (mem_univ 0))

theorem abs_val_le_maxRowAbs {m n : ℕ} (v : Box m n → ℝ) (a : Fin (m + 1)) (j : Fin (n + 1)) :
    |v (a, j)| ≤ maxRowAbs v j :=
  Finset.le_sup' (fun a : Fin (m + 1) => |v (a, j)|) (mem_univ a)

/-- Telescoping sum on `Fin (k + 1)` for `a ≤ b`. -/
theorem fin_sub_eq_sum_Ico {k : ℕ} (g : Fin (k + 1) → ℝ) (a b : Fin (k + 1)) (hab : a.val ≤ b.val) :
    g b - g a =
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => a.val ≤ i.val ∧ i.val < b.val),
      (g i.succ - g i.castSucc) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba
    simp only [sub_self]
    symm
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    omega
  | succ d ih =>
    have hb_pos : 0 < b.val := by omega
    let b' : Fin (k + 1) := ⟨b.val - 1, by omega⟩
    let j0 : Fin k := ⟨b.val - 1, by omega⟩
    have hb'_eq : b' = j0.castSucc := Fin.ext rfl
    have hb_eq : b = j0.succ := Fin.ext (by simp [j0]; omega)
    have hfilt : Finset.univ.filter (fun i : Fin k => a.val ≤ i.val ∧ i.val < b.val) =
        insert j0 (Finset.univ.filter (fun i : Fin k => a.val ≤ i.val ∧ i.val < b'.val)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j0, b']
      omega
    have hnotmem : j0 ∉ Finset.univ.filter (fun i : Fin k => a.val ≤ i.val ∧ i.val < b'.val) := by
      simp [j0, b']
    rw [hfilt, sum_insert hnotmem, ← ih b' (by simp [b']; omega) (by simp [b']; omega), hb'_eq, ← hb_eq]
    ring

theorem fin_abs_sub_le_sum_adj {k : ℕ} (g : Fin (k + 1) → ℝ) (a b : Fin (k + 1)) :
    |g a - g b| ≤ ∑ i : Fin k, |g i.succ - g i.castSucc| := by
  rcases le_total a.val b.val with hab | hba
  · rw [abs_sub_comm, fin_sub_eq_sum_Ico g a b hab]
    calc |∑ i ∈ Finset.univ.filter (fun i : Fin k => a.val ≤ i.val ∧ i.val < b.val),
            (g i.succ - g i.castSucc)|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => a.val ≤ i.val ∧ i.val < b.val),
            |g i.succ - g i.castSucc| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, |g i.succ - g i.castSucc| :=
          sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  · rw [fin_sub_eq_sum_Ico g b a hba]
    calc |∑ i ∈ Finset.univ.filter (fun i : Fin k => b.val ≤ i.val ∧ i.val < a.val),
            (g i.succ - g i.castSucc)|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => b.val ≤ i.val ∧ i.val < a.val),
            |g i.succ - g i.castSucc| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, |g i.succ - g i.castSucc| :=
          sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

theorem fin_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using hcs

/-! ### Vertical telescoping and oscillation energy bounds -/

theorem vertOsc_sq_le {m n : ℕ} (v : Box m n → ℝ) (a : Fin (m + 1)) (j : Fin (n + 1)) :
    (vertOsc v (a, j)) ^ 2 ≤
    h m * ∑ i : Fin m, (v (i.succ, j) - v (i.castSucc, j)) ^ 2 := by
  have hh : 0 < h m := h_pos m
  have hrew : vertOsc v (a, j) = (h m)⁻¹ * ∑ a' : Fin (m + 1), (v (a, j) - v (a', j)) := by
    unfold vertOsc rowMean
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    rw [hcard, inv_mul_cancel_left₀ (ne_of_gt hh)]
  have habs : |vertOsc v (a, j)| ≤ ∑ i : Fin m, |v (i.succ, j) - v (i.castSucc, j)| := by
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    calc (h m)⁻¹ * |∑ a' : Fin (m + 1), (v (a, j) - v (a', j))|
        ≤ (h m)⁻¹ * ∑ a' : Fin (m + 1), |v (a, j) - v (a', j)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hh))
      _ ≤ (h m)⁻¹ * ∑ _a' : Fin (m + 1), ∑ i : Fin m, |v (i.succ, j) - v (i.castSucc, j)| :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun a' _ => fin_abs_sub_le_sum_adj (fun x => v (x, j)) a a')
            (inv_nonneg.mpr (le_of_lt hh))
      _ = ∑ i : Fin m, |v (i.succ, j) - v (i.castSucc, j)| := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
          rw [hcard, inv_mul_cancel_left₀ (ne_of_gt hh)]
  have hsq : (vertOsc v (a, j)) ^ 2 ≤ (∑ i : Fin m, |v (i.succ, j) - v (i.castSucc, j)|) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (vertOsc v (a, j))]) habs
  have hcs := fin_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m))
    (fun i => |v (i.succ, j) - v (i.castSucc, j)|)
  simp only [card_univ, Fintype.card_fin, sq_abs] at hcs
  have hmle : (m : ℝ) ≤ h m := by unfold h; linarith
  calc (vertOsc v (a, j)) ^ 2
      ≤ (m : ℝ) * ∑ i : Fin m, (v (i.succ, j) - v (i.castSucc, j)) ^ 2 := hsq.trans hcs
    _ ≤ h m * ∑ i : Fin m, (v (i.succ, j) - v (i.castSucc, j)) ^ 2 :=
        mul_le_mul_of_nonneg_right hmle (sum_nonneg fun _ _ => sq_nonneg _)

theorem maxVertOsc_sq_le {m n : ℕ} (v : Box m n → ℝ) (j : Fin (n + 1)) :
    (maxVertOsc v j) ^ 2 ≤
    h m * ∑ i : Fin m, (v (i.succ, j) - v (i.castSucc, j)) ^ 2 := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : Fin (m + 1) => |vertOsc v (a, j)|)
  rw [maxVertOsc, ha, sq_abs]
  exact vertOsc_sq_le v a j

/-- Vertical energy is controlled by `energy v`. -/
theorem vert_energy_le_energy {m n : ℕ} (v : Box m n → ℝ) :
    (p * N n / h m) * ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 ≤
    energy v := by
  unfold energy
  have hc : 0 ≤ p * N n / h m := by unfold p; have := N_pos n; have := h_pos m; positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 : 0 ≤ ∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Horizontal energy is controlled by `energy v`. -/
theorem horiz_energy_le_energy {m n : ℕ} (v : Box m n → ℝ) :
    (p * N n / h m) * ∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 ≤
    energy v := by
  unfold energy
  have hc : 0 ≤ p * N n / h m := by unfold p; have := N_pos n; have := h_pos m; positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h2 : 0 ≤ ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Vertical oscillation bound: `(1/N) ∑_j (max_a |w_{a,j}|)^2 ≤ 12 η^2 ‖v‖_+^2`. -/
theorem avg_maxVertOsc_sq_le {m n : ℕ} (v : Box m n → ℝ) :
    (N n)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2 ≤
    12 * (eta m n) ^ 2 * plusNormSq v := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  have h1 : (N n)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2 ≤
      (h m / N n) * ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 := by
    calc (N n)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2
        ≤ (N n)⁻¹ * ∑ j : Fin (n + 1), (h m * ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => maxVertOsc_sq_le v j)
            (inv_nonneg.mpr (le_of_lt hN))
      _ = (h m / N n) * ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 := by
          rw [← mul_sum]; ring
  have hfactor : h m / N n = 12 * (eta m n) ^ 2 * (p * N n / h m) := by
    unfold eta p; field_simp [ne_of_gt hh, ne_of_gt hN]
  calc (N n)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2
      ≤ (h m / N n) * ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 := h1
    _ = 12 * (eta m n) ^ 2 *
          ((p * N n / h m) * ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2) := by
        rw [hfactor]; ring
    _ ≤ 12 * (eta m n) ^ 2 * energy v :=
        mul_le_mul_of_nonneg_left (vert_energy_le_energy v) (by positivity)
    _ ≤ 12 * (eta m n) ^ 2 * plusNormSq v :=
        mul_le_mul_of_nonneg_left (energy_le_plusNormSq v) (by positivity)

theorem avg_rowMean_sq_le {m n : ℕ} (v : Box m n → ℝ) :
    (N n)⁻¹ * ∑ j : Fin (n + 1), (rowMean v j) ^ 2 ≤ L2NormSq v := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  have hrow : ∀ j : Fin (n + 1), (rowMean v j) ^ 2 ≤ (h m)⁻¹ * ∑ a : Fin (m + 1), (v (a, j)) ^ 2 := by
    intro j
    unfold rowMean
    have hcs := fin_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 1))) (fun a => v (a, j))
    simp only [card_univ, Fintype.card_fin] at hcs
    have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    rw [hcard] at hcs
    calc ((h m)⁻¹ * ∑ a : Fin (m + 1), v (a, j)) ^ 2
        = ((h m)⁻¹) ^ 2 * (∑ a : Fin (m + 1), v (a, j)) ^ 2 := by ring
      _ ≤ ((h m)⁻¹) ^ 2 * (h m * ∑ a : Fin (m + 1), (v (a, j)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (h m)⁻¹ * ∑ a : Fin (m + 1), (v (a, j)) ^ 2 := by
          field_simp [ne_of_gt hh]
  calc (N n)⁻¹ * ∑ j : Fin (n + 1), (rowMean v j) ^ 2
      ≤ (N n)⁻¹ * ∑ j : Fin (n + 1), ((h m)⁻¹ * ∑ a : Fin (m + 1), (v (a, j)) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hrow j) (inv_nonneg.mpr (le_of_lt hN))
    _ = (h m * N n)⁻¹ * ∑ z : Box m n, v z * v z := by
        rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
        simp_rw [sq]; rw [mul_inv]; ring

/-- RMS bound for row maxima: `(1/N) ∑_j (max_a |v_{a,j}|)^2 ≤ 26 ‖v‖_+^2` for `m ≤ n`. -/
theorem avg_maxRowAbs_sq_le {m n : ℕ} (hmn : m ≤ n) (v : Box m n → ℝ) :
    (N n)⁻¹ * ∑ j : Fin (n + 1), (maxRowAbs v j) ^ 2 ≤ 26 * plusNormSq v := by
  have hN : 0 < N n := N_pos n
  have hpt : ∀ j : Fin (n + 1), (maxRowAbs v j) ^ 2 ≤ 2 * (rowMean v j) ^ 2 + 2 * (maxVertOsc v j) ^ 2 := by
    intro j
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : Fin (m + 1) => |v (a, j)|)
    rw [maxRowAbs, ha, sq_abs]
    have hdecomp : v (a, j) = rowMean v j + vertOsc v (a, j) := by unfold vertOsc; ring
    have hosc : (vertOsc v (a, j)) ^ 2 ≤ (maxVertOsc v j) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (vertOsc v (a, j)), maxVertOsc_nonneg v j])
        (abs_vertOsc_le_maxVertOsc v a j)
    rw [hdecomp]
    nlinarith [sq_nonneg (rowMean v j - vertOsc v (a, j)), hosc]
  have hη1 : (eta m n) ^ 2 ≤ 1 := by
    have := eta_le_one hmn
    have := eta_pos m n
    nlinarith
  calc (N n)⁻¹ * ∑ j : Fin (n + 1), (maxRowAbs v j) ^ 2
      ≤ (N n)⁻¹ * ∑ j : Fin (n + 1), (2 * (rowMean v j) ^ 2 + 2 * (maxVertOsc v j) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hpt j) (inv_nonneg.mpr (le_of_lt hN))
    _ = 2 * ((N n)⁻¹ * ∑ j : Fin (n + 1), (rowMean v j) ^ 2) +
        2 * ((N n)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    _ ≤ 2 * L2NormSq v + 2 * (12 * (eta m n) ^ 2 * plusNormSq v) :=
        add_le_add (mul_le_mul_of_nonneg_left (avg_rowMean_sq_le v) (by norm_num))
          (mul_le_mul_of_nonneg_left (avg_maxVertOsc_sq_le v) (by norm_num))
    _ ≤ 2 * plusNormSq v + 24 * plusNormSq v := by
        have hp : 0 ≤ plusNormSq v := plusNormSq_nonneg v
        have hl := L2NormSq_le_plusNormSq v
        nlinarith
    _ = 26 * plusNormSq v := by ring

/-! ### Trace estimates at both ends -/

/-- Orthogonal projection property: centering in `a` does not increase horizontal difference energy. -/
theorem horiz_osc_energy_le {m n : ℕ} (v : Box m n → ℝ) :
    ∑ a : Fin (m + 1), ∑ j : Fin n, (vertOsc v (a, j.succ) - vertOsc v (a, j.castSucc)) ^ 2 ≤
    ∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  let d : Fin (m + 1) → ℝ := fun a => v (a, j.succ) - v (a, j.castSucc)
  let dbar : ℝ := (h m)⁻¹ * ∑ a : Fin (m + 1), d a
  have hdiff : ∀ a : Fin (m + 1), vertOsc v (a, j.succ) - vertOsc v (a, j.castSucc) = d a - dbar := by
    intro a
    unfold vertOsc rowMean d dbar
    rw [sum_sub_distrib, mul_sub]
    ring
  simp_rw [hdiff]
  have hsum_d : ∑ a : Fin (m + 1), d a = h m * dbar := by
    unfold dbar
    rw [mul_inv_cancel_left₀ (ne_of_gt (h_pos m))]
  have hexpand : ∑ a : Fin (m + 1), (d a - dbar) ^ 2 =
      (∑ a : Fin (m + 1), (d a) ^ 2) - h m * dbar ^ 2 := by
    have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    calc ∑ a : Fin (m + 1), (d a - dbar) ^ 2
        = ∑ a : Fin (m + 1), ((d a) ^ 2 - 2 * dbar * d a + dbar ^ 2) :=
          sum_congr rfl fun a _ => by ring
      _ = (∑ a : Fin (m + 1), (d a) ^ 2) - 2 * dbar * (∑ a : Fin (m + 1), d a) +
            ∑ _a : Fin (m + 1), dbar ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = (∑ a : Fin (m + 1), (d a) ^ 2) - h m * dbar ^ 2 := by
          rw [hsum_d, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]; ring
  rw [hexpand]
  have : 0 ≤ h m * dbar ^ 2 := mul_nonneg (le_of_lt (h_pos m)) (sq_nonneg _)
  linarith

/-- Left-end trace estimate: `h⁻¹ ∑_a w_{a,0}^2 ≤ 48 η ‖v‖_+^2` for `m ≤ n`. -/
theorem trace_left_le {m n : ℕ} (hmn : m ≤ n) (v : Box m n → ℝ) :
    (h m)⁻¹ * ∑ a : Fin (m + 1), (vertOsc v (a, 0)) ^ 2 ≤
    48 * eta m n * plusNormSq v := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  have hle : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
  -- For each a and each j < h, compare w(a, 0) to w(a, j)
  have hpt : ∀ (a : Fin (m + 1)) (j : Fin (m + 1)),
      (vertOsc v (a, 0)) ^ 2 ≤
      2 * (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
      2 * h m * ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 := by
    intro a j
    let j' : Fin (n + 1) := Fin.castLE hle j
    have htele := fin_sub_eq_sum_Ico (fun x : Fin (n + 1) => vertOsc v (a, x)) 0 j' (Nat.zero_le _)
    have hcs := fin_sq_sum_le_card_mul_sum_sq
      (Finset.univ.filter (fun i : Fin n => (0 : Fin (n + 1)).val ≤ i.val ∧ i.val < j'.val))
      (fun i : Fin n => vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc))
    rw [← htele] at hcs
    have hcard_le : (Finset.univ.filter (fun i : Fin n => (0 : Fin (n + 1)).val ≤ i.val ∧ i.val < j'.val)).card ≤ m + 1 := by
      have hsub : Finset.univ.filter (fun i : Fin n => (0 : Fin (n + 1)).val ≤ i.val ∧ i.val < j'.val) ⊆
          (Finset.range m).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and, j', Fin.val_castLE] at hi
        have hij : i.val < m := by have := j.isLt; omega
        refine mem_image.mpr ⟨⟨i.val, mem_range.mpr hij⟩, mem_attach _ _, Fin.ext rfl⟩
      exact (card_le_card hsub).trans ((card_image_le).trans (by simp))
    have hcard_real : ((Finset.univ.filter (fun i : Fin n => (0 : Fin (n + 1)).val ≤ i.val ∧ i.val < j'.val)).card : ℝ) ≤ h m := by
      unfold h; exact_mod_cast hcard_le
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (0 : Fin (n + 1)).val ≤ i.val ∧ i.val < j'.val),
          (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 ≤
        ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hdiff_sq : (vertOsc v (a, j') - vertOsc v (a, 0)) ^ 2 ≤
        h m * ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 :=
      hcs.trans (mul_le_mul hcard_real hsum_le
        (sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hh))
    have hmax : (vertOsc v (a, j')) ^ 2 ≤ (maxVertOsc v j') ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (vertOsc v (a, j')), maxVertOsc_nonneg v j'])
        (abs_vertOsc_le_maxVertOsc v a j')
    have hsq2 : (vertOsc v (a, 0)) ^ 2 ≤
        2 * (vertOsc v (a, j')) ^ 2 + 2 * (vertOsc v (a, j') - vertOsc v (a, 0)) ^ 2 := by
      nlinarith [sq_nonneg (2 * vertOsc v (a, j') - vertOsc v (a, 0))]
    linarith
  -- Average over j : Fin (m + 1) and a : Fin (m + 1)
  have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
  have havg : (h m)⁻¹ * ∑ a : Fin (m + 1), (vertOsc v (a, 0)) ^ 2 ≤
      2 * (h m)⁻¹ * ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
      2 * ∑ a : Fin (m + 1), ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 := by
    have hsum_j : ∀ a : Fin (m + 1),
        (vertOsc v (a, 0)) ^ 2 ≤
        (h m)⁻¹ * ∑ j : Fin (m + 1),
          (2 * (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
            2 * h m * ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2) := by
      intro a
      have hs := sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun j _ => hpt a j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard] at hs
      have := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (le_of_lt hh))
      rwa [inv_mul_cancel_left₀ (ne_of_gt hh)] at this
    calc (h m)⁻¹ * ∑ a : Fin (m + 1), (vertOsc v (a, 0)) ^ 2
        ≤ (h m)⁻¹ * ∑ a : Fin (m + 1), ((h m)⁻¹ * ∑ j : Fin (m + 1),
            (2 * (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
              2 * h m * ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hsum_j a) (inv_nonneg.mpr (le_of_lt hh))
      _ = 2 * (h m)⁻¹ * ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
          2 * ∑ a : Fin (m + 1), ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 := by
          have hinner : ∀ a : Fin (m + 1),
              (h m)⁻¹ * ∑ j : Fin (m + 1),
                (2 * (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
                  2 * h m * ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2) =
              2 * (h m)⁻¹ * ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2 +
              2 * h m * ∑ i : Fin n, (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 := by
            intro a
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              hcard, mul_add]
            field_simp [ne_of_gt hh]
          simp_rw [hinner]
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard,
            ← mul_sum, mul_add]
          field_simp [ne_of_gt hh]
  -- Bound the first term using vertical oscillation energy
  have hterm1 : 2 * (h m)⁻¹ * ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2 ≤
      24 * eta m n * plusNormSq v := by
    have hinj : Function.Injective (Fin.castLE hle) := Fin.castLE_injective hle
    have hsub : ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2 ≤
        ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2 := by
      have himg : ∑ j ∈ Finset.univ.image (Fin.castLE hle), (maxVertOsc v j) ^ 2 =
          ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2 :=
        sum_image (fun x _ y _ hxy => hinj hxy)
      rw [← himg]
      exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have havg_v := avg_maxVertOsc_sq_le v
    have hsum_v : ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2 ≤
        12 * N n * (eta m n) ^ 2 * plusNormSq v := by
      have := mul_le_mul_of_nonneg_left havg_v (le_of_lt hN)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hN), one_mul] at this
      linarith
    have heq : 2 * (h m)⁻¹ * (12 * N n * (eta m n) ^ 2 * plusNormSq v) =
        24 * eta m n * plusNormSq v := by
      unfold eta; field_simp [ne_of_gt hh, ne_of_gt hN]; ring
    calc 2 * (h m)⁻¹ * ∑ j : Fin (m + 1), (maxVertOsc v (Fin.castLE hle j)) ^ 2
        ≤ 2 * (h m)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ 2 * (h m)⁻¹ * (12 * N n * (eta m n) ^ 2 * plusNormSq v) :=
          mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = 24 * eta m n * plusNormSq v := heq
  -- Bound the second term using horizontal energy
  have hterm2 : 2 * ∑ a : Fin (m + 1), ∑ i : Fin n,
        (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2 ≤
      24 * eta m n * plusNormSq v := by
    have hfactor : (2 : ℝ) = 24 * eta m n * (p * N n / h m) := by
      unfold eta p; field_simp [ne_of_gt hh, ne_of_gt hN]; ring
    calc 2 * ∑ a : Fin (m + 1), ∑ i : Fin n,
            (vertOsc v (a, i.succ) - vertOsc v (a, i.castSucc)) ^ 2
        ≤ 2 * ∑ a : Fin (m + 1), ∑ i : Fin n, (v (a, i.succ) - v (a, i.castSucc)) ^ 2 :=
          mul_le_mul_of_nonneg_left (horiz_osc_energy_le v) (by norm_num)
      _ = 24 * eta m n *
            ((p * N n / h m) * ∑ a : Fin (m + 1), ∑ i : Fin n, (v (a, i.succ) - v (a, i.castSucc)) ^ 2) := by
          conv_lhs => rw [hfactor]
          ring
      _ ≤ 24 * eta m n * energy v :=
          mul_le_mul_of_nonneg_left (horiz_energy_le_energy v) (by have := eta_pos m n; positivity)
      _ ≤ 24 * eta m n * plusNormSq v :=
          mul_le_mul_of_nonneg_left (energy_le_plusNormSq v) (by have := eta_pos m n; positivity)
  linarith

/-- Right-end trace estimate: `h⁻¹ ∑_a w_{a,n}^2 ≤ 48 η ‖v‖_+^2` for `m ≤ n`, proved by central
reflection from `trace_left_le`. -/
theorem trace_right_le {m n : ℕ} (hmn : m ≤ n) (v : Box m n → ℝ) :
    (h m)⁻¹ * ∑ a : Fin (m + 1), (vertOsc v (a, Fin.last n)) ^ 2 ≤
    48 * eta m n * plusNormSq v := by
  let v' : Box m n → ℝ := fun z => v (revBox z)
  have hmean : rowMean v' 0 = rowMean v (Fin.last n) := by
    unfold rowMean v' revBox
    congr 1
    simp only [Fin.rev_zero]
    exact Equiv.sum_comp Fin.revPerm (fun a : Fin (m + 1) => v (a, Fin.last n))
  have hosc : ∀ a : Fin (m + 1), vertOsc v' (a, 0) = vertOsc v (Fin.rev a, Fin.last n) := by
    intro a
    unfold vertOsc
    rw [hmean]
    simp only [v', revBox, Fin.rev_zero]
  have hsum : ∑ a : Fin (m + 1), (vertOsc v (a, Fin.last n)) ^ 2 =
      ∑ a : Fin (m + 1), (vertOsc v' (a, 0)) ^ 2 := by
    simp_rw [hosc]
    exact (Equiv.sum_comp Fin.revPerm (fun a : Fin (m + 1) => (vertOsc v (a, Fin.last n)) ^ 2)).symm
  rw [hsum, ← plusNormSq_revBox v]
  exact trace_left_le hmn v'

/-! ### Dual norm bounds for interior and boundary residuals -/

theorem dualNorm_taylorErr_le (m n k : ℕ) :
    dualNorm (taylorErr m n k) ≤ ((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2 := by
  refine (dualNorm_le_L2Norm _).trans ?_
  unfold L2Norm L2NormSq uinner
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  have hcard : (Fintype.card (Box m n) : ℝ) = h m * N n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    unfold h N; push_cast; ring
  have hM : 0 ≤ ((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2 := by positivity
  rw [← Real.sqrt_sq hM]
  refine Real.sqrt_le_sqrt ?_
  calc (h m * N n)⁻¹ * ∑ z : Box m n, taylorErr m n k z * taylorErr m n k z
      ≤ (h m * N n)⁻¹ * ∑ _z : Box m n, (((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        rw [← sq, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (taylorErr m n k z)]) (abs_taylorErr_le m n k z)
    _ = (((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2) ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ (ne_of_gt (mul_pos hh hN))]

/-- Coordinate-shift part of `(D_a - D) (k π)^2 u_k`. -/
def shiftErr (m n k : ℕ) (z : Box m n) : ℝ :=
  (D_a m z.1.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
    (testFn m n k z - modeFn k (((z.2.val : ℝ) + 1 / 2) / N n))

/-- Unshifted part of `(D_a - D) (k π)^2 u_k`. -/
def coeffErr (m n k : ℕ) (z : Box m n) : ℝ :=
  (D_a m z.1.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
    modeFn k (((z.2.val : ℝ) + 1 / 2) / N n)

theorem dualNorm_shiftErr_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dualNorm (shiftErr m n k) ≤ ((k : ℝ) * Real.pi) ^ 3 / N n := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  refine dualNorm_le_of_bound (by positivity) fun v => ?_
  unfold uinner shiftErr
  rw [Fintype.sum_prod_type, sum_comm, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hh hN))]
  have hrow : ∀ j : Fin (n + 1),
      |∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
          (testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)) * v (a, j)| ≤
      p * (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 * eta m n * maxRowAbs v j := by
    intro j
    have hshift : ∀ a : Fin (m + 1),
        |testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)| ≤
        (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) * eta m n := by
      intro a
      have h1 := abs_modeFn_sub_le k (coord m n a.val j.val) (((j.val : ℝ) + 1 / 2) / N n)
      have hdiff : |coord m n a.val j.val - ((j.val : ℝ) + 1 / 2) / N n| ≤ eta m n / 4 := by
        have heq : coord m n a.val j.val - ((j.val : ℝ) + 1 / 2) / N n =
            b m a.val / N n := by unfold coord; ring
        rw [heq, abs_div, abs_of_pos hN]
        unfold eta b h
        have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
        have ham : (a.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ a.isLt
        have hb : |((a.val : ℝ) - (m : ℝ) / 2) / 2| ≤ ((m : ℝ) + 1) / 4 := by
          rw [abs_div, abs_two]
          have : |(a.val : ℝ) - (m : ℝ) / 2| ≤ (m : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        calc |((a.val : ℝ) - (m : ℝ) / 2) / 2| / N n
            ≤ (((m : ℝ) + 1) / 4) / N n := div_le_div_of_nonneg_right hb (le_of_lt hN)
          _ = (((m : ℝ) + 1) / N n) / 4 := by ring
      calc |testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)|
          ≤ Real.sqrt 2 * ((k : ℝ) * Real.pi) * (eta m n / 4) :=
            h1.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
        _ = (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) * eta m n := by ring
    calc |∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            (testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)) * v (a, j)|
        ≤ ∑ a : Fin (m + 1), |(D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            (testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)) * v (a, j)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (m + 1), |D_a m a.val - speed m| * ((k : ℝ) * Real.pi) ^ 2 *
            ((Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) * eta m n) * maxRowAbs v j := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          rw [abs_of_nonneg (sq_nonneg ((k : ℝ) * Real.pi))]
          have h1 := hshift a
          have h2 := abs_val_le_maxRowAbs v a j
          have h3 : 0 ≤ |D_a m a.val - speed m| * ((k : ℝ) * Real.pi) ^ 2 := by positivity
          have h4 : 0 ≤ (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) * eta m n := by
            have := eta_pos m n; positivity
          gcongr
      _ = (∑ a : Fin (m + 1), |D_a m a.val - speed m|) *
            ((Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 * eta m n * maxRowAbs v j) := by
          rw [sum_mul]; refine sum_congr rfl fun a _ => by ring
      _ ≤ p * ((Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 * eta m n * maxRowAbs v j) := by
          refine mul_le_mul_of_nonneg_right (sum_abs_D_a_sub_speed_le m) ?_
          have := eta_pos m n; have := maxRowAbs_nonneg v j; positivity
      _ = p * (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 * eta m n * maxRowAbs v j := by ring
  have havg_cs : (N n)⁻¹ * ∑ j : Fin (n + 1), maxRowAbs v j ≤
      Real.sqrt 26 * plusNorm v := by
    have hcs := fin_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (n + 1))) (fun j => maxRowAbs v j)
    simp only [card_univ, Fintype.card_fin] at hcs
    have hcard : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
    rw [hcard] at hcs
    have hsq : ((N n)⁻¹ * ∑ j : Fin (n + 1), maxRowAbs v j) ^ 2 ≤ 26 * plusNormSq v := by
      calc ((N n)⁻¹ * ∑ j : Fin (n + 1), maxRowAbs v j) ^ 2
          = ((N n)⁻¹) ^ 2 * (∑ j : Fin (n + 1), maxRowAbs v j) ^ 2 := by ring
        _ ≤ ((N n)⁻¹) ^ 2 * (N n * ∑ j : Fin (n + 1), (maxRowAbs v j) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (N n)⁻¹ * ∑ j : Fin (n + 1), (maxRowAbs v j) ^ 2 := by field_simp [ne_of_gt hN]
        _ ≤ 26 * plusNormSq v := avg_maxRowAbs_sq_le hmn v
    have hnonneg : 0 ≤ (N n)⁻¹ * ∑ j : Fin (n + 1), maxRowAbs v j :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt hN)) (sum_nonneg fun j _ => maxRowAbs_nonneg v j)
    rw [← Real.sqrt_sq hnonneg, plusNorm, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hsq
  have hconst : p * (Real.sqrt 2 / 4) * Real.sqrt 26 ≤ 1 := by
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h26 : Real.sqrt 26 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    unfold p
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 26]
  calc (h m * N n)⁻¹ * |∑ j : Fin (n + 1), ∑ a : Fin (m + 1),
          (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            (testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)) * v (a, j)|
      ≤ (h m * N n)⁻¹ * ∑ j : Fin (n + 1),
          |∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            (testFn m n k (a, j) - modeFn k (((j.val : ℝ) + 1 / 2) / N n)) * v (a, j)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (h m * N n)⁻¹ * ∑ j : Fin (n + 1),
          (p * (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 * eta m n * maxRowAbs v j) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hrow j) (by positivity)
    _ = (p * (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 / N n) *
          ((N n)⁻¹ * ∑ j : Fin (n + 1), maxRowAbs v j) := by
        rw [← mul_sum]; unfold eta; field_simp [ne_of_gt hh, ne_of_gt hN]
    _ ≤ (p * (Real.sqrt 2 / 4) * ((k : ℝ) * Real.pi) ^ 3 / N n) * (Real.sqrt 26 * plusNorm v) :=
        mul_le_mul_of_nonneg_left havg_cs (by unfold p; positivity)
    _ = (p * (Real.sqrt 2 / 4) * Real.sqrt 26) * (((k : ℝ) * Real.pi) ^ 3 / N n * plusNorm v) := by
        ring
    _ ≤ 1 * (((k : ℝ) * Real.pi) ^ 3 / N n * plusNorm v) :=
        mul_le_mul_of_nonneg_right hconst (by have := plusNorm_nonneg v; positivity)
    _ = ((k : ℝ) * Real.pi) ^ 3 / N n * plusNorm v := one_mul _

theorem dualNorm_coeffErr_le (m n k : ℕ) :
    dualNorm (coeffErr m n k) ≤ ((k : ℝ) * Real.pi) ^ 2 / N n := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  refine dualNorm_le_of_bound (by positivity) fun v => ?_
  unfold uinner coeffErr
  rw [Fintype.sum_prod_type, sum_comm, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hh hN))]
  have hrow : ∀ j : Fin (n + 1),
      |∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
          modeFn k (((j.val : ℝ) + 1 / 2) / N n) * v (a, j)| ≤
      p * Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * maxVertOsc v j := by
    intro j
    have hcenter : (∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
          modeFn k (((j.val : ℝ) + 1 / 2) / N n) * v (a, j)) =
        ∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
          modeFn k (((j.val : ℝ) + 1 / 2) / N n) * vertOsc v (a, j) := by
      have hzero : (∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            modeFn k (((j.val : ℝ) + 1 / 2) / N n) * rowMean v j) = 0 := by
        calc ∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
              modeFn k (((j.val : ℝ) + 1 / 2) / N n) * rowMean v j
            = (∑ a : Fin (m + 1), (D_a m a.val - speed m)) *
                (((k : ℝ) * Real.pi) ^ 2 * modeFn k (((j.val : ℝ) + 1 / 2) / N n) * rowMean v j) := by
              rw [sum_mul]; refine sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [sum_D_a_sub_speed, zero_mul]
      have hsub : ∀ a : Fin (m + 1), v (a, j) = vertOsc v (a, j) + rowMean v j := by
        intro a; unfold vertOsc; ring
      simp_rw [hsub, mul_add, sum_add_distrib, hzero, add_zero]
    rw [hcenter]
    calc |∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            modeFn k (((j.val : ℝ) + 1 / 2) / N n) * vertOsc v (a, j)|
        ≤ ∑ a : Fin (m + 1), |(D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            modeFn k (((j.val : ℝ) + 1 / 2) / N n) * vertOsc v (a, j)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (m + 1), |D_a m a.val - speed m| * ((k : ℝ) * Real.pi) ^ 2 *
            Real.sqrt 2 * maxVertOsc v j := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          rw [abs_of_nonneg (sq_nonneg ((k : ℝ) * Real.pi))]
          have h1 := abs_modeFn_le k (((j.val : ℝ) + 1 / 2) / N n)
          have h2 := abs_vertOsc_le_maxVertOsc v a j
          have h3 : 0 ≤ |D_a m a.val - speed m| * ((k : ℝ) * Real.pi) ^ 2 := by positivity
          gcongr
      _ = (∑ a : Fin (m + 1), |D_a m a.val - speed m|) *
            (Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * maxVertOsc v j) := by
          rw [sum_mul]; refine sum_congr rfl fun a _ => by ring
      _ ≤ p * (Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * maxVertOsc v j) := by
          refine mul_le_mul_of_nonneg_right (sum_abs_D_a_sub_speed_le m) ?_
          have := maxVertOsc_nonneg v j; positivity
      _ = p * Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * maxVertOsc v j := by ring
  have havg_cs : (N n)⁻¹ * ∑ j : Fin (n + 1), maxVertOsc v j ≤
      Real.sqrt 12 * eta m n * plusNorm v := by
    have hcs := fin_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (n + 1))) (fun j => maxVertOsc v j)
    simp only [card_univ, Fintype.card_fin] at hcs
    have hcard : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
    rw [hcard] at hcs
    have hsq : ((N n)⁻¹ * ∑ j : Fin (n + 1), maxVertOsc v j) ^ 2 ≤
        12 * (eta m n) ^ 2 * plusNormSq v := by
      calc ((N n)⁻¹ * ∑ j : Fin (n + 1), maxVertOsc v j) ^ 2
          = ((N n)⁻¹) ^ 2 * (∑ j : Fin (n + 1), maxVertOsc v j) ^ 2 := by ring
        _ ≤ ((N n)⁻¹) ^ 2 * (N n * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (N n)⁻¹ * ∑ j : Fin (n + 1), (maxVertOsc v j) ^ 2 := by field_simp [ne_of_gt hN]
        _ ≤ 12 * (eta m n) ^ 2 * plusNormSq v := avg_maxVertOsc_sq_le v
    have hnonneg : 0 ≤ (N n)⁻¹ * ∑ j : Fin (n + 1), maxVertOsc v j :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt hN)) (sum_nonneg fun j _ => maxVertOsc_nonneg v j)
    have hrhs_nn : 0 ≤ Real.sqrt 12 * eta m n * plusNorm v := by
      have := eta_pos m n; have := plusNorm_nonneg v; positivity
    have hrhs_sq : (Real.sqrt 12 * eta m n * plusNorm v) ^ 2 = 12 * (eta m n) ^ 2 * plusNormSq v := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), plusNorm, Real.sq_sqrt (plusNormSq_nonneg v)]
    rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hrhs_nn, hrhs_sq]
    exact Real.sqrt_le_sqrt hsq
  have hconst : p * Real.sqrt 2 * Real.sqrt 12 ≤ 1 := by
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h12 : Real.sqrt 12 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    unfold p
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 12]
  calc (h m * N n)⁻¹ * |∑ j : Fin (n + 1), ∑ a : Fin (m + 1),
          (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            modeFn k (((j.val : ℝ) + 1 / 2) / N n) * v (a, j)|
      ≤ (h m * N n)⁻¹ * ∑ j : Fin (n + 1),
          |∑ a : Fin (m + 1), (D_a m a.val - speed m) * ((k : ℝ) * Real.pi) ^ 2 *
            modeFn k (((j.val : ℝ) + 1 / 2) / N n) * v (a, j)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (h m * N n)⁻¹ * ∑ j : Fin (n + 1),
          (p * Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * maxVertOsc v j) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hrow j) (by positivity)
    _ = (p * Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 / h m) *
          ((N n)⁻¹ * ∑ j : Fin (n + 1), maxVertOsc v j) := by
        rw [← mul_sum]; field_simp [ne_of_gt hh, ne_of_gt hN]
    _ ≤ (p * Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 / h m) *
          (Real.sqrt 12 * eta m n * plusNorm v) :=
        mul_le_mul_of_nonneg_left havg_cs (by unfold p; positivity)
    _ = (p * Real.sqrt 2 * Real.sqrt 12) * (((k : ℝ) * Real.pi) ^ 2 / N n * plusNorm v) := by
        unfold eta; field_simp [ne_of_gt hh, ne_of_gt hN]
    _ ≤ 1 * (((k : ℝ) * Real.pi) ^ 2 / N n * plusNorm v) :=
        mul_le_mul_of_nonneg_right hconst (by have := plusNorm_nonneg v; positivity)
    _ = ((k : ℝ) * Real.pi) ^ 2 / N n * plusNorm v := one_mul _

/-- Interior dual norm bound: `‖A_ext u_k - ν_k u_k‖_- ≤ ((kπ)^4 + (kπ)^3 + (kπ)^2) / N`. -/
theorem dualNorm_interior_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dualNorm (fun z => A_ext m n k z - nu m k * testFn m n k z) ≤
    (((k : ℝ) * Real.pi) ^ 4 + ((k : ℝ) * Real.pi) ^ 3 + ((k : ℝ) * Real.pi) ^ 2) / N n := by
  have hdecomp : (fun z => A_ext m n k z - nu m k * testFn m n k z) =
      fun z => (taylorErr m n k z + shiftErr m n k z) + coeffErr m n k z := by
    funext z; unfold taylorErr shiftErr coeffErr nu; ring
  rw [hdecomp]
  have h1 := dualNorm_add_le (fun z => taylorErr m n k z + shiftErr m n k z) (coeffErr m n k)
  have h2 := dualNorm_add_le (taylorErr m n k) (shiftErr m n k)
  have htay : dualNorm (taylorErr m n k) ≤ ((k : ℝ) * Real.pi) ^ 4 / N n := by
    refine (dualNorm_taylorErr_le m n k).trans ?_
    have hN1 : 1 ≤ N n := N_ge_one n
    have hN : 0 < N n := N_pos n
    rw [div_le_div_iff₀ (sq_pos_of_pos hN) hN]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hsh := dualNorm_shiftErr_le hmn k
  have hco := dualNorm_coeffErr_le m n k
  calc dualNorm (fun z => (taylorErr m n k z + shiftErr m n k z) + coeffErr m n k z)
      ≤ dualNorm (taylorErr m n k) + dualNorm (shiftErr m n k) + dualNorm (coeffErr m n k) := by
        linarith
    _ ≤ ((k : ℝ) * Real.pi) ^ 4 / N n + ((k : ℝ) * Real.pi) ^ 3 / N n +
          ((k : ℝ) * Real.pi) ^ 2 / N n := by linarith
    _ = (((k : ℝ) * Real.pi) ^ 4 + ((k : ℝ) * Real.pi) ^ 3 + ((k : ℝ) * Real.pi) ^ 2) / N n := by
        ring

/-- Left-end dual norm bound: `‖R_left‖_- ≤ (k π)^2 η^(3/2)` for `m ≤ n`. -/
theorem dualNorm_R_left_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dualNorm (R_left m n k) ≤ ((k : ℝ) * Real.pi) ^ 2 * (eta m n) ^ ((3 : ℝ) / 2) := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  rw [eta_rpow_three_halves]
  refine dualNorm_le_of_bound (by have := eta_pos m n; positivity) fun v => ?_
  have hu : uinner (R_left m n k) v =
      (N n)⁻¹ * ((h m)⁻¹ * ∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0)) := by
    unfold uinner R_left
    rw [Fintype.sum_prod_type]
    have hsum_j : ∀ a : Fin (m + 1),
        (∑ j : Fin (n + 1), (if j.val = 0 then r_left m n k a else 0) * v (a, j)) =
        r_left m n k a * v (a, 0) := by
      intro a
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro j _ hj
        have : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
        simp [this]
      · intro hmem; exact absurd (mem_univ _) hmem
    simp_rw [hsum_j]
    have hcenter : ∑ a : Fin (m + 1), r_left m n k a * v (a, 0) =
        ∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0) := by
      have hsub : ∀ a : Fin (m + 1), v (a, 0) = vertOsc v (a, 0) + rowMean v 0 := by
        intro a; unfold vertOsc; ring
      simp_rw [hsub, mul_add, sum_add_distrib, ← sum_mul, sum_r_left, zero_mul, add_zero]
    rw [hcenter, mul_inv]
    ring
  rw [hu, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  -- Apply Cauchy-Schwarz in `a`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
    (fun a => r_left m n k a) (fun a => vertOsc v (a, 0))
  have hr_sq : (h m)⁻¹ * ∑ a : Fin (m + 1), (r_left m n k a) ^ 2 ≤
      ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2 := by
    have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    calc (h m)⁻¹ * ∑ a : Fin (m + 1), (r_left m n k a) ^ 2
        ≤ (h m)⁻¹ * ∑ _a : Fin (m + 1), ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (inv_nonneg.mpr (le_of_lt hh))
          rw [← sq_abs]
          have hM : 0 ≤ (1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m := by positivity
          exact sq_le_sq' (by linarith [abs_nonneg (r_left m n k a)]) (abs_r_left_le m n k a)
      _ = ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard,
            inv_mul_cancel_left₀ (ne_of_gt hh)]
  have htrace := trace_left_le hmn v
  have hsq : ((h m)⁻¹ * ∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0)) ^ 2 ≤
      (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2) * (48 * eta m n * plusNormSq v) := by
    calc ((h m)⁻¹ * ∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0)) ^ 2
        = ((h m)⁻¹) ^ 2 * (∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0)) ^ 2 := by ring
      _ ≤ ((h m)⁻¹) ^ 2 *
            ((∑ a : Fin (m + 1), (r_left m n k a) ^ 2) *
              (∑ a : Fin (m + 1), (vertOsc v (a, 0)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((h m)⁻¹ * ∑ a : Fin (m + 1), (r_left m n k a) ^ 2) *
            ((h m)⁻¹ * ∑ a : Fin (m + 1), (vertOsc v (a, 0)) ^ 2) := by ring
      _ ≤ (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2) * (48 * eta m n * plusNormSq v) :=
          mul_le_mul hr_sq htrace
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) (sum_nonneg fun _ _ => sq_nonneg _))
            (sq_nonneg _)
  have habs_le : |(h m)⁻¹ * ∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0)| ≤
      ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
        (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v) := by
    have hrhs_nn : 0 ≤ ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
        (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v) := by
      have := eta_pos m n; have := plusNorm_nonneg v; positivity
    have hrhs_sq : (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
        (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v)) ^ 2 =
        (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2) * (48 * eta m n * plusNormSq v) := by
      have h2 : (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v) ^ 2 =
          48 * eta m n * plusNormSq v := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (le_of_lt (eta_pos m n)), plusNorm, Real.sq_sqrt (plusNormSq_nonneg v)]
      rw [mul_pow, h2]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn, hrhs_sq]
    exact Real.sqrt_le_sqrt hsq
  have hconst : (1 / 8 : ℝ) * Real.sqrt 48 ≤ 1 := by
    have h48 : Real.sqrt 48 ≤ 8 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  calc (N n)⁻¹ * |(h m)⁻¹ * ∑ a : Fin (m + 1), r_left m n k a * vertOsc v (a, 0)|
      ≤ (N n)⁻¹ * (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
          (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v)) :=
        mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr (le_of_lt hN))
    _ = ((1 / 8 : ℝ) * Real.sqrt 48) *
          (((k : ℝ) * Real.pi) ^ 2 * (eta m n * Real.sqrt (eta m n)) * plusNorm v) := by
        unfold eta; field_simp [ne_of_gt hN]
    _ ≤ 1 * (((k : ℝ) * Real.pi) ^ 2 * (eta m n * Real.sqrt (eta m n)) * plusNorm v) :=
        mul_le_mul_of_nonneg_right hconst (by have := eta_pos m n; have := plusNorm_nonneg v; positivity)
    _ = ((k : ℝ) * Real.pi) ^ 2 * (eta m n * Real.sqrt (eta m n)) * plusNorm v := one_mul _

/-- Right-end dual norm bound: `‖R_right‖_- ≤ (k π)^2 η^(3/2)` for `m ≤ n`. -/
theorem dualNorm_R_right_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dualNorm (R_right m n k) ≤ ((k : ℝ) * Real.pi) ^ 2 * (eta m n) ^ ((3 : ℝ) / 2) := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  rw [eta_rpow_three_halves]
  refine dualNorm_le_of_bound (by have := eta_pos m n; positivity) fun v => ?_
  have hu : uinner (R_right m n k) v =
      (N n)⁻¹ * ((h m)⁻¹ * ∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n)) := by
    unfold uinner R_right
    rw [Fintype.sum_prod_type]
    have hsum_j : ∀ a : Fin (m + 1),
        (∑ j : Fin (n + 1), (if j.val = n then r_right m n k a else 0) * v (a, j)) =
        r_right m n k a * v (a, Fin.last n) := by
      intro a
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro j _ hj
        have : j.val ≠ n := fun hn => hj (Fin.ext hn)
        simp [this]
      · intro hmem; exact absurd (mem_univ _) hmem
    simp_rw [hsum_j]
    have hcenter : ∑ a : Fin (m + 1), r_right m n k a * v (a, Fin.last n) =
        ∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n) := by
      have hsub : ∀ a : Fin (m + 1), v (a, Fin.last n) = vertOsc v (a, Fin.last n) + rowMean v (Fin.last n) := by
        intro a; unfold vertOsc; ring
      simp_rw [hsub, mul_add, sum_add_distrib, ← sum_mul, sum_r_right, zero_mul, add_zero]
    rw [hcenter, mul_inv]
    ring
  rw [hu, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
    (fun a => r_right m n k a) (fun a => vertOsc v (a, Fin.last n))
  have hr_sq : (h m)⁻¹ * ∑ a : Fin (m + 1), (r_right m n k a) ^ 2 ≤
      ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2 := by
    have hcard : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    calc (h m)⁻¹ * ∑ a : Fin (m + 1), (r_right m n k a) ^ 2
        ≤ (h m)⁻¹ * ∑ _a : Fin (m + 1), ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (inv_nonneg.mpr (le_of_lt hh))
          rw [← sq_abs]
          have hM : 0 ≤ (1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m := by positivity
          exact sq_le_sq' (by linarith [abs_nonneg (r_right m n k a)]) (abs_r_right_le m n k a)
      _ = ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard,
            inv_mul_cancel_left₀ (ne_of_gt hh)]
  have htrace := trace_right_le hmn v
  have hsq : ((h m)⁻¹ * ∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n)) ^ 2 ≤
      (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2) * (48 * eta m n * plusNormSq v) := by
    calc ((h m)⁻¹ * ∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n)) ^ 2
        = ((h m)⁻¹) ^ 2 * (∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n)) ^ 2 := by ring
      _ ≤ ((h m)⁻¹) ^ 2 *
            ((∑ a : Fin (m + 1), (r_right m n k a) ^ 2) *
              (∑ a : Fin (m + 1), (vertOsc v (a, Fin.last n)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((h m)⁻¹ * ∑ a : Fin (m + 1), (r_right m n k a) ^ 2) *
            ((h m)⁻¹ * ∑ a : Fin (m + 1), (vertOsc v (a, Fin.last n)) ^ 2) := by ring
      _ ≤ (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2) * (48 * eta m n * plusNormSq v) :=
          mul_le_mul hr_sq htrace
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) (sum_nonneg fun _ _ => sq_nonneg _))
            (sq_nonneg _)
  have habs_le : |(h m)⁻¹ * ∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n)| ≤
      ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
        (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v) := by
    have hrhs_nn : 0 ≤ ((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
        (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v) := by
      have := eta_pos m n; have := plusNorm_nonneg v; positivity
    have hrhs_sq : (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
        (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v)) ^ 2 =
        (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) ^ 2) * (48 * eta m n * plusNormSq v) := by
      have h2 : (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v) ^ 2 =
          48 * eta m n * plusNormSq v := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (le_of_lt (eta_pos m n)), plusNorm, Real.sq_sqrt (plusNormSq_nonneg v)]
      rw [mul_pow, h2]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn, hrhs_sq]
    exact Real.sqrt_le_sqrt hsq
  have hconst : (1 / 8 : ℝ) * Real.sqrt 48 ≤ 1 := by
    have h48 : Real.sqrt 48 ≤ 8 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  calc (N n)⁻¹ * |(h m)⁻¹ * ∑ a : Fin (m + 1), r_right m n k a * vertOsc v (a, Fin.last n)|
      ≤ (N n)⁻¹ * (((1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m) *
          (Real.sqrt 48 * Real.sqrt (eta m n) * plusNorm v)) :=
        mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr (le_of_lt hN))
    _ = ((1 / 8 : ℝ) * Real.sqrt 48) *
          (((k : ℝ) * Real.pi) ^ 2 * (eta m n * Real.sqrt (eta m n)) * plusNorm v) := by
        unfold eta; field_simp [ne_of_gt hN]
    _ ≤ 1 * (((k : ℝ) * Real.pi) ^ 2 * (eta m n * Real.sqrt (eta m n)) * plusNorm v) :=
        mul_le_mul_of_nonneg_right hconst (by have := eta_pos m n; have := plusNorm_nonneg v; positivity)
    _ = ((k : ℝ) * Real.pi) ^ 2 * (eta m n * Real.sqrt (eta m n)) * plusNorm v := one_mul _

/-! ### Main dual energy residual theorem (Chapter 52) -/

/-- The eigenfunction residual `(A - ν_k) u_k`. -/
def residual (m n k : ℕ) (z : Box m n) : ℝ :=
  A_op m n (testFn m n k) z - nu m k * testFn m n k z

/-- Explicit polynomial-in-`(1 + k)` constant `C_k = 400 (k + 1)^4`. -/
def polyConst (k : ℕ) : ℝ := 400 * ((k : ℝ) + 1) ^ 4

/-- Sharp separated dual norm upper bound for `(A - ν_k) u_k`, uniform for all `m ≤ n` and `k`. -/
theorem dualNorm_residual_le_sharp {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dualNorm (residual m n k) ≤
    (((k : ℝ) * Real.pi) ^ 4 + ((k : ℝ) * Real.pi) ^ 3 + ((k : ℝ) * Real.pi) ^ 2) * (N n)⁻¹ +
      2 * ((k : ℝ) * Real.pi) ^ 2 * (eta m n) ^ ((3 : ℝ) / 2) := by
  have hdecomp : residual m n k = fun z =>
      ((A_ext m n k z - nu m k * testFn m n k z) - R_left m n k z) - R_right m n k z := by
    funext z; unfold residual; rw [A_op_testFn_decompose]; ring
  rw [hdecomp]
  have h1 := dualNorm_sub_le (fun z => (A_ext m n k z - nu m k * testFn m n k z) - R_left m n k z)
    (R_right m n k)
  have h2 := dualNorm_sub_le (fun z => A_ext m n k z - nu m k * testFn m n k z) (R_left m n k)
  have hint := dualNorm_interior_le hmn k
  have hl := dualNorm_R_left_le hmn k
  have hr := dualNorm_R_right_le hmn k
  rw [div_eq_mul_inv] at hint
  linarith

/-- Main dual norm bound of Chapter 52: `‖(A - ν_k) u_k‖_- ≤ C_k δ`, uniformly for all `m ≤ n`
and `k : ℕ`, with explicit polynomial `C_k = 400 (k + 1)^4`. -/
theorem dualNorm_residual_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dualNorm (residual m n k) ≤ polyConst k * delta m n := by
  have hsharp := dualNorm_residual_le_sharp hmn k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hkp : (k : ℝ) * Real.pi ≤ 4 * ((k : ℝ) + 1) := by nlinarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hpoly1 : ((k : ℝ) * Real.pi) ^ 4 + ((k : ℝ) * Real.pi) ^ 3 + ((k : ℝ) * Real.pi) ^ 2 ≤
      polyConst k := by
    unfold polyConst
    have h4 : ((k : ℝ) * Real.pi) ^ 4 ≤ (4 * ((k : ℝ) + 1)) ^ 4 := by gcongr
    have h3 : ((k : ℝ) * Real.pi) ^ 3 ≤ (4 * ((k : ℝ) + 1)) ^ 3 := by gcongr
    have h2 : ((k : ℝ) * Real.pi) ^ 2 ≤ (4 * ((k : ℝ) + 1)) ^ 2 := by gcongr
    have h13 : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h12 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hpoly2 : 2 * ((k : ℝ) * Real.pi) ^ 2 ≤ polyConst k := by
    unfold polyConst
    have h2 : ((k : ℝ) * Real.pi) ^ 2 ≤ (4 * ((k : ℝ) + 1)) ^ 2 := by gcongr
    have h12 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  unfold delta
  have hNinv : 0 ≤ (N n)⁻¹ := inv_nonneg.mpr (le_of_lt (N_pos n))
  have hη32 : 0 ≤ (eta m n) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt (eta_pos m n)) _
  calc dualNorm (residual m n k)
      ≤ (((k : ℝ) * Real.pi) ^ 4 + ((k : ℝ) * Real.pi) ^ 3 + ((k : ℝ) * Real.pi) ^ 2) * (N n)⁻¹ +
          2 * ((k : ℝ) * Real.pi) ^ 2 * (eta m n) ^ ((3 : ℝ) / 2) := hsharp
    _ ≤ polyConst k * (N n)⁻¹ + polyConst k * (eta m n) ^ ((3 : ℝ) / 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hpoly1 hNinv)
          (mul_le_mul_of_nonneg_right hpoly2 hη32)
    _ = polyConst k * ((N n)⁻¹ + (eta m n) ^ ((3 : ℝ) / 2)) := by ring

/-- Paper range corollary: for `1 ≤ m ≤ n^(3/5)` (with `1 ≤ n`), `m ≤ n` holds and therefore
`‖(A - ν_k) u_k‖_- ≤ 400 (k + 1)^4 δ`. -/
theorem dualNorm_residual_le_paper_range {m n : ℕ} (hn : 1 ≤ n)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) (k : ℕ) :
    dualNorm (residual m n k) ≤ polyConst k * delta m n := by
  have hmn : m ≤ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hm.trans hpow
  exact dualNorm_residual_le hmn k

/-- Explicit `m = 1` specialization (`1 ≤ n`): both `shiftErr` and `coeffErr` vanish identically,
leaving only the `N⁻²` Taylor term and the two `η^(3/2)` endpoint terms. -/
theorem dualNorm_residual_le_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    dualNorm (residual 1 n k) ≤
    ((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2 +
      2 * ((k : ℝ) * Real.pi) ^ 2 * (eta 1 n) ^ ((3 : ℝ) / 2) := by
  have hdecomp : residual 1 n k = fun z =>
      (taylorErr 1 n k z - R_left 1 n k z) - R_right 1 n k z := by
    funext z
    unfold residual taylorErr nu
    rw [A_op_testFn_decompose, D_a_eq_speed_of_one z.1]
    ring
  rw [hdecomp]
  have h1 := dualNorm_sub_le (fun z => taylorErr 1 n k z - R_left 1 n k z) (R_right 1 n k)
  have h2 := dualNorm_sub_le (taylorErr 1 n k) (R_left 1 n k)
  have ht := dualNorm_taylorErr_le 1 n k
  have hl := dualNorm_R_left_le hn k
  have hr := dualNorm_R_right_le hn k
  linarith

end
end ReflectedFiber.Applications.StripResidual
