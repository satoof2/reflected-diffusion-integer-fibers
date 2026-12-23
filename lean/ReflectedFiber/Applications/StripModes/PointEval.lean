import ReflectedFiber.Applications.StripResidual.Estimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul

/-!
# Point evaluation in the energy norm and Gram matrix of `u_k` (Chapter 53, Section 1)

Implements Section 1 of Chapter 53 (`paper/strip.tex` lines 72–85):
- The 1D midpoint cosine orthonormal basis `cos1D` on `Fin L` and its 1D Laplacian eigenvalues
  `4 sin²(k π / (2 L))`.
- The 2D product cosine orthonormal basis `prodCos` on `Box m n` and the unweighted axis Laplacian
  energy `energyB`, with `p * energyB v ≤ energy v`.
- Lower bound `λ_B(i, l) ≥ 4 ((i / η)² + l²)` via Jordan's inequality.
- Point evaluation bound `|v z| ≤ C √(1 + η (1 + log h)) ‖v‖_+` for all `m ≤ n`, and uniform
  constant `|v z| ≤ C' ‖v‖_+` on the paper range `1 ≤ n`, `m ≤ n^(3/5)`.
- Gram matrix bound `|⟨u_k, u_l⟩ - δ_{kl}| ≤ ((k + l) π)² / 16 * η²` for `k, l < n + 1`.
- Shifted-vs-unshifted `L²` comparison `L2Norm (u_l - ψ_{0,l}) ≤ l π η`.
-/

namespace ReflectedFiber.Applications.StripModes

open Finset Matrix
open ReflectedFiber.Applications.StripSpeed
open ReflectedFiber.Applications.StripResidual

noncomputable section

/-! ### 1D midpoint cosine orthonormal basis -/

/-- 1D midpoint cosine basis function on `Fin L`:
`c_L(0, j) = 1`, `c_L(k, j) = √2 cos(k π (j + 1/2) / L)` for `k > 0`. -/
def cos1D (L : ℕ) (k : Fin L) (j : Fin L) : ℝ :=
  modeFn k.val (((j.val : ℝ) + 1 / 2) / (L : ℝ))

theorem abs_cos1D_le (L : ℕ) (k j : Fin L) : |cos1D L k j| ≤ Real.sqrt 2 := by
  unfold cos1D modeFn
  split_ifs
  · rw [abs_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |Real.cos _| ≤ Real.sqrt 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _

/-- 1D unweighted path Laplacian on `Fin L`. -/
def lap1D (L : ℕ) (f : Fin L → ℝ) (j : Fin L) : ℝ :=
  (if hj : j.val + 1 < L then f j - f ⟨j.val + 1, hj⟩ else 0) +
  (if hj : 0 < j.val then f j - f ⟨j.val - 1, by omega⟩ else 0)

/-- 1D eigenvalue `4 sin²(k π / (2 L))`. -/
def eig1D (L : ℕ) (k : Fin L) : ℝ :=
  4 * (Real.sin ((k.val : ℝ) * Real.pi / (2 * (L : ℝ)))) ^ 2

theorem lap1D_cos1D (L : ℕ) (k j : Fin L) :
    lap1D L (cos1D L k) j = eig1D L k * cos1D L k j := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast k.pos
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  by_cases hk : k.val = 0
  · simp [lap1D, eig1D, cos1D, modeFn, hk]
  · set α : ℝ := (k.val : ℝ) * Real.pi / (L : ℝ)
    set θ : ℝ := ((j.val : ℝ) + 1 / 2) * α
    have hval : ∀ r : Fin L, cos1D L k r = Real.sqrt 2 * Real.cos (((r.val : ℝ) + 1 / 2) * α) := by
      intro r
      unfold cos1D modeFn
      rw [if_neg hk]
      congr 2
      dsimp [α]; ring
    have hright : (if hj : j.val + 1 < L then cos1D L k j - cos1D L k ⟨j.val + 1, hj⟩ else 0) =
        Real.sqrt 2 * (Real.cos θ - Real.cos (θ + α)) := by
      split_ifs with hj
      · rw [hval j, hval ⟨j.val + 1, hj⟩]
        simp only [Nat.cast_add, Nat.cast_one]
        have : ((j.val : ℝ) + 1 + 1 / 2) * α = θ + α := by dsimp [θ]; ring
        rw [this]; ring
      · have hjL : j.val + 1 = L := by omega
        have hcos : Real.cos (θ + α) = Real.cos θ := by
          have h1 : θ + α = -θ + (k.val : ℝ) * (2 * Real.pi) := by
            dsimp [θ, α]
            have hLcast : (L : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hjL.symm
            rw [hLcast]
            have hne : (j.val : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
            ring
          rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
        rw [hcos, sub_self, mul_zero]
    have hleft : (if hj : 0 < j.val then cos1D L k j - cos1D L k ⟨j.val - 1, by omega⟩ else 0) =
        Real.sqrt 2 * (Real.cos θ - Real.cos (θ - α)) := by
      split_ifs with hj
      · rw [hval j, hval ⟨j.val - 1, by omega⟩]
        have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := Nat.cast_sub (by omega)
        simp only [hcast]
        have : ((j.val : ℝ) - 1 + 1 / 2) * α = θ - α := by dsimp [θ]; ring
        rw [this]; ring
      · have hj0 : j.val = 0 := by omega
        have hcos : Real.cos (θ - α) = Real.cos θ := by
          have h1 : θ - α = -θ := by dsimp [θ]; rw [hj0]; push_cast; ring
          rw [h1, Real.cos_neg]
        rw [hcos, sub_self, mul_zero]
    unfold lap1D
    rw [hright, hleft, hval j]
    have hsum : Real.cos (θ + α) + Real.cos (θ - α) = 2 * Real.cos θ * Real.cos α := by
      rw [Real.cos_add, Real.cos_sub]; ring
    have htrig : 1 - Real.cos α = 2 * (Real.sin (α / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h2
      have hsc := Real.sin_sq_add_cos_sq (α / 2)
      linarith
    have hα2 : α / 2 = (k.val : ℝ) * Real.pi / (2 * (L : ℝ)) := by dsimp [α]; ring
    unfold eig1D
    rw [← hα2]
    linear_combination (-Real.sqrt 2) * hsum + 2 * Real.sqrt 2 * Real.cos θ * htrig

theorem sum_lap1D_mul (L : ℕ) (f g : Fin L → ℝ) :
    ∑ j : Fin L, lap1D L f j * g j =
      ∑ j : Fin (L - 1),
        (f ⟨j.val + 1, by omega⟩ - f ⟨j.val, by omega⟩) *
        (g ⟨j.val + 1, by omega⟩ - g ⟨j.val, by omega⟩) := by
  cases L with
  | zero => simp
  | succ L' =>
    change _ = ∑ j : Fin L', (f ⟨j.val + 1, by omega⟩ - f ⟨j.val, by omega⟩) *
      (g ⟨j.val + 1, by omega⟩ - g ⟨j.val, by omega⟩)
    have h1 : ∑ j : Fin (L' + 1),
        (if hj : j.val + 1 < L' + 1 then f j - f ⟨j.val + 1, hj⟩ else 0) * g j =
        ∑ j : Fin L', (f j.castSucc - f j.succ) * g j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (if hj : (Fin.last L').val + 1 < L' + 1 then
          f (Fin.last L') - f ⟨(Fin.last L').val + 1, hj⟩ else 0) * g (Fin.last L') = 0 := by
        simp [Fin.last]
      rw [hlast, add_zero]
      refine sum_congr rfl fun j _ => ?_
      have hj : j.castSucc.val + 1 < L' + 1 := by simp [Fin.castSucc]
      rw [dif_pos hj]
      rfl
    have h2 : ∑ j : Fin (L' + 1),
        (if hj : 0 < j.val then f j - f ⟨j.val - 1, by omega⟩ else 0) * g j =
        ∑ j : Fin L', (f j.succ - f j.castSucc) * g j.succ := by
      rw [Fin.sum_univ_succ]
      have h0 : (if hj : 0 < (0 : Fin (L' + 1)).val then
          f 0 - f ⟨(0 : Fin (L' + 1)).val - 1, by omega⟩ else 0) * g 0 = 0 := by
        simp
      rw [h0, zero_add]
      refine sum_congr rfl fun j _ => ?_
      have hj : 0 < j.succ.val := by simp [Fin.succ]
      rw [dif_pos hj]
      congr 2
    simp_rw [lap1D, add_mul, sum_add_distrib, h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    change (f ⟨j.val, by omega⟩ - f ⟨j.val + 1, by omega⟩) * g ⟨j.val, by omega⟩ +
        (f ⟨j.val + 1, by omega⟩ - f ⟨j.val, by omega⟩) * g ⟨j.val + 1, by omega⟩ = _
    ring

theorem lap1D_symm (L : ℕ) (f g : Fin L → ℝ) :
    ∑ j : Fin L, lap1D L f j * g j = ∑ j : Fin L, f j * lap1D L g j := by
  have h1 := sum_lap1D_mul L f g
  have h2 := sum_lap1D_mul L g f
  rw [h1]
  conv_rhs =>
    rw [show (∑ j : Fin L, f j * lap1D L g j) = ∑ j : Fin L, lap1D L g j * f j from
      sum_congr rfl fun j _ => mul_comm _ _]
    rw [h2]
  refine sum_congr rfl fun j _ => mul_comm _ _

theorem eig1D_strictMono (L : ℕ) : StrictMono (eig1D L) := by
  intro i j hij
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast i.pos
  unfold eig1D
  have h1 : (0 : ℝ) ≤ (i.val : ℝ) * Real.pi / (2 * (L : ℝ)) := by positivity
  have h2 : (i.val : ℝ) * Real.pi / (2 * (L : ℝ)) < (j.val : ℝ) * Real.pi / (2 * (L : ℝ)) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos
  have h3 : (j.val : ℝ) * Real.pi / (2 * (L : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hj : (j.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt j.isLt
    nlinarith [Real.pi_pos]
  have hsin : Real.sin ((i.val : ℝ) * Real.pi / (2 * (L : ℝ))) <
      Real.sin ((j.val : ℝ) * Real.pi / (2 * (L : ℝ))) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h3 h2
  have hsin0 : 0 ≤ Real.sin ((i.val : ℝ) * Real.pi / (2 * (L : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos])
  nlinarith

theorem sum_cos_midpoint_zero (L k : ℕ) (hk0 : 0 < k) (hkL : k < L) :
    ∑ j : Fin L, Real.cos (((j.val : ℝ) + 1 / 2) * (2 * (k : ℝ) * Real.pi / (L : ℝ))) = 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set α : ℝ := (k : ℝ) * Real.pi / (L : ℝ)
  have hsin_pos : 0 < Real.sin α := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    dsimp [α]
    rw [div_lt_iff₀ hLpos]
    rw [mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkL) Real.pi_pos
  have hmul : 2 * Real.sin α *
      ∑ j : Fin L, Real.cos (((j.val : ℝ) + 1 / 2) * (2 * α)) = 0 := by
    rw [mul_sum]
    have hterm : ∀ j : Fin L,
        2 * Real.sin α * Real.cos (((j.val : ℝ) + 1 / 2) * (2 * α)) =
        Real.sin (((j.val : ℝ) + 1) * (2 * α)) - Real.sin ((j.val : ℝ) * (2 * α)) := by
      intro j
      have h1 : ((j.val : ℝ) + 1) * (2 * α) = ((j.val : ℝ) + 1 / 2) * (2 * α) + α := by ring
      have h2 : (j.val : ℝ) * (2 * α) = ((j.val : ℝ) + 1 / 2) * (2 * α) - α := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    -- Telescope over `j : Fin L`
    have htele : ∀ n : ℕ,
        ∑ j : Fin n, (Real.sin (((j.val : ℝ) + 1) * (2 * α)) - Real.sin ((j.val : ℝ) * (2 * α))) =
        Real.sin ((n : ℝ) * (2 * α)) - Real.sin 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [ih]
        ring
    rw [htele L, Real.sin_zero, sub_zero]
    have hLα : (L : ℝ) * (2 * α) = (k : ℝ) * (2 * Real.pi) := by
      dsimp [α]; field_simp [ne_of_gt hLpos]
    rw [hLα]
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  have h2sin : 2 * Real.sin α ≠ 0 := by linarith
  have hsum := (mul_eq_zero.mp hmul).resolve_left h2sin
  rw [← hsum]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  dsimp [α]; ring

theorem cos1D_orthonormal (L : ℕ) (k l : Fin L) :
    (L : ℝ)⁻¹ * ∑ j : Fin L, cos1D L k j * cos1D L l j = if k = l then 1 else 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast k.pos
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    by_cases hk : k.val = 0
    · simp only [cos1D, modeFn, hk, ↓reduceIte, mul_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hLne]
    · have hk0 : 0 < k.val := Nat.pos_of_ne_zero hk
      have hsq : ∀ j : Fin L, cos1D L k j * cos1D L k j =
          1 + Real.cos (((j.val : ℝ) + 1 / 2) * (2 * (k.val : ℝ) * Real.pi / (L : ℝ))) := by
        intro j
        unfold cos1D modeFn
        rw [if_neg hk]
        have h1 : Real.sqrt 2 * Real.cos ((k.val : ℝ) * Real.pi * (((j.val : ℝ) + 1 / 2) / (L : ℝ))) *
            (Real.sqrt 2 * Real.cos ((k.val : ℝ) * Real.pi * (((j.val : ℝ) + 1 / 2) / (L : ℝ)))) =
            2 * (Real.cos ((k.val : ℝ) * Real.pi * (((j.val : ℝ) + 1 / 2) / (L : ℝ)))) ^ 2 := by
          have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          nlinarith
        rw [h1]
        have h2 := Real.cos_two_mul ((k.val : ℝ) * Real.pi * (((j.val : ℝ) + 1 / 2) / (L : ℝ)))
        have h3 : 2 * ((k.val : ℝ) * Real.pi * (((j.val : ℝ) + 1 / 2) / (L : ℝ))) =
            ((j.val : ℝ) + 1 / 2) * (2 * (k.val : ℝ) * Real.pi / (L : ℝ)) := by ring
        rw [h3] at h2
        linarith
      simp_rw [hsq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        sum_cos_midpoint_zero L k.val hk0 k.isLt, add_zero]
      field_simp [hLne]
  · rw [if_neg hkl]
    have heig_ne : eig1D L k ≠ eig1D L l := (eig1D_strictMono L).injective.ne hkl
    have hsym := lap1D_symm L (cos1D L k) (cos1D L l)
    simp_rw [lap1D_cos1D] at hsym
    have h1 : eig1D L k * ∑ j : Fin L, cos1D L k j * cos1D L l j =
        eig1D L l * ∑ j : Fin L, cos1D L k j * cos1D L l j := by
      rw [mul_sum, mul_sum]
      convert hsym using 2 with j
      · ring
      · ring
    have hzero : ∑ j : Fin L, cos1D L k j * cos1D L l j = 0 := by
      have : (eig1D L k - eig1D L l) * ∑ j : Fin L, cos1D L k j * cos1D L l j = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr heig_ne)
    rw [hzero, mul_zero]

theorem cos1D_complete (L : ℕ) (f : Fin L → ℝ) (j : Fin L) :
    f j = ∑ k : Fin L, ((L : ℝ)⁻¹ * ∑ j' : Fin L, f j' * cos1D L k j') * cos1D L k j := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast j.pos
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let M : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun j k => (Real.sqrt (L : ℝ))⁻¹ * cos1D L k j
  have hMTM : Mᵀ * M = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
    have hsq : (Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹ = (L : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hLpos)]
    calc ∑ j : Fin L, (Real.sqrt (L : ℝ))⁻¹ * cos1D L k j * ((Real.sqrt (L : ℝ))⁻¹ * cos1D L l j)
        = (L : ℝ)⁻¹ * ∑ j : Fin L, cos1D L k j * cos1D L l j := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          calc (Real.sqrt (L : ℝ))⁻¹ * cos1D L k j * ((Real.sqrt (L : ℝ))⁻¹ * cos1D L l j)
              = ((Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹) * (cos1D L k j * cos1D L l j) := by ring
            _ = (L : ℝ)⁻¹ * (cos1D L k j * cos1D L l j) := by rw [hsq]
      _ = if k = l then 1 else 0 := cos1D_orthonormal L k l
  have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hMTM
  have hdual : ∀ j' : Fin L, (L : ℝ)⁻¹ * ∑ k : Fin L, cos1D L k j * cos1D L k j' =
      if j = j' then 1 else 0 := by
    intro j'
    have h := congr_fun (congr_fun hMMT j) j'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M] at h
    have hsq : (Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹ = (L : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hLpos)]
    rw [← h, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    calc (L : ℝ)⁻¹ * (cos1D L k j * cos1D L k j')
        = ((Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹) * (cos1D L k j * cos1D L k j') := by rw [hsq]
      _ = (Real.sqrt (L : ℝ))⁻¹ * cos1D L k j * ((Real.sqrt (L : ℝ))⁻¹ * cos1D L k j') := by ring
  calc f j = ∑ j' : Fin L, f j' * (if j = j' then 1 else 0) := by simp
    _ = ∑ j' : Fin L, f j' * ((L : ℝ)⁻¹ * ∑ k : Fin L, cos1D L k j * cos1D L k j') := by
        refine sum_congr rfl fun j' _ => by rw [hdual j']
    _ = ∑ k : Fin L, ((L : ℝ)⁻¹ * ∑ j' : Fin L, f j' * cos1D L k j') * cos1D L k j := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j' _ => by ring

/-- `lap1D` commutes with finite linear combinations. -/
theorem lap1D_sum {ι : Type*} (s : Finset ι) (L : ℕ) (c : ι → ℝ) (g : ι → Fin L → ℝ) (j : Fin L) :
    lap1D L (fun x => ∑ i ∈ s, c i * g i x) j = ∑ i ∈ s, c i * lap1D L (g i) j := by
  unfold lap1D
  split_ifs <;> simp [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]

/-- `uinner` commutes with finite linear combinations in the first argument. -/
theorem uinner_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → Box m n → ℝ) (v : Box m n → ℝ) :
    uinner (fun z => ∑ i ∈ s, c i * g i z) v = ∑ i ∈ s, c i * uinner v (g i) := by
  unfold uinner
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-! ### 2D product cosine basis and axis-only Laplacian `B` -/

/-- 2D product midpoint cosine basis on `Box m n`. -/
def prodCos (m n : ℕ) (il : Box m n) (z : Box m n) : ℝ :=
  cos1D (m + 1) il.1 z.1 * cos1D (n + 1) il.2 z.2

theorem abs_prodCos_le (m n : ℕ) (il z : Box m n) : |prodCos m n il z| ≤ 2 := by
  unfold prodCos
  rw [abs_mul]
  calc |cos1D (m + 1) il.1 z.1| * |cos1D (n + 1) il.2 z.2|
      ≤ Real.sqrt 2 * Real.sqrt 2 :=
        mul_le_mul (abs_cos1D_le _ _ _) (abs_cos1D_le _ _ _) (abs_nonneg _) (Real.sqrt_nonneg 2)
    _ = 2 := Real.mul_self_sqrt (by norm_num)

theorem prodCos_orthonormal (m n : ℕ) (il₁ il₂ : Box m n) :
    uinner (prodCos m n il₁) (prodCos m n il₂) = if il₁ = il₂ then 1 else 0 := by
  unfold uinner prodCos h N
  rw [Fintype.sum_prod_type]
  have hsplit : (∑ a : Fin (m + 1), ∑ j : Fin (n + 1),
      cos1D (m + 1) il₁.1 a * cos1D (n + 1) il₁.2 j *
      (cos1D (m + 1) il₂.1 a * cos1D (n + 1) il₂.2 j)) =
      (∑ a : Fin (m + 1), cos1D (m + 1) il₁.1 a * cos1D (m + 1) il₂.1 a) *
      (∑ j : Fin (n + 1), cos1D (n + 1) il₁.2 j * cos1D (n + 1) il₂.2 j) := by
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  calc (((m : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ *
        ((∑ a, cos1D (m + 1) il₁.1 a * cos1D (m + 1) il₂.1 a) *
         (∑ j, cos1D (n + 1) il₁.2 j * cos1D (n + 1) il₂.2 j))
      = (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a, cos1D (m + 1) il₁.1 a * cos1D (m + 1) il₂.1 a) *
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j, cos1D (n + 1) il₁.2 j * cos1D (n + 1) il₂.2 j) := by
        rw [hm, hn, mul_inv]; ring
    _ = (if il₁.1 = il₂.1 then 1 else 0) * (if il₁.2 = il₂.2 then 1 else 0) := by
        rw [cos1D_orthonormal, cos1D_orthonormal]
    _ = if il₁ = il₂ then 1 else 0 := by
        by_cases h1 : il₁.1 = il₂.1 <;> by_cases h2 : il₁.2 = il₂.2
        · simp [h1, h2, Prod.ext h1 h2]
        · have : il₁ ≠ il₂ := fun h => h2 (congrArg Prod.snd h)
          simp [h1, h2, this]
        · have : il₁ ≠ il₂ := fun h => h1 (congrArg Prod.fst h)
          simp [h1, h2, this]
        · have : il₁ ≠ il₂ := fun h => h1 (congrArg Prod.fst h)
          simp [h1, h2, this]

theorem prodCos_complete (m n : ℕ) (v : Box m n → ℝ) (z : Box m n) :
    v z = ∑ il : Box m n, uinner v (prodCos m n il) * prodCos m n il z := by
  have h1 := cos1D_complete (m + 1) (fun a => v (a, z.2)) z.1
  have h2 : ∀ a : Fin (m + 1), v (a, z.2) =
      ∑ l : Fin (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j' : Fin (n + 1), v (a, j') * cos1D (n + 1) l j') *
        cos1D (n + 1) l z.2 := fun a => cos1D_complete (n + 1) (fun j => v (a, j)) z.2
  conv_lhs => rw [show v z = v (z.1, z.2) from rfl, h1]
  simp_rw [h2]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hm : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
  have hn : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
  unfold uinner prodCos
  simp_rw [Fintype.sum_prod_type]
  calc (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
          (∑ l : Fin (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ j' : Fin (n + 1), v (a, j') * cos1D (n + 1) l j') * cos1D (n + 1) l z.2) *
          cos1D (m + 1) i a) * cos1D (m + 1) i z.1
      = ∑ l : Fin (n + 1),
          ((h m * N n)⁻¹ * ∑ a : Fin (m + 1), ∑ j' : Fin (n + 1),
            v (a, j') * (cos1D (m + 1) i a * cos1D (n + 1) l j')) *
          (cos1D (m + 1) i z.1 * cos1D (n + 1) l z.2) := by
        rw [hm, hn]
        simp_rw [sum_mul]
        rw [sum_comm, mul_sum, sum_mul]
        refine sum_congr rfl fun l _ => ?_
        simp_rw [mul_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun j' _ => ?_
        rw [mul_inv]; ring

/-- Eigenvalue of the axis-only scaled Laplacian `B`:
`λ_B(i, l) = 4 N² (sin²(i π / (2 h)) + sin²(l π / (2 N)))`. -/
def lamB (m n : ℕ) (il : Box m n) : ℝ :=
  (N n) ^ 2 * (eig1D (m + 1) il.1 + eig1D (n + 1) il.2)

theorem lamB_nonneg (m n : ℕ) (il : Box m n) : 0 ≤ lamB m n il := by
  unfold lamB eig1D; positivity

/-- Eigenvalue lower bound `λ_B(i, l) ≥ 4 ((i / η)² + l²)` via Jordan's inequality. -/
theorem lamB_ge (m n : ℕ) (il : Box m n) :
    4 * (((il.1.val : ℝ) / eta m n) ^ 2 + (il.2.val : ℝ) ^ 2) ≤ lamB m n il := by
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  have h1 : (il.1.val : ℝ) / h m ≤ Real.sin ((il.1.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) := by
    have hx0 : 0 ≤ (il.1.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
    have hx1 : (il.1.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (il.1.val : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt il.1.isLt
      nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin hx0 hx1
    have hcast : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    rw [hcast] at hj ⊢
    have heq : 2 / Real.pi * ((il.1.val : ℝ) * Real.pi / (2 * h m)) = (il.1.val : ℝ) / h m := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hh]
    linarith
  have h2 : (il.2.val : ℝ) / N n ≤ Real.sin ((il.2.val : ℝ) * Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) := by
    have hx0 : 0 ≤ (il.2.val : ℝ) * Real.pi / (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
    have hx1 : (il.2.val : ℝ) * Real.pi / (2 * ((n + 1 : ℕ) : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (il.2.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt il.2.isLt
      nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin hx0 hx1
    have hcast : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
    rw [hcast] at hj ⊢
    have heq : 2 / Real.pi * ((il.2.val : ℝ) * Real.pi / (2 * N n)) = (il.2.val : ℝ) / N n := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hN]
    linarith
  have h1sq : ((il.1.val : ℝ) / h m) ^ 2 ≤
      (Real.sin ((il.1.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h2sq : ((il.2.val : ℝ) / N n) ^ 2 ≤
      (Real.sin ((il.2.val : ℝ) * Real.pi / (2 * ((n + 1 : ℕ) : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  unfold lamB eig1D eta
  have hNne : N n ≠ 0 := ne_of_gt hN
  have hhne : h m ≠ 0 := ne_of_gt hh
  have heq : 4 * (((il.1.val : ℝ) / (h m / N n)) ^ 2 + (il.2.val : ℝ) ^ 2) =
      (N n) ^ 2 * (4 * ((il.1.val : ℝ) / h m) ^ 2 + 4 * ((il.2.val : ℝ) / N n) ^ 2) := by
    field_simp [hNne, hhne]
  rw [heq]
  nlinarith

/-- Unweighted axis-only Dirichlet energy `⟪B v, v⟫`. -/
def energyB {m n : ℕ} (v : Box m n → ℝ) : ℝ :=
  (N n / h m) * (
    (∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2) +
    (∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2))

/-- Form comparison `p * ⟪B v, v⟫ ≤ ⟪A v, v⟫` (dropping nonnegative diagonal edges). -/
theorem p_mul_energyB_le_energy {m n : ℕ} (v : Box m n → ℝ) :
    p * energyB v ≤ energy v := by
  unfold energyB energy
  have hp : 0 ≤ p * N n / h m := by unfold p; have := h_pos m; have := N_pos n; positivity
  have hdiag : 0 ≤ ∑ a : Fin m, ∑ j : Fin n,
      (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun j _ => sq_nonneg _
  have heq : p * (N n / h m) = p * N n / h m := by ring
  rw [← mul_assoc, heq]
  nlinarith

/-- Spectral expansion of `energyB v` in the product cosine basis. -/
theorem energyB_eq_sum {m n : ℕ} (v : Box m n → ℝ) :
    energyB v = ∑ il : Box m n, lamB m n il * (uinner v (prodCos m n il)) ^ 2 := by
  have hB : ∀ z : Box m n,
      (N n) ^ 2 * (lap1D (m + 1) (fun a => v (a, z.2)) z.1 +
        lap1D (n + 1) (fun j => v (z.1, j)) z.2) =
      ∑ il : Box m n, lamB m n il * uinner v (prodCos m n il) * prodCos m n il z := by
    intro z
    have hv : ∀ w : Box m n, v w = ∑ il : Box m n, uinner v (prodCos m n il) * prodCos m n il w :=
      prodCos_complete m n v
    have hlap1 : lap1D (m + 1) (fun a => v (a, z.2)) z.1 =
        ∑ il : Box m n, uinner v (prodCos m n il) *
          (eig1D (m + 1) il.1 * prodCos m n il z) := by
      have hlin : lap1D (m + 1) (fun a => v (a, z.2)) z.1 =
          ∑ il : Box m n, uinner v (prodCos m n il) *
            lap1D (m + 1) (fun a => prodCos m n il (a, z.2)) z.1 := by
        have hfun : (fun a => v (a, z.2)) = fun a => ∑ il : Box m n,
            uinner v (prodCos m n il) * prodCos m n il (a, z.2) := funext fun a => hv (a, z.2)
        exact (congrArg (fun f => lap1D (m + 1) f z.1) hfun).trans
          (lap1D_sum univ (m + 1) (fun il => uinner v (prodCos m n il))
            (fun il a => prodCos m n il (a, z.2)) z.1)
      rw [hlin]
      refine sum_congr rfl fun il _ => ?_
      congr 1
      have hfactor : lap1D (m + 1) (fun a => prodCos m n il (a, z.2)) z.1 =
          lap1D (m + 1) (cos1D (m + 1) il.1) z.1 * cos1D (n + 1) il.2 z.2 := by
        unfold lap1D prodCos
        split_ifs <;> ring
      rw [hfactor, lap1D_cos1D]
      unfold prodCos; ring
    have hlap2 : lap1D (n + 1) (fun j => v (z.1, j)) z.2 =
        ∑ il : Box m n, uinner v (prodCos m n il) *
          (eig1D (n + 1) il.2 * prodCos m n il z) := by
      have hlin : lap1D (n + 1) (fun j => v (z.1, j)) z.2 =
          ∑ il : Box m n, uinner v (prodCos m n il) *
            lap1D (n + 1) (fun j => prodCos m n il (z.1, j)) z.2 := by
        have hfun : (fun j => v (z.1, j)) = fun j => ∑ il : Box m n,
            uinner v (prodCos m n il) * prodCos m n il (z.1, j) := funext fun j => hv (z.1, j)
        exact (congrArg (fun f => lap1D (n + 1) f z.2) hfun).trans
          (lap1D_sum univ (n + 1) (fun il => uinner v (prodCos m n il))
            (fun il j => prodCos m n il (z.1, j)) z.2)
      rw [hlin]
      refine sum_congr rfl fun il _ => ?_
      congr 1
      have hfactor : lap1D (n + 1) (fun j => prodCos m n il (z.1, j)) z.2 =
          cos1D (m + 1) il.1 z.1 * lap1D (n + 1) (cos1D (n + 1) il.2) z.2 := by
        unfold lap1D prodCos
        split_ifs <;> ring
      rw [hfactor, lap1D_cos1D]
      unfold prodCos; ring
    rw [hlap1, hlap2, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun il _ => ?_
    unfold lamB; ring
  have hlhs : energyB v = uinner (fun z => (N n) ^ 2 *
      (lap1D (m + 1) (fun a => v (a, z.2)) z.1 + lap1D (n + 1) (fun j => v (z.1, j)) z.2)) v := by
    unfold uinner energyB
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ a : Fin (m + 1), ∑ j : Fin (n + 1),
        (N n) ^ 2 * (lap1D (m + 1) (fun a' => v (a', j)) a +
          lap1D (n + 1) (fun j' => v (a, j')) j) * v (a, j)) =
        (N n) ^ 2 * ((∑ j : Fin (n + 1), ∑ a : Fin (m + 1),
            lap1D (m + 1) (fun a' => v (a', j)) a * v (a, j)) +
          (∑ a : Fin (m + 1), ∑ j : Fin (n + 1),
            lap1D (n + 1) (fun j' => v (a, j')) j * v (a, j))) := by
      rw [mul_add, mul_sum, mul_sum]
      conv_rhs => rw [add_comm]
      rw [show (∑ j : Fin (n + 1), (N n) ^ 2 * ∑ a : Fin (m + 1),
          lap1D (m + 1) (fun a' => v (a', j)) a * v (a, j)) =
          ∑ a : Fin (m + 1), ∑ j : Fin (n + 1),
          (N n) ^ 2 * (lap1D (m + 1) (fun a' => v (a', j)) a * v (a, j)) by
        rw [sum_comm]; refine sum_congr rfl fun _ _ => by rw [mul_sum]]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : ∀ j : Fin (n + 1), ∑ a : Fin (m + 1),
        lap1D (m + 1) (fun a' => v (a', j)) a * v (a, j) =
        ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 := by
      intro j
      rw [sum_lap1D_mul (m + 1) (fun a' => v (a', j)) (fun a' => v (a', j))]
      exact sum_congr rfl fun a _ => by rw [sq]; rfl
    have h2 : ∀ a : Fin (m + 1), ∑ j : Fin (n + 1),
        lap1D (n + 1) (fun j' => v (a, j')) j * v (a, j) =
        ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 := by
      intro a
      rw [sum_lap1D_mul (n + 1) (fun j' => v (a, j')) (fun j' => v (a, j'))]
      exact sum_congr rfl fun j _ => by rw [sq]; rfl
    simp_rw [h1, h2]
    have hNne : N n ≠ 0 := ne_of_gt (N_pos n)
    have hhne : h m ≠ 0 := ne_of_gt (h_pos m)
    field_simp [hNne, hhne]
    ring
  rw [hlhs]
  have hrhs : uinner (fun z => (N n) ^ 2 *
      (lap1D (m + 1) (fun a => v (a, z.2)) z.1 + lap1D (n + 1) (fun j => v (z.1, j)) z.2)) v =
      ∑ il : Box m n, lamB m n il * (uinner v (prodCos m n il)) ^ 2 := by
    simp_rw [hB]
    rw [uinner_sum_left]
    exact sum_congr rfl fun il _ => by ring
  exact hrhs

theorem sum_prodCos_sq_eq_L2NormSq {m n : ℕ} (v : Box m n → ℝ) :
    ∑ il : Box m n, (uinner v (prodCos m n il)) ^ 2 = L2NormSq v := by
  have hv : uinner v v =
      uinner (fun z => ∑ il : Box m n, uinner v (prodCos m n il) * prodCos m n il z) v :=
    congrArg (fun f => uinner f v) (funext (prodCos_complete m n v))
  rw [L2NormSq, hv, uinner_sum_left]
  exact sum_congr rfl fun il _ => sq _

/-! ### Elementary sum bounds for point evaluation -/

private theorem sum_inv_one_add_sq_div_three (N_cnt : ℕ) :
    ∑ l : Fin N_cnt, (1 + (l.val : ℝ) ^ 2 / 3)⁻¹ ≤ 5 := by
  have hterm : ∀ k : ℕ, 2 ≤ k → (1 + (k : ℝ) ^ 2 / 3)⁻¹ ≤ 3 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hcast]
    have hpos1 : 0 < (k : ℝ) - 1 := by linarith
    have hpos2 : 0 < (k : ℝ) := by linarith
    have hdiff : ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ = ((k : ℝ) * ((k : ℝ) - 1))⁻¹ := by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]; ring
    rw [hdiff]
    have hle : (k : ℝ) * ((k : ℝ) - 1) ≤ 3 * (1 + (k : ℝ) ^ 2 / 3) := by nlinarith
    rw [show 3 * ((k : ℝ) * ((k : ℝ) - 1))⁻¹ = ((k : ℝ) * ((k : ℝ) - 1) / 3)⁻¹ by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]]
    exact inv_anti₀ (by positivity) (by linarith)
  have hind : ∀ n : ℕ, ∑ l : Fin n, (1 + (l.val : ℝ) ^ 2 / 3)⁻¹ ≤
      if n ≤ 2 then (n : ℝ) else 2 + 3 * (1 - ((n - 1 : ℕ) : ℝ)⁻¹) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · by_cases hn1 : n = 1
        · subst hn1; norm_num
        · have hn2 : 2 ≤ n := by omega
          have h1 : ¬ (n + 1 ≤ 2) := by omega
          rw [if_neg h1]
          have hlast := hterm n hn2
          by_cases hn2eq : n = 2
          · subst hn2eq
            rw [if_pos (by omega : 2 ≤ 2)] at ih
            simp only [Nat.cast_ofNat, Nat.add_sub_cancel, Nat.sub_self, show (2 - 1 : ℕ) = 1 from rfl,
              Nat.cast_one, inv_one] at hlast ⊢
            linarith
          · rw [if_neg (by omega : ¬ n ≤ 2)] at ih
            simp only [Nat.add_sub_cancel]
            linarith
  have h := hind N_cnt
  split_ifs at h with hle
  · have : (N_cnt : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  · have hpos : 0 ≤ ((N_cnt - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith

private theorem sum_inv_a_sq_add_l_sq {a : ℝ} (ha : 0 < a) (N_cnt : ℕ) :
    ∑ l : Fin N_cnt, (a ^ 2 + (l.val : ℝ) ^ 2)⁻¹ ≤ a⁻¹ ^ 2 + Real.pi / (2 * a) := by
  have hmvt : ∀ k : ℕ, 1 ≤ k →
      (a ^ 2 + (k : ℝ) ^ 2)⁻¹ ≤
      a⁻¹ * (Real.arctan ((k : ℝ) / a) - Real.arctan (((k - 1 : ℕ) : ℝ) / a)) := by
    intro k hk
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
    rw [hcast]
    let g : ℝ → ℝ := fun x => a⁻¹ * Real.arctan (x / a)
    have hderiv : ∀ x : ℝ, HasDerivAt g ((a ^ 2 + x ^ 2)⁻¹) x := by
      intro x
      have h1 : HasDerivAt (fun t => t / a) a⁻¹ x := by
        simpa using (hasDerivAt_id x).div_const a
      have h2 := (Real.hasDerivAt_arctan (x / a)).comp x h1
      have h3 : HasDerivAt g (a⁻¹ * (1 / (1 + (x / a) ^ 2) * a⁻¹)) x := h2.const_mul a⁻¹
      convert h3 using 1
      have hane : a ≠ 0 := ne_of_gt ha
      field_simp [hane]
    have hlt : (k : ℝ) - 1 < (k : ℝ) := by linarith
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => (a ^ 2 + x ^ 2)⁻¹)
      hlt (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    have hdiff : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
    rw [hdiff, div_one] at hslope
    have hck : 0 ≤ c := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hle : a ^ 2 + c ^ 2 ≤ a ^ 2 + (k : ℝ) ^ 2 := by nlinarith
    have hinv : (a ^ 2 + (k : ℝ) ^ 2)⁻¹ ≤ (a ^ 2 + c ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hle
    have hg : g (k : ℝ) - g ((k : ℝ) - 1) =
        a⁻¹ * (Real.arctan ((k : ℝ) / a) - Real.arctan (((k : ℝ) - 1) / a)) := by
      dsimp [g]; ring
    linarith
  have hind : ∀ n : ℕ, ∑ l : Fin n, (a ^ 2 + (l.val : ℝ) ^ 2)⁻¹ ≤
      if n = 0 then 0 else a⁻¹ ^ 2 + a⁻¹ * Real.arctan (((n - 1 : ℕ) : ℝ) / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.cast_zero, sq, mul_zero,
          add_zero, zero_div, Real.arctan_zero, mul_zero]
        rw [mul_inv]
      · rw [if_neg hn0] at ih
        have hstep := hmvt n (Nat.pos_of_ne_zero hn0)
        linarith
  have h := hind N_cnt
  split_ifs at h with h0
  · exact h.trans (by positivity)
  · have harctan : Real.arctan (((N_cnt - 1 : ℕ) : ℝ) / a) ≤ Real.pi / 2 :=
      le_of_lt (Real.arctan_lt_pi_div_two _)
    have hmul : a⁻¹ * Real.arctan (((N_cnt - 1 : ℕ) : ℝ) / a) ≤ Real.pi / (2 * a) := by
      rw [show Real.pi / (2 * a) = a⁻¹ * (Real.pi / 2) by ring]
      exact mul_le_mul_of_nonneg_left harctan (inv_nonneg.mpr (le_of_lt ha))
    linarith

/-- Clean harmonic bound: `∑_{k=1}^{m} 1/k ≤ 1 + log m` for `m ≥ 1`. -/
theorem sum_Icc_inv_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, ((k : ℝ))⁻¹ ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hih := ih hm1
      have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun x => x⁻¹)
          hlt (fun x hx => (Real.hasDerivAt_log (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx => Real.hasDerivAt_log (by linarith [hx.1]))
        have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hslope
        have hinv : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ c⁻¹ := inv_anti₀ (by linarith) (le_of_lt hc2)
        linarith
      linarith

theorem sum_inv_fin_pos_le (h_cnt : ℕ) (hh : 1 ≤ h_cnt) :
    ∑ i ∈ (Finset.univ : Finset (Fin h_cnt)).filter (fun i => 0 < i.val), ((i.val : ℝ))⁻¹ ≤
      1 + Real.log (h_cnt : ℝ) := by
  by_cases h1 : h_cnt = 1
  · subst h1
    have : (Finset.univ : Finset (Fin 1)).filter (fun i => 0 < i.val) = ∅ := by
      ext i; simp
    rw [this, sum_empty, Nat.cast_one, Real.log_one, add_zero]; norm_num
  · have h2 : 1 ≤ h_cnt - 1 := by omega
    have heq : ∑ i ∈ (Finset.univ : Finset (Fin h_cnt)).filter (fun i => 0 < i.val), ((i.val : ℝ))⁻¹ =
        ∑ k ∈ Finset.Icc 1 (h_cnt - 1), ((k : ℝ))⁻¹ := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hi ⊢
        exact ⟨hi, by omega⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk.1
      · intro _ _; rfl
    rw [heq]
    have hlog : Real.log ((h_cnt - 1 : ℕ) : ℝ) ≤ Real.log (h_cnt : ℝ) :=
      Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast Nat.sub_le h_cnt 1)
    linarith [sum_Icc_inv_le_one_add_log (h_cnt - 1) h2]

/-! ### Point evaluation in the energy norm -/

/-- Inverse weight sum bound:
`∑_{i,l} (1 + p λ_B(i, l))⁻¹ ≤ 5 + 9 η (1 + log h)` for all `m ≤ n`. -/
theorem sum_inv_one_add_p_lamB_le {m n : ℕ} (hmn : m ≤ n) :
    ∑ il : Box m n, (1 + p * lamB m n il)⁻¹ ≤ 5 + 9 * eta m n * (1 + Real.log (h m)) := by
  have hηpos : 0 < eta m n := eta_pos m n
  have hηle : eta m n ≤ 1 := eta_le_one hmn
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (m + 1) => i.val = 0)]
  have h0 : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun i => i.val = 0),
      ∑ l : Fin (n + 1), (1 + p * lamB m n (i, l))⁻¹ ≤ 5 := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · calc ∑ l : Fin (n + 1), (1 + p * lamB m n (0, l))⁻¹
          ≤ ∑ l : Fin (n + 1), (1 + (l.val : ℝ) ^ 2 / 3)⁻¹ := by
            refine sum_le_sum fun l _ => ?_
            have hge := lamB_ge m n (0, l)
            simp only [Fin.val_zero, zero_div, sq, mul_zero, zero_add] at hge
            have hp : p = 1 / 12 := rfl
            apply inv_anti₀ (by positivity)
            nlinarith
        _ ≤ 5 := sum_inv_one_add_sq_div_three (n + 1)
    · intro i hi hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact absurd (Fin.ext hi) hne
    · intro hmem; exfalso; apply hmem; simp
  have hpos : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun i => ¬ i.val = 0),
      ∑ l : Fin (n + 1), (1 + p * lamB m n (i, l))⁻¹ ≤
      9 * eta m n * (1 + Real.log (h m)) := by
    have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (fun i => ¬ i.val = 0) =
        (Finset.univ : Finset (Fin (m + 1))).filter (fun i => 0 < i.val) := by
      ext i; simp
    rw [hfilt]
    have hinner : ∀ i : Fin (m + 1), 0 < i.val →
        ∑ l : Fin (n + 1), (1 + p * lamB m n (i, l))⁻¹ ≤ 9 * eta m n * ((i.val : ℝ))⁻¹ := by
      intro i hi
      set a : ℝ := (i.val : ℝ) / eta m n
      have ha : 0 < a := div_pos (by exact_mod_cast hi) hηpos
      have hterm : ∀ l : Fin (n + 1),
          (1 + p * lamB m n (i, l))⁻¹ ≤ 3 * (a ^ 2 + (l.val : ℝ) ^ 2)⁻¹ := by
        intro l
        have hge := lamB_ge m n (i, l)
        have hp : p = 1 / 12 := rfl
        rw [show 3 * (a ^ 2 + (l.val : ℝ) ^ 2)⁻¹ = ((a ^ 2 + (l.val : ℝ) ^ 2) / 3)⁻¹ by
          field_simp [ne_of_gt (by positivity : 0 < a ^ 2 + (l.val : ℝ) ^ 2)]]
        apply inv_anti₀ (by positivity)
        dsimp [a] at hge ⊢
        nlinarith
      calc ∑ l : Fin (n + 1), (1 + p * lamB m n (i, l))⁻¹
          ≤ ∑ l : Fin (n + 1), 3 * (a ^ 2 + (l.val : ℝ) ^ 2)⁻¹ := sum_le_sum fun l _ => hterm l
        _ = 3 * ∑ l : Fin (n + 1), (a ^ 2 + (l.val : ℝ) ^ 2)⁻¹ := by rw [← mul_sum]
        _ ≤ 3 * (a⁻¹ ^ 2 + Real.pi / (2 * a)) :=
            mul_le_mul_of_nonneg_left (sum_inv_a_sq_add_l_sq ha (n + 1)) (by norm_num)
        _ ≤ 9 * eta m n * ((i.val : ℝ))⁻¹ := by
            have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi
            have hainv : a⁻¹ = eta m n * ((i.val : ℝ))⁻¹ := by
              dsimp [a]; rw [inv_div, div_eq_mul_inv]
            have hainv_le1 : a⁻¹ ≤ 1 := by
              rw [hainv]
              calc eta m n * ((i.val : ℝ))⁻¹ ≤ 1 * 1 :=
                    mul_le_mul hηle (inv_le_one_of_one_le₀ hi1) (by positivity) (by norm_num)
                _ = 1 := mul_one 1
            have hsq : a⁻¹ ^ 2 ≤ a⁻¹ := by nlinarith [inv_nonneg.mpr (le_of_lt ha)]
            have hpi : Real.pi < 4 := Real.pi_lt_four
            have hpi2 : Real.pi / (2 * a) = (Real.pi / 2) * a⁻¹ := by ring
            rw [hpi2]
            have h3 : 3 * (a⁻¹ ^ 2 + Real.pi / 2 * a⁻¹) ≤ 9 * a⁻¹ := by
              nlinarith [inv_nonneg.mpr (le_of_lt ha)]
            exact h3.trans_eq (by rw [hainv]; ring)
    calc ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun i => 0 < i.val),
          ∑ l : Fin (n + 1), (1 + p * lamB m n (i, l))⁻¹
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun i => 0 < i.val),
          9 * eta m n * ((i.val : ℝ))⁻¹ :=
          sum_le_sum fun i hi => hinner i (Finset.mem_filter.mp hi).2
      _ = 9 * eta m n * ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun i => 0 < i.val),
          ((i.val : ℝ))⁻¹ := by rw [← mul_sum]
      _ ≤ 9 * eta m n * (1 + Real.log (((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_fin_pos_le (m + 1) (by omega)) (by positivity)
      _ = 9 * eta m n * (1 + Real.log (h m)) := by
          have : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
          rw [this]
  linarith

/-- Point evaluation in the energy norm (`paper/strip.tex`: 79–80), for all `m ≤ n`:
`|v z| ≤ 2 √(5 + 9 η (1 + log h)) ‖v‖_+`. -/
theorem abs_le_pointEval_mul_plusNorm {m n : ℕ} (hmn : m ≤ n) (v : Box m n → ℝ) (z : Box m n) :
    |v z| ≤ 2 * Real.sqrt (5 + 9 * eta m n * (1 + Real.log (h m))) * plusNorm v := by
  have hv := prodCos_complete m n v z
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Box m n))
    (fun il => Real.sqrt (1 + p * lamB m n il) * uinner v (prodCos m n il))
    (fun il => (Real.sqrt (1 + p * lamB m n il))⁻¹ * prodCos m n il z)
  have h1 : (∑ il : Box m n,
      (Real.sqrt (1 + p * lamB m n il) * uinner v (prodCos m n il)) *
      ((Real.sqrt (1 + p * lamB m n il))⁻¹ * prodCos m n il z)) = v z := by
    rw [hv]
    refine sum_congr rfl fun il _ => ?_
    have hpos : 0 < 1 + p * lamB m n il := by
      have := lamB_nonneg m n il; unfold p; positivity
    have hne : Real.sqrt (1 + p * lamB m n il) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hne]
  have h2 : (∑ il : Box m n,
      (Real.sqrt (1 + p * lamB m n il) * uinner v (prodCos m n il)) ^ 2) ≤ plusNormSq v := by
    have heq : (∑ il : Box m n,
        (Real.sqrt (1 + p * lamB m n il) * uinner v (prodCos m n il)) ^ 2) =
        L2NormSq v + p * energyB v := by
      rw [← sum_prodCos_sq_eq_L2NormSq, energyB_eq_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun il _ => ?_
      have hpos : 0 ≤ 1 + p * lamB m n il := by
        have := lamB_nonneg m n il; unfold p; positivity
      rw [mul_pow, Real.sq_sqrt hpos]; ring
    rw [heq, plusNormSq]
    linarith [p_mul_energyB_le_energy v]
  have h3 : (∑ il : Box m n,
      ((Real.sqrt (1 + p * lamB m n il))⁻¹ * prodCos m n il z) ^ 2) ≤
      4 * (5 + 9 * eta m n * (1 + Real.log (h m))) := by
    calc ∑ il : Box m n, ((Real.sqrt (1 + p * lamB m n il))⁻¹ * prodCos m n il z) ^ 2
        ≤ ∑ il : Box m n, 4 * (1 + p * lamB m n il)⁻¹ := by
          refine sum_le_sum fun il _ => ?_
          have hpos : 0 ≤ 1 + p * lamB m n il := by
            have := lamB_nonneg m n il; unfold p; positivity
          rw [mul_pow, inv_pow, Real.sq_sqrt hpos]
          have hpc : (prodCos m n il z) ^ 2 ≤ 4 := by
            have := abs_prodCos_le m n il z
            rw [← sq_abs]; nlinarith [abs_nonneg (prodCos m n il z)]
          have hinv : 0 ≤ (1 + p * lamB m n il)⁻¹ := inv_nonneg.mpr hpos
          nlinarith
      _ = 4 * ∑ il : Box m n, (1 + p * lamB m n il)⁻¹ := by rw [← mul_sum]
      _ ≤ 4 * (5 + 9 * eta m n * (1 + Real.log (h m))) :=
          mul_le_mul_of_nonneg_left (sum_inv_one_add_p_lamB_le hmn) (by norm_num)
  rw [h1] at hcs
  have hnonneg2 : 0 ≤ ∑ il : Box m n,
      (Real.sqrt (1 + p * lamB m n il) * uinner v (prodCos m n il)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hnonneg3 : 0 ≤ 4 * (5 + 9 * eta m n * (1 + Real.log (h m))) := by
    have : 0 ≤ Real.log (h m) := Real.log_nonneg (h_ge_one m)
    have := eta_pos m n; positivity
  have hsq : (v z) ^ 2 ≤ (4 * (5 + 9 * eta m n * (1 + Real.log (h m)))) * plusNormSq v := by
    calc (v z) ^ 2
        ≤ (∑ il, (Real.sqrt (1 + p * lamB m n il) * uinner v (prodCos m n il)) ^ 2) *
          (∑ il, ((Real.sqrt (1 + p * lamB m n il))⁻¹ * prodCos m n il z) ^ 2) := hcs
      _ ≤ plusNormSq v * (4 * (5 + 9 * eta m n * (1 + Real.log (h m)))) :=
          mul_le_mul h2 h3 (sum_nonneg fun _ _ => sq_nonneg _) (plusNormSq_nonneg v)
      _ = (4 * (5 + 9 * eta m n * (1 + Real.log (h m)))) * plusNormSq v := mul_comm _ _
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((v z) ^ 2)
      ≤ Real.sqrt (4 * (5 + 9 * eta m n * (1 + Real.log (h m))) * plusNormSq v) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 4 * Real.sqrt (5 + 9 * eta m n * (1 + Real.log (h m))) *
          Real.sqrt (plusNormSq v) := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by norm_num)]
    _ = 2 * Real.sqrt (5 + 9 * eta m n * (1 + Real.log (h m))) * plusNorm v := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), plusNorm]

/-- On the paper range `1 ≤ n`, `m ≤ n^(3/5)`, `η (1 + log h) ≤ 7` uniformly. -/
theorem eta_mul_one_add_log_h_le {m n : ℕ} (hn : 1 ≤ n)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) :
    eta m n * (1 + Real.log (h m)) ≤ 7 := by
  have hh1 : 1 ≤ h m := h_ge_one m
  have hhpos : 0 < h m := h_pos m
  have hNpos : 0 < N n := N_pos n
  have hmn : m ≤ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hm.trans hpow
  have hη1 : eta m n ≤ 1 := eta_le_one hmn
  -- `log h = (3/2) log(h^(2/3)) ≤ (3/2) h^(2/3)`
  have hlog : Real.log (h m) ≤ (3 / 2 : ℝ) * (h m) ^ ((2 : ℝ) / 3) := by
    have hy : 0 < (h m) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hhpos _
    have h1 := Real.log_le_sub_one_of_pos hy
    rw [Real.log_rpow hhpos] at h1
    linarith
  -- `h m = m + 1 ≤ n^(3/5) + 1 ≤ 2 (N n)^(3/5)`
  have hh_le : h m ≤ 2 * (N n) ^ ((3 : ℝ) / 5) := by
    have hn_le_N : (n : ℝ) ≤ N n := by unfold N; linarith
    have hN1 : (1 : ℝ) ≤ N n := N_ge_one n
    have h1 : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (N n) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_N (by norm_num)
    have h2 : (1 : ℝ) ≤ (N n) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
    unfold h; linarith
  -- `(h m)^(5/3) ≤ 2^(5/3) * N n ≤ 4 * N n`
  have hpow : (h m) ^ ((5 : ℝ) / 3) ≤ 4 * N n := by
    calc (h m) ^ ((5 : ℝ) / 3)
        ≤ (2 * (N n) ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 3) :=
          Real.rpow_le_rpow (le_of_lt hhpos) hh_le (by norm_num)
      _ = (2 : ℝ) ^ ((5 : ℝ) / 3) * ((N n) ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ = (2 : ℝ) ^ ((5 : ℝ) / 3) * N n := by
          rw [← Real.rpow_mul (le_of_lt hNpos)]
          norm_num
      _ ≤ 4 * N n := by
          have h2 : (2 : ℝ) ^ ((5 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h2
          nlinarith
  have hprod : eta m n * Real.log (h m) ≤ 6 := by
    unfold eta
    calc h m / N n * Real.log (h m)
        ≤ h m / N n * ((3 / 2 : ℝ) * (h m) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (3 / 2 : ℝ) * (h m * (h m) ^ ((2 : ℝ) / 3)) / N n := by ring
      _ = (3 / 2 : ℝ) * (h m) ^ ((5 : ℝ) / 3) / N n := by
          congr 2
          rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hhpos, Real.rpow_one]
      _ ≤ (3 / 2 : ℝ) * (4 * N n) / N n := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
          linarith
      _ = 6 := by field_simp [ne_of_gt hNpos]; ring
  linarith

/-- Uniform point evaluation constant `C_pt = 17` on the paper range `1 ≤ n`, `m ≤ n^(3/5)`:
`|v z| ≤ 17 ‖v‖_+`. -/
def C_pt : ℝ := 17

theorem abs_le_C_pt_mul_plusNorm {m n : ℕ} (hn : 1 ≤ n)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) (v : Box m n → ℝ) (z : Box m n) :
    |v z| ≤ C_pt * plusNorm v := by
  have hmn : m ≤ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hm.trans hpow
  have h1 := abs_le_pointEval_mul_plusNorm hmn v z
  have h2 := eta_mul_one_add_log_h_le hn hm
  have h3 : 2 * Real.sqrt (5 + 9 * eta m n * (1 + Real.log (h m))) ≤ C_pt := by
    unfold C_pt
    have hsq : 5 + 9 * eta m n * (1 + Real.log (h m)) ≤ 68 := by linarith
    have hsqrt : Real.sqrt (5 + 9 * eta m n * (1 + Real.log (h m))) ≤ Real.sqrt 68 :=
      Real.sqrt_le_sqrt hsq
    have h68 : Real.sqrt 68 ≤ 17 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (plusNorm_nonneg v))

/-! ### Gram matrix of `u_k` and comparison with unshifted cosines (`paper/strip.tex`: 82–85) -/

theorem sum_b_eq_zero (m : ℕ) : ∑ a : Fin (m + 1), b m a.val = 0 := by
  have hrev : ∑ a : Fin (m + 1), b m a.val = ∑ a : Fin (m + 1), b m a.rev.val :=
    (Equiv.sum_comp Fin.revPerm (fun a : Fin (m + 1) => b m a.val)).symm
  have hneg : ∀ a : Fin (m + 1), b m a.rev.val = -b m a.val := by
    intro a
    unfold b
    rw [Fin.val_rev]
    have hle : a.val ≤ m := Nat.le_of_lt_succ a.isLt
    have hcast : ((m - a.val : ℕ) : ℝ) = (m : ℝ) - (a.val : ℝ) := Nat.cast_sub hle
    rw [Nat.add_sub_add_right, hcast]; ring
  simp_rw [hneg, sum_neg_distrib] at hrev
  linarith

theorem abs_b_le (m : ℕ) (a : Fin (m + 1)) : |b m a.val| ≤ h m / 4 := by
  unfold b h
  rw [abs_le]
  have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
  have ham : (a.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  constructor <;> linarith

/-- Second-order Taylor bound for `g(x) = modeFn k x * modeFn l x`:
`|g(x + d) - g(x) - g'(x) d| ≤ ((k + l) π)² d²`. -/
private theorem abs_modeFn_prod_taylor (k l : ℕ) (x : ℝ) :
    ∃ c₁ : ℝ, ∀ d : ℝ,
      |modeFn k (x + d) * modeFn l (x + d) - modeFn k x * modeFn l x - c₁ * d| ≤
        (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * d ^ 2 := by
  let g : ℝ → ℝ := fun t => modeFn k t * modeFn l t
  let g' : ℝ → ℝ := fun t =>
    (if k = 0 then 0 else -Real.sqrt 2 * ((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * t)) *
      modeFn l t +
    modeFn k t *
    (if l = 0 then 0 else -Real.sqrt 2 * ((l : ℝ) * Real.pi) * Real.sin ((l : ℝ) * Real.pi * t))
  let g'' : ℝ → ℝ := fun t =>
    (if k = 0 then 0 else -Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * Real.cos ((k : ℝ) * Real.pi * t)) *
      modeFn l t +
    2 * (if k = 0 then 0 else -Real.sqrt 2 * ((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * t)) *
      (if l = 0 then 0 else -Real.sqrt 2 * ((l : ℝ) * Real.pi) * Real.sin ((l : ℝ) * Real.pi * t)) +
    modeFn k t *
    (if l = 0 then 0 else -Real.sqrt 2 * ((l : ℝ) * Real.pi) ^ 2 * Real.cos ((l : ℝ) * Real.pi * t))
  refine ⟨g' x, fun d => ?_⟩
  have hdm : ∀ r : ℕ, ∀ t : ℝ,
      HasDerivAt (modeFn r)
        (if r = 0 then 0 else -Real.sqrt 2 * ((r : ℝ) * Real.pi) * Real.sin ((r : ℝ) * Real.pi * t)) t := by
    intro r t
    unfold modeFn
    split_ifs with hr
    · exact hasDerivAt_const t 1
    · have h1 : HasDerivAt (fun s => (r : ℝ) * Real.pi * s) ((r : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul ((r : ℝ) * Real.pi)
      have h2 := (Real.hasDerivAt_cos ((r : ℝ) * Real.pi * t)).comp t h1
      have h3 : HasDerivAt (fun s => Real.sqrt 2 * Real.cos ((r : ℝ) * Real.pi * s))
          (Real.sqrt 2 * (-Real.sin ((r : ℝ) * Real.pi * t) * ((r : ℝ) * Real.pi))) t :=
        h2.const_mul (Real.sqrt 2)
      convert h3 using 1; ring
  have hdm2 : ∀ r : ℕ, ∀ t : ℝ,
      HasDerivAt (fun s => if r = 0 then 0 else
          -Real.sqrt 2 * ((r : ℝ) * Real.pi) * Real.sin ((r : ℝ) * Real.pi * s))
        (if r = 0 then 0 else
          -Real.sqrt 2 * ((r : ℝ) * Real.pi) ^ 2 * Real.cos ((r : ℝ) * Real.pi * t)) t := by
    intro r t
    split_ifs with hr
    · exact hasDerivAt_const t 0
    · have h1 : HasDerivAt (fun s => (r : ℝ) * Real.pi * s) ((r : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul ((r : ℝ) * Real.pi)
      have h2 := (Real.hasDerivAt_sin ((r : ℝ) * Real.pi * t)).comp t h1
      have h3 : HasDerivAt
          (fun s => -Real.sqrt 2 * ((r : ℝ) * Real.pi) * Real.sin ((r : ℝ) * Real.pi * s))
          (-Real.sqrt 2 * ((r : ℝ) * Real.pi) *
            (Real.cos ((r : ℝ) * Real.pi * t) * ((r : ℝ) * Real.pi))) t :=
        h2.const_mul (-Real.sqrt 2 * ((r : ℝ) * Real.pi))
      convert h3 using 1; ring
  have hg1 : ∀ t, HasDerivAt g (g' t) t := fun t => (hdm k t).mul (hdm l t)
  have hg2 : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := (hdm2 k t).mul (hdm l t)
    have h2 := (hdm k t).mul (hdm2 l t)
    convert h1.add h2 using 1
    dsimp [g'']; ring
  have hg''_bound : ∀ t, |g'' t| ≤ 2 * (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 := by
    intro t
    have hm_le : ∀ r : ℕ, |modeFn r t| ≤ Real.sqrt 2 := by
      intro r; unfold modeFn; split_ifs
      · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)).trans (by simp)
    have hd1_le : ∀ r : ℕ,
        |if r = 0 then 0 else -Real.sqrt 2 * ((r : ℝ) * Real.pi) * Real.sin ((r : ℝ) * Real.pi * t)| ≤
        Real.sqrt 2 * ((r : ℝ) * Real.pi) := by
      intro r; split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2),
          abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) * Real.pi)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans (by simp)
    have hd2_le : ∀ r : ℕ,
        |if r = 0 then 0 else -Real.sqrt 2 * ((r : ℝ) * Real.pi) ^ 2 * Real.cos ((r : ℝ) * Real.pi * t)| ≤
        Real.sqrt 2 * ((r : ℝ) * Real.pi) ^ 2 := by
      intro r; split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2),
          abs_of_nonneg (by positivity : 0 ≤ ((r : ℝ) * Real.pi) ^ 2)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans (by simp)
    dsimp [g'']
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have ht1 : |(if k = 0 then 0 else -Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2 * Real.cos ((k : ℝ) * Real.pi * t)) *
        modeFn l t| ≤ 2 * ((k : ℝ) * Real.pi) ^ 2 := by
      rw [abs_mul]
      calc _ ≤ (Real.sqrt 2 * ((k : ℝ) * Real.pi) ^ 2) * Real.sqrt 2 :=
            mul_le_mul (hd2_le k) (hm_le l) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt 2 * Real.sqrt 2) * ((k : ℝ) * Real.pi) ^ 2 := by ring
        _ = 2 * ((k : ℝ) * Real.pi) ^ 2 := by rw [hsq2]
    have ht2 : |2 * (if k = 0 then 0 else -Real.sqrt 2 * ((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * t)) *
        (if l = 0 then 0 else -Real.sqrt 2 * ((l : ℝ) * Real.pi) * Real.sin ((l : ℝ) * Real.pi * t))| ≤
        4 * ((k : ℝ) * Real.pi) * ((l : ℝ) * Real.pi) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc _ ≤ 2 * (Real.sqrt 2 * ((k : ℝ) * Real.pi)) * (Real.sqrt 2 * ((l : ℝ) * Real.pi)) := by
            have h1 := mul_le_mul (hd1_le k) (hd1_le l) (abs_nonneg _) (by positivity)
            linarith
        _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * ((k : ℝ) * Real.pi) * ((l : ℝ) * Real.pi) := by ring
        _ = 4 * ((k : ℝ) * Real.pi) * ((l : ℝ) * Real.pi) := by rw [hsq2]; ring
    have ht3 : |modeFn k t *
        (if l = 0 then 0 else -Real.sqrt 2 * ((l : ℝ) * Real.pi) ^ 2 * Real.cos ((l : ℝ) * Real.pi * t))| ≤
        2 * ((l : ℝ) * Real.pi) ^ 2 := by
      rw [abs_mul]
      calc _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ((l : ℝ) * Real.pi) ^ 2) :=
            mul_le_mul (hm_le k) (hd2_le l) (abs_nonneg _) (Real.sqrt_nonneg 2)
        _ = (Real.sqrt 2 * Real.sqrt 2) * ((l : ℝ) * Real.pi) ^ 2 := by ring
        _ = 2 * ((l : ℝ) * Real.pi) ^ 2 := by rw [hsq2]
    refine (abs_add_three _ _ _).trans ?_
    nlinarith
  -- Cauchy mean value theorem for `φ(t) = g(t) - g(x) - g'(x)(t-x)` against `ψ(t) = (t-x)²`,
  -- which keeps the sharp factor `1/2` of the second-order Taylor remainder.
  by_cases hd : d = 0
  · subst hd; simp
  · let φ : ℝ → ℝ := fun t => g t - g x - g' x * (t - x)
    let ψ : ℝ → ℝ := fun t => (t - x) ^ 2
    have hφ : ∀ t, HasDerivAt φ (g' t - g' x) t := by
      intro t
      have h1 : HasDerivAt φ (g' t - 0 - g' x * (1 - 0)) t :=
        ((hg1 t).sub (hasDerivAt_const t (g x))).sub
        (((hasDerivAt_id t).sub (hasDerivAt_const t x)).const_mul (g' x))
      convert h1 using 1; ring
    have hψ : ∀ t, HasDerivAt ψ (2 * (t - x)) t := by
      intro t
      have h1 : HasDerivAt ψ (((2 : ℕ) : ℝ) * (t - x) ^ (2 - 1) * (1 - 0)) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t x)).pow 2
      convert h1 using 1; norm_num
    have hcauchy : ∃ c, ((x < c ∧ c < x + d) ∨ (x + d < c ∧ c < x)) ∧
        2 * (c - x) * (g (x + d) - g x - g' x * d) = (g' c - g' x) * d ^ 2 := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t => g' t - g' x)
          (by linarith : x + d < x) (fun t _ => (hφ t).continuousAt.continuousWithinAt)
          (fun t _ => hφ t) ψ (fun t => 2 * (t - x))
          (fun t _ => (hψ t).continuousAt.continuousWithinAt) (fun t _ => hψ t)
        refine ⟨c, Or.inr hc, ?_⟩
        dsimp [φ, ψ] at heq
        have h1 : x - x = 0 := sub_self x
        have h2 : x + d - x = d := by ring
        rw [h1, h2] at heq
        linarith
      · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t => g' t - g' x)
          (by linarith : x < x + d) (fun t _ => (hφ t).continuousAt.continuousWithinAt)
          (fun t _ => hφ t) ψ (fun t => 2 * (t - x))
          (fun t _ => (hψ t).continuousAt.continuousWithinAt) (fun t _ => hψ t)
        refine ⟨c, Or.inl hc, ?_⟩
        dsimp [φ, ψ] at heq
        have h1 : x - x = 0 := sub_self x
        have h2 : x + d - x = d := by ring
        rw [h1, h2] at heq
        linarith
    obtain ⟨c, hc, heq⟩ := hcauchy
    have hcx_ne : c - x ≠ 0 := by
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (sub_pos.mpr h1).ne'
      · exact (sub_neg.mpr h2).ne
    have hmvt_c : |g' c - g' x| ≤ 2 * (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * |c - x| := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mp hcx_ne) with hlt | hgt
      · obtain ⟨c₂, _, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' hlt
          (fun t _ => (hg2 t).continuousAt.continuousWithinAt) (fun t _ => hg2 t)
        have hsub : g' c - g' x = g'' c₂ * (c - x) := by
          rw [eq_div_iff (by linarith)] at hslope; linarith
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg''_bound c₂) (abs_nonneg _)
      · obtain ⟨c₂, _, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' hgt
          (fun t _ => (hg2 t).continuousAt.continuousWithinAt) (fun t _ => hg2 t)
        have hsub : g' c - g' x = g'' c₂ * (c - x) := by
          rw [eq_div_iff (by linarith)] at hslope; linarith
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg''_bound c₂) (abs_nonneg _)
    have hpos : 0 < 2 * |c - x| := mul_pos (by norm_num) (abs_pos.mpr hcx_ne)
    have hmul : (2 * |c - x|) * |g (x + d) - g x - g' x * d| ≤
        (2 * |c - x|) * ((((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * d ^ 2) := by
      have habs : (2 * |c - x|) * |g (x + d) - g x - g' x * d| = |g' c - g' x| * d ^ 2 := by
        calc (2 * |c - x|) * |g (x + d) - g x - g' x * d|
            = |2 * (c - x) * (g (x + d) - g x - g' x * d)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ = |(g' c - g' x) * d ^ 2| := by rw [heq]
          _ = |g' c - g' x| * d ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
      rw [habs]
      calc |g' c - g' x| * d ^ 2
          ≤ (2 * (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * |c - x|) * d ^ 2 :=
            mul_le_mul_of_nonneg_right hmvt_c (sq_nonneg d)
        _ = (2 * |c - x|) * ((((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * d ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul hpos

/-- Gram matrix bound for `u_k` (`paper/strip.tex`: 82–85):
for all `k, l < n + 1`, `|⟨u_k, u_l⟩ - δ_{kl}| ≤ ((k + l) π)² / 16 * η²`. -/
theorem abs_uinner_testFn_sub_delta_le (m n : ℕ) {k l : ℕ} (hk : k < n + 1) (hl : l < n + 1) :
    |uinner (testFn m n k) (testFn m n l) - (if k = l then 1 else 0)| ≤
      (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 / 16 * (eta m n) ^ 2 := by
  have hhpos : 0 < h m := h_pos m
  have hNpos : 0 < N n := N_pos n
  have hNcast : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
  -- Unshifted cosine orthogonality
  have horth : (N n)⁻¹ * ∑ j : Fin (n + 1),
      modeFn k (((j.val : ℝ) + 1 / 2) / N n) * modeFn l (((j.val : ℝ) + 1 / 2) / N n) =
      if k = l then 1 else 0 := by
    have h1 := cos1D_orthonormal (n + 1) ⟨k, hk⟩ ⟨l, hl⟩
    unfold cos1D at h1
    rw [hNcast] at h1
    have hiff : (⟨k, hk⟩ : Fin (n + 1)) = ⟨l, hl⟩ ↔ k = l := Fin.ext_iff
    simpa [hiff] using h1
  rw [← horth]
  -- For each `j`, pick `c₁ j` from `abs_modeFn_prod_taylor`
  choose c₁ hc₁ using fun j : Fin (n + 1) =>
    abs_modeFn_prod_taylor k l (((j.val : ℝ) + 1 / 2) / N n)
  -- Since `∑_a b m a = 0`, the linear term cancels
  have hdiff : uinner (testFn m n k) (testFn m n l) -
      (N n)⁻¹ * ∑ j : Fin (n + 1),
        modeFn k (((j.val : ℝ) + 1 / 2) / N n) * modeFn l (((j.val : ℝ) + 1 / 2) / N n) =
      (h m * N n)⁻¹ * ∑ j : Fin (n + 1), ∑ a : Fin (m + 1),
        (modeFn k (coord m n a.val j.val) * modeFn l (coord m n a.val j.val) -
          modeFn k (((j.val : ℝ) + 1 / 2) / N n) * modeFn l (((j.val : ℝ) + 1 / 2) / N n) -
          c₁ j * (b m a.val / N n)) := by
    unfold uinner testFn
    rw [Fintype.sum_prod_type, sum_comm]
    have hlin : ∀ j : Fin (n + 1), ∑ a : Fin (m + 1), c₁ j * (b m a.val / N n) = 0 := by
      intro j
      calc ∑ a : Fin (m + 1), c₁ j * (b m a.val / N n)
          = (c₁ j / N n) * ∑ a : Fin (m + 1), b m a.val := by
            rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [sum_b_eq_zero, mul_zero]
    simp_rw [sum_sub_distrib, hlin, sum_const_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hhcast : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    simp_rw [hhcast]
    rw [mul_sub, ← mul_sum]
    have hhne : h m ≠ 0 := ne_of_gt hhpos
    have hNne : N n ≠ 0 := ne_of_gt hNpos
    generalize (∑ j : Fin (n + 1), modeFn k (((j.val : ℝ) + 1 / 2) / N n) *
      modeFn l (((j.val : ℝ) + 1 / 2) / N n)) = S
    field_simp [hhne, hNne]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hhpos hNpos))]
  calc (h m * N n)⁻¹ * |∑ j : Fin (n + 1), ∑ a : Fin (m + 1), _|
      ≤ (h m * N n)⁻¹ * ∑ j : Fin (n + 1), ∑ a : Fin (m + 1),
          |modeFn k (coord m n a.val j.val) * modeFn l (coord m n a.val j.val) -
            modeFn k (((j.val : ℝ) + 1 / 2) / N n) * modeFn l (((j.val : ℝ) + 1 / 2) / N n) -
            c₁ j * (b m a.val / N n)| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (h m * N n)⁻¹ * ∑ j : Fin (n + 1), ∑ a : Fin (m + 1),
          (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 / 16 * (eta m n) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
        have hcoord : coord m n a.val j.val =
            ((j.val : ℝ) + 1 / 2) / N n + b m a.val / N n := by
          unfold coord; ring
        rw [hcoord]
        have h1 := hc₁ j (b m a.val / N n)
        have hb : (b m a.val / N n) ^ 2 ≤ (eta m n) ^ 2 / 16 := by
          have hab := abs_b_le m a
          have hdiv : |b m a.val / N n| ≤ eta m n / 4 := by
            rw [abs_div, abs_of_pos hNpos]; unfold eta
            rw [div_le_div_iff₀ hNpos (by positivity)]
            rw [div_mul_cancel₀ _ (ne_of_gt hNpos)]
            linarith
          rw [← sq_abs (b m a.val / N n)]
          nlinarith [abs_nonneg (b m a.val / N n), eta_pos m n]
        calc _ ≤ (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * (b m a.val / N n) ^ 2 := h1
          _ ≤ (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 * ((eta m n) ^ 2 / 16) :=
              mul_le_mul_of_nonneg_left hb (sq_nonneg _)
          _ = (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 / 16 * (eta m n) ^ 2 := by ring
    _ = (((k : ℝ) + (l : ℝ)) * Real.pi) ^ 2 / 16 * (eta m n) ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hhcast : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
        rw [hhcast, hNcast]
        field_simp [ne_of_gt hhpos, ne_of_gt hNpos]

/-- `L²` distance between shifted test function `u_l` and unshifted cosine `ψ_{0, l}`
(used in Section 3): `L2Norm (u_l - ψ_{0, l}) ≤ l π η`. -/
theorem L2Norm_testFn_sub_prodCos_le (m n : ℕ) (l : Fin (n + 1)) :
    L2Norm (fun z => testFn m n l.val z - prodCos m n (0, l) z) ≤
      (l.val : ℝ) * Real.pi * eta m n := by
  have hpt : ∀ z : Box m n, |testFn m n l.val z - prodCos m n (0, l) z| ≤
      (l.val : ℝ) * Real.pi * eta m n := by
    intro z
    have hpsi : prodCos m n (0, l) z = modeFn l.val (((z.2.val : ℝ) + 1 / 2) / N n) := by
      unfold prodCos cos1D modeFn
      simp only [Fin.val_zero, ↓reduceIte, one_mul]
      have hNcast : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
      rw [hNcast]
    rw [hpsi]
    unfold testFn
    by_cases hl : l.val = 0
    · simp [modeFn, hl]
    · unfold modeFn
      rw [if_neg hl, if_neg hl, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hlip := Real.abs_cos_sub_cos_le
        ((l.val : ℝ) * Real.pi * coord m n z.1.val z.2.val)
        ((l.val : ℝ) * Real.pi * (((z.2.val : ℝ) + 1 / 2) / N n))
      have hdiff : (l.val : ℝ) * Real.pi * coord m n z.1.val z.2.val -
          (l.val : ℝ) * Real.pi * (((z.2.val : ℝ) + 1 / 2) / N n) =
          (l.val : ℝ) * Real.pi * (b m z.1.val / N n) := by
        unfold coord; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l.val : ℝ) * Real.pi),
        abs_div, abs_of_pos (N_pos n)] at hlip
      have hb : |b m z.1.val| / N n ≤ eta m n / 4 := by
        unfold eta
        have := abs_b_le m z.1
        rw [div_le_div_iff₀ (N_pos n) (by positivity)]
        rw [div_mul_cancel₀ _ (ne_of_gt (N_pos n))]
        linarith
      have hsq2 : Real.sqrt 2 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt 2 * |Real.cos _ - Real.cos _|
          ≤ Real.sqrt 2 * ((l.val : ℝ) * Real.pi * (|b m z.1.val| / N n)) :=
            mul_le_mul_of_nonneg_left hlip (Real.sqrt_nonneg 2)
        _ ≤ Real.sqrt 2 * ((l.val : ℝ) * Real.pi * (eta m n / 4)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
            exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (Real.sqrt 2 / 4) * ((l.val : ℝ) * Real.pi * eta m n) := by ring
        _ ≤ 1 * ((l.val : ℝ) * Real.pi * eta m n) := by
            apply mul_le_mul_of_nonneg_right _ (by have := eta_pos m n; positivity)
            linarith
        _ = (l.val : ℝ) * Real.pi * eta m n := one_mul _
  unfold L2Norm L2NormSq uinner
  rw [Real.sqrt_le_left (by have := eta_pos m n; positivity)]
  have hsum : ∑ z : Box m n, (testFn m n l.val z - prodCos m n (0, l) z) *
      (testFn m n l.val z - prodCos m n (0, l) z) ≤
      (h m * N n) * ((l.val : ℝ) * Real.pi * eta m n) ^ 2 := by
    calc ∑ z : Box m n, (testFn m n l.val z - prodCos m n (0, l) z) *
          (testFn m n l.val z - prodCos m n (0, l) z)
        ≤ ∑ _z : Box m n, ((l.val : ℝ) * Real.pi * eta m n) ^ 2 := by
          refine sum_le_sum fun z _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
      _ = (h m * N n) * ((l.val : ℝ) * Real.pi * eta m n) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          have hh : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
          have hN : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
          rw [hh, hN]
  calc (h m * N n)⁻¹ * ∑ z : Box m n, _
      ≤ (h m * N n)⁻¹ * ((h m * N n) * ((l.val : ℝ) * Real.pi * eta m n) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt (mul_pos (h_pos m) (N_pos n))))
    _ = ((l.val : ℝ) * Real.pi * eta m n) ^ 2 := by
        field_simp [ne_of_gt (h_pos m), ne_of_gt (N_pos n)]

end
end ReflectedFiber.Applications.StripModes
