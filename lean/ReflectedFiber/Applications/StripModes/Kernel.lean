import ReflectedFiber.Applications.StripModes.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Recovering the discrete kernel on the strip (Chapter 53, Section 4)

Implements `paper/strip.tex` lines 108–118. The time is `t = s / N²` for an integer number of
steps `s`, restricted to a fixed interval `0 < t₀ ≤ t ≤ t₁`. All bounds are uniform in both states.

- `heatKernel m t x y = F_t(x, y) = 2 ∑_{k ≥ 1} e^{-ν_k t} cos(kπx) cos(kπy)`.
- `abs_highFreq_le`: the modes outside `0, …, J` contribute at most `C(t₀) N⁻³`.
- `abs_retained_term_le`: error of one retained mode, with a summable constant.
- `kernel_error`: explicit constant `kernelConst t₀ t₁` under `StripModeHyp`.
- `exists_kernel_error`: one constant for every `n ≥ 1` and `m ≤ n^(3/5)`.
- `exists_rowTV_error`, `exists_worstTV_error`: the induced total variation comparison.
-/

namespace ReflectedFiber.Applications.StripModes

open Finset Matrix
open ReflectedFiber.Applications.StripSpeed
open ReflectedFiber.Applications.StripResidual

noncomputable section

/-! ### Scalar estimates -/

/-- `(1 - x)^s` against `e^{-xs}` for `0 ≤ x ≤ 1/2`. -/
theorem abs_one_sub_pow_sub_exp_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (s : ℕ) :
    |(1 - x) ^ s - Real.exp (-(x * s))| ≤ Real.exp (-(x * s)) * (x ^ 2 * s) := by
  have hup : (1 - x) ^ s ≤ Real.exp (-(x * s)) := by
    have h := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) s
    rwa [← Real.exp_nat_mul, show (s : ℝ) * -x = -(x * s) by ring] at h
  have hone : Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x + x ^ 2)
    have hprod : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) := by
      have h1 : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
        have h2 : 0 ≤ x ^ 2 * ((1 - x) * (1 + x) ^ 2 / 2 - x) := by
          refine mul_nonneg (sq_nonneg x) ?_
          nlinarith [sq_nonneg (1 - x), mul_nonneg hx0 (sub_nonneg.mpr hx)]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hq (by linarith))
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr hprod
  have hlow : Real.exp (-(x * s)) * (1 - x ^ 2 * s) ≤ (1 - x) ^ s := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le hone s
    rw [← Real.exp_nat_mul, show (s : ℝ) * -(x + x ^ 2) = -(x * s) + -(x ^ 2 * s) by ring,
      Real.exp_add] at h
    exact (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le).trans h
  rw [abs_le]
  constructor
  · linarith
  · have : 0 ≤ Real.exp (-(x * s)) * (x ^ 2 * s) := by positivity
    linarith

/-- `|e^{-a} - e^{-b}| ≤ e^{-c} |a - b|` when `c ≤ a, b`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-c) * |a - b| := by
  have key : ∀ u v : ℝ, c ≤ u → u ≤ v →
      |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-c) * |u - v| := by
    intro u v hu huv
    have hmono : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h1 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.one_sub_le_exp_neg (v - u)
    calc Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
          rw [h1]; ring
      _ ≤ Real.exp (-u) * (v - u) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (-c) * (v - u) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by linarith)
      _ = Real.exp (-c) * -(u - v) := by ring
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a hb h

/-! ### The continuum kernel and a summable majorant -/

/-- The kernel `F_t(x, y) = 2 ∑_{k ≥ 1} e^{-ν_k t} cos(k π x) cos(k π y)`
(`paper/strip.tex`: 117), with the sum indexed by `k = j + 1`. -/
def heatKernel (m : ℕ) (t x y : ℝ) : ℝ :=
  2 * ∑' j : ℕ, Real.exp (-(nu m (j + 1) * t)) *
    Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x) * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * y)

/-- One term of `heatKernel` in the normalization `f_k = √2 cos(kπ·)`. -/
def heatTerm (m : ℕ) (t x y : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(nu m k * t)) * (modeFn k x * modeFn k y)

theorem heatKernel_eq_tsum (m : ℕ) (t x y : ℝ) :
    heatKernel m t x y = ∑' j : ℕ, heatTerm m t x y (j + 1) := by
  unfold heatKernel
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [heatTerm, modeFn, Nat.succ_ne_zero, ↓reduceIte]
  linear_combination (-(Real.exp (-(nu m (j + 1) * t)) *
    Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x) * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * y))) * h2

theorem abs_modeFn_le (k : ℕ) (x : ℝ) : |modeFn k x| ≤ Real.sqrt 2 := by
  unfold modeFn
  split_ifs
  · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- Majorant `(k + 1)^8 e^{10k - (3/4) t₀ k²}`. The factor `e^{10k}` pays for the powers of `N`
lost beyond the cutoff `J`. -/
def modeMajorant (t₀ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 8 * Real.exp (10 * (k : ℝ) - 3 / 4 * t₀ * (k : ℝ) ^ 2)

theorem modeMajorant_nonneg (t₀ : ℝ) (k : ℕ) : 0 ≤ modeMajorant t₀ k := by
  unfold modeMajorant; positivity

theorem summable_modeMajorant {t₀ : ℝ} (ht₀ : 0 < t₀) : Summable (modeMajorant t₀) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul 8 (zero_lt_one : (0 : ℝ) < 1))
  refine Summable.of_nonneg_of_le (modeMajorant_nonneg t₀) (fun k => ?_)
    (hs.mul_left (Real.exp (121 / (3 * t₀) + 1)))
  have hexp : 10 * (k : ℝ) - 3 / 4 * t₀ * (k : ℝ) ^ 2 ≤
      121 / (3 * t₀) + 1 + -1 * (((k + 1 : ℕ) : ℝ)) := by
    have h1 : 0 ≤ 3 / 4 * t₀ * ((k : ℝ) - 22 / (3 * t₀)) ^ 2 := by positivity
    have h2 : 3 / 4 * t₀ * ((k : ℝ) - 22 / (3 * t₀)) ^ 2 =
        3 / 4 * t₀ * (k : ℝ) ^ 2 - 11 * (k : ℝ) + 121 / (3 * t₀) := by
      field_simp; ring
    push_cast
    linarith
  unfold modeMajorant
  calc ((k : ℝ) + 1) ^ 8 * Real.exp (10 * (k : ℝ) - 3 / 4 * t₀ * (k : ℝ) ^ 2)
      ≤ ((k : ℝ) + 1) ^ 8 * (Real.exp (121 / (3 * t₀) + 1) *
          Real.exp (-1 * (((k + 1 : ℕ) : ℝ)))) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = Real.exp (121 / (3 * t₀) + 1) *
          (((k + 1 : ℕ) : ℝ) ^ 8 * Real.exp (-1 * (((k + 1 : ℕ) : ℝ)))) := by
        push_cast; ring

/-- `(k + 1)^8 e^{-ν_k t} e^{10k} ≤ modeMajorant t₀ k` for `t ≥ t₀`. -/
theorem pow_mul_exp_le_majorant (m k : ℕ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    ((k : ℝ) + 1) ^ 8 * (Real.exp (-(nu m k * t)) * Real.exp (10 * (k : ℝ))) ≤
      modeMajorant t₀ k := by
  unfold modeMajorant
  rw [← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h : 3 / 4 * (k : ℝ) ^ 2 * t₀ ≤ nu m k * t :=
    mul_le_mul (le_nu m k) ht ht₀.le (nu_nonneg m k)
  linarith

theorem abs_heatTerm_le (m k : ℕ) (t x y : ℝ) :
    |heatTerm m t x y k| ≤ 2 * Real.exp (-(nu m k * t)) := by
  unfold heatTerm
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul (abs_modeFn_le k x) (abs_modeFn_le k y) (abs_nonneg _) (Real.sqrt_nonneg 2)
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(nu m k * t))).le]

theorem abs_heatTerm_le_majorant (m k : ℕ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (x y : ℝ) :
    |heatTerm m t x y k| ≤ 2 * modeMajorant t₀ k := by
  refine (abs_heatTerm_le m k t x y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (pow_mul_exp_le_majorant m k ht₀ ht)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 8 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ Real.exp (10 * (k : ℝ)) := Real.one_le_exp (by positivity)
  have h3 := Real.exp_pos (-(nu m k * t))
  calc Real.exp (-(nu m k * t)) = 1 * (Real.exp (-(nu m k * t)) * 1) := by ring
    _ ≤ _ := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3.le) (by positivity) (by positivity)

theorem summable_majorant_succ {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Summable fun j : ℕ => modeMajorant t₀ (j + 1) :=
  (summable_nat_add_iff 1).mpr (summable_modeMajorant ht₀)

theorem summable_heatTerm (m : ℕ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (x y : ℝ) :
    Summable fun j : ℕ => heatTerm m t x y (j + 1) :=
  Summable.of_norm_bounded ((summable_majorant_succ ht₀).mul_left 2)
    fun j => abs_heatTerm_le_majorant m (j + 1) ht₀ ht x y

/-- `F_t` is bounded uniformly in `m`, the two points and `t ≥ t₀`. -/
theorem abs_heatKernel_le (m : ℕ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (x y : ℝ) :
    |heatKernel m t x y| ≤ 2 * ∑' j : ℕ, modeMajorant t₀ (j + 1) := by
  rw [heatKernel_eq_tsum, ← tsum_mul_left]
  exact tsum_of_norm_bounded (f := fun j : ℕ => heatTerm m t x y (j + 1))
    ((summable_majorant_succ ht₀).mul_left 2).hasSum
    fun j => abs_heatTerm_le_majorant m (j + 1) ht₀ ht x y

/-! ### High frequencies (`paper/strip.tex`: 109–111) -/

/-- `N ≤ e^{10(J + 1)}`, from `J = ⌊⌈log N⌉ / 10⌋`. -/
theorem N_le_exp_J (n : ℕ) : N n ≤ Real.exp (10 * ((J_cut n : ℝ) + 1)) := by
  rw [← Real.log_le_iff_le_exp (N_pos n)]
  have h1 : Real.log (N n) ≤ (K_cut n : ℝ) := Nat.le_ceil _
  have h2 : K_cut n ≤ 10 * (J_cut n + 1) := by unfold J_cut; omega
  have h3 : (K_cut n : ℝ) ≤ 10 * ((J_cut n : ℝ) + 1) := by exact_mod_cast h2
  exact h1.trans h3

theorem stepEig_pow_le_exp (m n s : ℕ) (i : Box m n) :
    stepEig m n i ^ s ≤ Real.exp (-(eigL m n i * ((s : ℝ) / (N n) ^ 2))) := by
  have h := pow_le_pow_left₀ (stepEig_nonneg m n i)
    (Real.one_sub_le_exp_neg (eigL m n i / (N n) ^ 2)) s
  rw [← Real.exp_nat_mul] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  ring

/-- Cauchy–Schwarz over any set of spectral indices whose multipliers are at most `c`. -/
theorem abs_spectral_sum_le {m n s : ℕ} (S : Finset (Box m n)) {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ i ∈ S, stepEig m n i ^ s ≤ c) (z w : Box m n) :
    |∑ i ∈ S, stepEig m n i ^ s * eigE m n i z * eigE m n i w| ≤ c * (h m * N n) := by
  calc |∑ i ∈ S, stepEig m n i ^ s * eigE m n i z * eigE m n i w|
      ≤ ∑ i ∈ S, |stepEig m n i ^ s * eigE m n i z * eigE m n i w| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, c * ((eigE m n i z ^ 2 + eigE m n i w ^ 2) / 2) := by
        refine sum_le_sum fun i hi => ?_
        rw [mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg (stepEig_nonneg m n i) s), abs_mul]
        refine mul_le_mul (hS i hi) ?_ (by positivity) hc
        nlinarith [sq_nonneg (|eigE m n i z| - |eigE m n i w|), sq_abs (eigE m n i z),
          sq_abs (eigE m n i w)]
    _ ≤ ∑ i : Box m n, c * ((eigE m n i z ^ 2 + eigE m n i w ^ 2) / 2) :=
        sum_le_univ_sum_of_nonneg fun i => by positivity
    _ = c * (h m * N n) := by
        rw [← mul_sum, ← sum_div, sum_add_distrib, sum_eigenbasis_sq, sum_eigenbasis_sq]
        ring

/-- Constant of the high-frequency bound. -/
def tailConst (t₀ : ℝ) : ℝ := Real.exp (50 + 1250 / t₀)

/-- The kernel after the modes `0, …, J` is at most `C(t₀) N⁻³`, in particular `o(N⁻²)`. -/
theorem abs_highFreq_le {m n s : ℕ} (H : StripModeHyp m n) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ (s : ℝ) / (N n) ^ 2) (z w : Box m n) :
    |∑ i ∈ (retainedIdx H)ᶜ, stepEig m n i ^ s * eigE m n i z * eigE m n i w| ≤
      tailConst t₀ * ((N n) ^ 3)⁻¹ := by
  set J : ℝ := (J_cut n : ℝ)
  have hN := N_pos n
  have hmul : ∀ i ∈ (retainedIdx H)ᶜ, stepEig m n i ^ s ≤ Real.exp (-(J ^ 2 / 2 * t₀)) := by
    intro i hi
    refine (stepEig_pow_le_exp m n s i).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact mul_le_mul (other_lam_ge H (Finset.mem_compl.mp hi)) ht ht₀.le (eigL_nonneg m n i)
  refine (abs_spectral_sum_le _ (Real.exp_pos _).le hmul z w).trans ?_
  have hhN : h m ≤ N n := by
    unfold h N; exact_mod_cast Nat.add_le_add_right H.hmn 1
  have hN5 : (N n) ^ 5 ≤ Real.exp (50 * (J + 1)) := by
    have h5 := pow_le_pow_left₀ hN.le (N_le_exp_J n) 5
    rw [← Real.exp_nat_mul] at h5
    refine h5.trans_eq (congrArg Real.exp ?_)
    push_cast; ring
  have hquad : 50 * (J + 1) + -(J ^ 2 / 2 * t₀) ≤ 50 + 1250 / t₀ := by
    have h1 : 0 ≤ t₀ / 2 * (J - 50 / t₀) ^ 2 := by positivity
    have h2 : t₀ / 2 * (J - 50 / t₀) ^ 2 = J ^ 2 / 2 * t₀ - 50 * J + 1250 / t₀ := by
      field_simp; ring
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hN 3)]
  calc Real.exp (-(J ^ 2 / 2 * t₀)) * (h m * N n) * (N n) ^ 3
      ≤ Real.exp (-(J ^ 2 / 2 * t₀)) * (N n * N n) * (N n) ^ 3 := by gcongr
    _ = (N n) ^ 5 * Real.exp (-(J ^ 2 / 2 * t₀)) := by ring
    _ ≤ Real.exp (50 * (J + 1)) * Real.exp (-(J ^ 2 / 2 * t₀)) := by gcongr
    _ ≤ tailConst t₀ := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hquad

/-! ### Retained modes (`paper/strip.tex`: 113–115) -/

theorem inv_N_le_delta (m n : ℕ) : (N n)⁻¹ ≤ delta m n := by
  unfold delta
  linarith [Real.rpow_nonneg (eta_pos m n).le ((3 : ℝ) / 2)]

theorem modeLam_mem {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    |modeLam H k hk - nu m k| ≤ 1 / 10 := by
  have hmem : modeIdx H k hk ∈ specIdx m n k := by
    rw [specIdx_eq_singleton H hk]; exact Finset.mem_singleton_self _
  simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

theorem abs_modePhi_le {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) (z : Box m n) :
    |modePhi H k hk z| ≤ 34 * ((k : ℝ) + 1) := by
  have hplus : plusNorm (modePhi H k hk) ≤ 2 * ((k : ℝ) + 1) := by
    have hsq : plusNormSq (modePhi H k hk) = 1 + modeLam H k hk := by
      have he : A_op m n (modePhi H k hk) = fun w => modeLam H k hk * modePhi H k hk w :=
        funext (modePhi_eigen H hk)
      have hl : uinner (modePhi H k hk) (modePhi H k hk) = 1 := modePhi_L2NormSq H hk
      rw [plusNormSq_eq_inner, he, uinner_smul_left, hl, mul_one]
    have hlam := (abs_le.mp (modeLam_mem H hk)).2
    unfold plusNorm
    rw [hsq, Real.sqrt_le_left (by positivity)]
    nlinarith [nu_le m k, Nat.cast_nonneg (α := ℝ) k]
  have h := abs_le_C_pt_mul_plusNorm H.hn H.hm (modePhi H k hk) z
  unfold C_pt at h
  linarith

/-- Constant of the retained-mode bound. -/
def retainedConst (t₁ : ℝ) : ℝ := Real.exp (t₁ / 10) * (2000000 * t₁ + 20000000)

/-- Error of the retained mode `k ≤ J`: replacing the multiplier, `λ_k` and `φ_k` costs at most
`C(t₁) (k + 1)^8 e^{-ν_k t} δ`. -/
theorem abs_retained_term_le {m n s : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n)
    {t₁ : ℝ} (ht1 : (s : ℝ) / (N n) ^ 2 ≤ t₁) (z w : Box m n) :
    |stepEig m n (modeIdx H k hk) ^ s * (modePhi H k hk z * modePhi H k hk w) -
        heatTerm m ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val) (coord m n w.1.val w.2.val) k| ≤
      retainedConst t₁ * ((k : ℝ) + 1) ^ 8 *
        Real.exp (-(nu m k * ((s : ℝ) / (N n) ^ 2))) * delta m n := by
  set t : ℝ := (s : ℝ) / (N n) ^ 2 with ht
  set K : ℝ := (k : ℝ) + 1 with hK
  set lam : ℝ := modeLam H k hk with hlam
  set E : ℝ := Real.exp (-(nu m k * t)) with hE
  have hN := N_pos n
  have hN1 := N_ge_one n
  have hδ := delta_pos m n
  have hEpos : 0 < E := Real.exp_pos _
  have hK1 : 1 ≤ K := by rw [hK]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht0 : 0 ≤ t := by positivity
  have hmem := abs_le.mp (modeLam_mem H hk)
  have hlam0 : 0 ≤ lam := eigL_nonneg m n _
  have hlam2 : lam ≤ 2 * K ^ 2 := by
    have := nu_le m k
    nlinarith [hmem.2, Nat.cast_nonneg (α := ℝ) k]
  -- multiplier against `e^{-λ t}`
  have hx : lam / (N n) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := nu_add_le_R_cut m n (by have := H.hK10; omega) hk
    linarith [H.hsmall_R, hmem.2]
  have hc : ∀ a, a = nu m k * t - t / 10 → Real.exp (-a) ≤ Real.exp (t₁ / 10) * E := by
    rintro a rfl
    rw [hE, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hclam : nu m k * t - t / 10 ≤ lam * t := by nlinarith [hmem.1]
  have hNinv : (N n ^ 2)⁻¹ ≤ delta m n := by
    refine le_trans ?_ (inv_N_le_delta m n)
    exact inv_anti₀ hN (by nlinarith)
  have hstep : |stepEig m n (modeIdx H k hk) ^ s - Real.exp (-(lam * t))| ≤
      Real.exp (t₁ / 10) * E * (4 * K ^ 4 * t * delta m n) := by
    have h1 := abs_one_sub_pow_sub_exp_le (by positivity : 0 ≤ lam / (N n) ^ 2) hx s
    have e1 : lam / (N n) ^ 2 * s = lam * t := by rw [ht]; ring
    have e2 : (lam / (N n) ^ 2) ^ 2 * s = lam ^ 2 * t * (N n ^ 2)⁻¹ := by rw [ht]; ring
    rw [e1, e2] at h1
    refine h1.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact (Real.exp_le_exp.mpr (neg_le_neg hclam)).trans (hc _ rfl)
    · have hsq : lam ^ 2 ≤ 4 * K ^ 4 := by
        have := pow_le_pow_left₀ hlam0 hlam2 2
        nlinarith
      gcongr
  -- `e^{-λ t}` against `e^{-ν t}`
  have hexp : |Real.exp (-(lam * t)) - E| ≤
      Real.exp (t₁ / 10) * E * (1600 * K ^ 5 * t * delta m n) := by
    have h1 := abs_exp_neg_sub_exp_neg_le hclam (by linarith : nu m k * t - t / 10 ≤ nu m k * t)
    refine h1.trans (mul_le_mul (hc _ rfl) ?_ (abs_nonneg _) (by positivity))
    rw [← sub_mul, abs_mul, abs_of_nonneg ht0]
    have h2 : |lam - nu m k| ≤ 1600 * K ^ 5 * delta m n := abs_modeLam_sub_nu_le H hk
    calc |lam - nu m k| * t ≤ 1600 * K ^ 5 * delta m n * t := mul_le_mul_of_nonneg_right h2 ht0
      _ = 1600 * K ^ 5 * t * delta m n := by ring
  have hmult : |stepEig m n (modeIdx H k hk) ^ s - E| ≤
      Real.exp (t₁ / 10) * E * (1604 * K ^ 5 * t₁ * delta m n) := by
    refine (abs_sub_le _ (Real.exp (-(lam * t))) _).trans ((add_le_add hstep hexp).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h45 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
    calc 4 * K ^ 4 * t * delta m n + 1600 * K ^ 5 * t * delta m n
        ≤ 4 * K ^ 5 * t * delta m n + 1600 * K ^ 5 * t * delta m n := by gcongr
      _ = 1604 * K ^ 5 * t * delta m n := by ring
      _ ≤ 1604 * K ^ 5 * t₁ * delta m n := by gcongr
  -- eigenfunctions
  have hφz := abs_modePhi_le H hk z
  have hφw := abs_modePhi_le H hk w
  have hdz : |modePhi H k hk z - testFn m n k z| ≤ 500000 * K ^ 7 * delta m n :=
    abs_modePhi_sub_testFn_le H hk z
  have hdw : |modePhi H k hk w - testFn m n k w| ≤ 500000 * K ^ 7 * delta m n :=
    abs_modePhi_sub_testFn_le H hk w
  have huw : |testFn m n k w| ≤ 2 * K := by
    have h1 : |testFn m n k w| ≤ Real.sqrt 2 := abs_modeFn_le k _
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hprod : |modePhi H k hk z * modePhi H k hk w - testFn m n k z * testFn m n k w| ≤
      18000000 * K ^ 8 * delta m n := by
    have e : modePhi H k hk z * modePhi H k hk w - testFn m n k z * testFn m n k w =
        modePhi H k hk z * (modePhi H k hk w - testFn m n k w) +
          (modePhi H k hk z - testFn m n k z) * testFn m n k w := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hφz hdw (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hdz huw (abs_nonneg _) (by positivity)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← hK]; ring
  have hφφ : |modePhi H k hk z * modePhi H k hk w| ≤ 1156 * K ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul hφz hφw (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← hK]; ring
  have ht1' : 0 ≤ t₁ := ht0.trans ht1
  have hexp1 : 1 ≤ Real.exp (t₁ / 10) := Real.one_le_exp (by positivity)
  have hsplit : stepEig m n (modeIdx H k hk) ^ s * (modePhi H k hk z * modePhi H k hk w) -
      heatTerm m t (coord m n z.1.val z.2.val) (coord m n w.1.val w.2.val) k =
      (stepEig m n (modeIdx H k hk) ^ s - E) * (modePhi H k hk z * modePhi H k hk w) +
        E * (modePhi H k hk z * modePhi H k hk w - testFn m n k z * testFn m n k w) := by
    unfold heatTerm testFn; rw [← hE]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul E, abs_of_pos hEpos]
  have hA := mul_le_mul hmult hφφ (abs_nonneg _) (by positivity)
  have hB := mul_le_mul_of_nonneg_left hprod hEpos.le
  refine (add_le_add hA hB).trans ?_
  have h78 : K ^ 7 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
  unfold retainedConst
  calc Real.exp (t₁ / 10) * E * (1604 * K ^ 5 * t₁ * delta m n) * (1156 * K ^ 2) +
        E * (18000000 * K ^ 8 * delta m n)
      = Real.exp (t₁ / 10) * E * delta m n * (1854224 * t₁) * K ^ 7 +
        1 * (E * delta m n * 18000000 * K ^ 8) := by ring
    _ ≤ Real.exp (t₁ / 10) * E * delta m n * (2000000 * t₁) * K ^ 8 +
        Real.exp (t₁ / 10) * (E * delta m n * 20000000 * K ^ 8) := by
        gcongr <;> norm_num
    _ = Real.exp (t₁ / 10) * (2000000 * t₁ + 20000000) * K ^ 8 * E * delta m n := by ring

/-! ### The kernel comparison (`paper/strip.tex`: 115–118) -/

/-- Constant of `kernel_error`. It depends only on the time interval. -/
def kernelConst (t₀ t₁ : ℝ) : ℝ :=
  tailConst t₀ + retainedConst t₁ * ∑' j : ℕ, modeMajorant t₀ (j + 1)

/-- The retained part of the spectral sum: mode `0` gives exactly `1`. -/
theorem retained_sum_eq {m n : ℕ} (H : StripModeHyp m n) (s : ℕ) (z w : Box m n) :
    ∑ i ∈ retainedIdx H, stepEig m n i ^ s * eigE m n i z * eigE m n i w =
      1 + ∑ j : Fin (J_cut n), stepEig m n (modeIdx H (j.val + 1) j.isLt) ^ s *
        (modePhi H (j.val + 1) j.isLt z * modePhi H (j.val + 1) j.isLt w) := by
  unfold retainedIdx
  rw [Finset.sum_image fun a _ b _ hab => Fin.ext (modeIdx_injective H _ _ hab)]
  have hterm : ∀ k : Fin (J_cut n + 1),
      stepEig m n (modeIdx H k.val (Nat.le_of_lt_succ k.isLt)) ^ s *
          eigE m n (modeIdx H k.val (Nat.le_of_lt_succ k.isLt)) z *
          eigE m n (modeIdx H k.val (Nat.le_of_lt_succ k.isLt)) w =
        stepEig m n (modeIdx H k.val (Nat.le_of_lt_succ k.isLt)) ^ s *
          (modePhi H k.val (Nat.le_of_lt_succ k.isLt) z *
            modePhi H k.val (Nat.le_of_lt_succ k.isLt) w) := by
    intro k; rw [modePhi_outer_eq, mul_assoc]
  rw [sum_congr rfl fun k _ => hterm k, Fin.sum_univ_succ]
  congr 1
  have h0 : stepEig m n (modeIdx H 0 (Nat.zero_le _)) = 1 := by
    have h : eigL m n (modeIdx H 0 (Nat.zero_le _)) = 0 := modeLam_zero H
    unfold stepEig; rw [h]; simp
  change stepEig m n (modeIdx H 0 (Nat.zero_le _)) ^ s *
    (modePhi H 0 (Nat.zero_le _) z * modePhi H 0 (Nat.zero_le _) w) = 1
  rw [h0, modePhi_zero, modePhi_zero]; simp

/-- Discrete kernel error with an explicit constant (`paper/strip.tex`: 115–118): for an integer
`s` with `t₀ ≤ s / N² ≤ t₁` and any two states,
`|h N P^s(z, w) - 1 - F_{s/N²}(x_z, x_w)| ≤ kernelConst t₀ t₁ * δ`. -/
theorem kernel_error {m n s : ℕ} (H : StripModeHyp m n) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (hlo : t₀ ≤ (s : ℝ) / (N n) ^ 2) (hhi : (s : ℝ) / (N n) ^ 2 ≤ t₁) (z w : Box m n) :
    |h m * N n * (P_box m n ^ s) z w - 1 -
        heatKernel m ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)
          (coord m n w.1.val w.2.val)| ≤ kernelConst t₀ t₁ * delta m n := by
  set t : ℝ := (s : ℝ) / (N n) ^ 2
  set x : ℝ := coord m n z.1.val z.2.val
  set y : ℝ := coord m n w.1.val w.2.val
  have hN := N_pos n
  have hδ := delta_pos m n
  have ht1 : 0 ≤ t₁ := ht₀.le.trans (hlo.trans hhi)
  have hR : 20000000 ≤ retainedConst t₁ := by
    unfold retainedConst
    have : 1 ≤ Real.exp (t₁ / 10) := Real.one_le_exp (by positivity)
    nlinarith
  let A : ℕ → ℝ := fun j => if hj : j + 1 ≤ J_cut n then
    stepEig m n (modeIdx H (j + 1) hj) ^ s *
      (modePhi H (j + 1) hj z * modePhi H (j + 1) hj w) else 0
  have hAsum : ∑ j : Fin (J_cut n), stepEig m n (modeIdx H (j.val + 1) j.isLt) ^ s *
      (modePhi H (j.val + 1) j.isLt z * modePhi H (j.val + 1) j.isLt w) = ∑' j, A j := by
    rw [tsum_eq_sum (s := Finset.range (J_cut n)), Finset.sum_range]
    · refine sum_congr rfl fun j _ => ?_
      have hj : j.val + 1 ≤ J_cut n := j.isLt
      simp only [A, dif_pos hj]
    · intro j hj
      exact dif_neg fun h => hj (Finset.mem_range.mpr h)
  have hAs : Summable A := summable_of_ne_finset_zero (s := Finset.range (J_cut n))
    fun j hj => dif_neg fun h => hj (Finset.mem_range.mpr h)
  have hbs := summable_heatTerm m ht₀ hlo x y
  have hterm : ∀ j, |A j - heatTerm m t x y (j + 1)| ≤
      retainedConst t₁ * delta m n * modeMajorant t₀ (j + 1) := by
    intro j
    have hmaj := pow_mul_exp_le_majorant m (j + 1) ht₀ hlo
    set k : ℝ := ((j + 1 : ℕ) : ℝ)
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    have hE := Real.exp_pos (-(nu m (j + 1) * t))
    have hE10 : 1 ≤ Real.exp (10 * k) := Real.one_le_exp (by positivity)
    have hk8 : 1 ≤ (k + 1) ^ 8 := one_le_pow₀ (by linarith)
    by_cases hj : j + 1 ≤ J_cut n
    · have hA : A j = _ := dif_pos hj
      rw [hA]
      refine (abs_retained_term_le H hj hhi z w).trans ?_
      calc retainedConst t₁ * (k + 1) ^ 8 * Real.exp (-(nu m (j + 1) * t)) * delta m n
          = retainedConst t₁ * delta m n *
              ((k + 1) ^ 8 * (Real.exp (-(nu m (j + 1) * t)) * 1)) := by ring
        _ ≤ retainedConst t₁ * delta m n *
              ((k + 1) ^ 8 * (Real.exp (-(nu m (j + 1) * t)) * Real.exp (10 * k))) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hmaj (by positivity)
    · have hA : A j = 0 := dif_neg hj
      rw [hA, zero_sub, abs_neg]
      refine (abs_heatTerm_le m (j + 1) t x y).trans ?_
      -- beyond the cutoff `N ≤ e^{10k}`, so `1 ≤ δ e^{10k}`
      have hNk : N n ≤ Real.exp (10 * k) := by
        refine (N_le_exp_J n).trans (Real.exp_le_exp.mpr ?_)
        have : (J_cut n : ℝ) + 1 ≤ k := by
          have h : J_cut n + 1 ≤ j + 1 := by omega
          have h' : ((J_cut n + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr h
          rwa [Nat.cast_add, Nat.cast_one] at h'
        linarith
      have hone : 1 ≤ delta m n * Real.exp (10 * k) := by
        calc (1 : ℝ) = (N n)⁻¹ * N n := (inv_mul_cancel₀ hN.ne').symm
          _ ≤ delta m n * Real.exp (10 * k) :=
              mul_le_mul (inv_N_le_delta m n) hNk hN.le hδ.le
      calc 2 * Real.exp (-(nu m (j + 1) * t))
          = 2 * 1 * (1 * (Real.exp (-(nu m (j + 1) * t)) * 1)) := by ring
        _ ≤ retainedConst t₁ * 1 * ((k + 1) ^ 8 * (Real.exp (-(nu m (j + 1) * t)) *
              (delta m n * Real.exp (10 * k)))) := by
            gcongr; linarith
        _ = retainedConst t₁ * delta m n *
              ((k + 1) ^ 8 * (Real.exp (-(nu m (j + 1) * t)) * Real.exp (10 * k))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmaj (by positivity)
  have hmain : |∑' j, A j - heatKernel m t x y| ≤
      retainedConst t₁ * (∑' j : ℕ, modeMajorant t₀ (j + 1)) * delta m n := by
    rw [heatKernel_eq_tsum, ← hAs.tsum_sub hbs]
    refine (tsum_of_norm_bounded (f := fun j : ℕ => A j - heatTerm m t x y (j + 1))
      ((summable_majorant_succ ht₀).mul_left
      (retainedConst t₁ * delta m n)).hasSum hterm).trans_eq ?_
    rw [tsum_mul_left]; ring
  have htail := abs_highFreq_le H ht₀ hlo z w
  have htail' : tailConst t₀ * ((N n) ^ 3)⁻¹ ≤ tailConst t₀ * delta m n := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine le_trans (inv_anti₀ hN ?_) (inv_N_le_delta m n)
    exact le_self_pow₀ (N_ge_one n) (by norm_num)
  have hexpand : h m * N n * (P_box m n ^ s) z w - 1 - heatKernel m t x y =
      (∑' j, A j - heatKernel m t x y) +
        ∑ i ∈ (retainedIdx H)ᶜ, stepEig m n i ^ s * eigE m n i z * eigE m n i w := by
    rw [h_mul_N_mul_P_box_pow, ← Finset.sum_add_sum_compl (retainedIdx H),
      retained_sum_eq H s z w, hAsum]
    ring
  rw [hexpand]
  refine (abs_add_le _ _).trans ((add_le_add hmain (htail.trans htail')).trans_eq ?_)
  unfold kernelConst; ring

/-- Discrete kernel error on the full paper range, with no smallness assumption: one constant
for every `n ≥ 1`, `m ≤ n^(3/5)`, integer `s` with `t₀ ≤ s / N² ≤ t₁`, and all pairs of states. -/
theorem exists_kernel_error {t₀ : ℝ} (ht₀ : 0 < t₀) (t₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      ∀ s : ℕ, t₀ ≤ (s : ℝ) / (N n) ^ 2 → (s : ℝ) / (N n) ^ 2 ≤ t₁ → ∀ z w : Box m n,
        |h m * N n * (P_box m n ^ s) z w - 1 -
          heatKernel m ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)
            (coord m n w.1.val w.2.val)| ≤ C * delta m n := by
  obtain ⟨N₀, hN₀⟩ := exists_stripModeHyp
  set S : ℝ := ∑' j : ℕ, modeMajorant t₀ (j + 1)
  have hS : 0 ≤ S := tsum_nonneg fun j => modeMajorant_nonneg t₀ _
  set V : ℝ := (N N₀ ^ 2 + 1 + 2 * S) * N N₀
  have hV : 0 < V := by have := N_pos N₀; positivity
  refine ⟨max (kernelConst t₀ t₁) V, lt_max_of_lt_right hV, ?_⟩
  intro n hn m hm s hlo hhi z w
  have hδ := delta_pos m n
  by_cases hbig : N₀ ≤ n
  · exact (kernel_error (hN₀ n hbig m hm) ht₀ hlo hhi z w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le)
    have hN := N_pos n
    have hNle : N n ≤ N N₀ := by
      unfold N; exact_mod_cast Nat.add_le_add_right (not_le.mp hbig).le 1
    have hmn : (m : ℝ) ≤ n := hm.trans <| by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 : ℝ) / 5 ≤ 1)
    have hhN : h m ≤ N n := by unfold h N; linarith
    have hP : |h m * N n * (P_box m n ^ s) z w| ≤ N N₀ ^ 2 := by
      rw [h_mul_N_mul_P_box_pow]
      refine (abs_spectral_sum_le univ zero_le_one
        (fun i _ => pow_le_one₀ (stepEig_nonneg m n i) (stepEig_le_one m n i)) z w).trans ?_
      have := h_pos m
      calc 1 * (h m * N n) ≤ 1 * (N N₀ * N N₀) := by
            have := N_pos N₀
            gcongr
            exact hhN.trans hNle
        _ = N N₀ ^ 2 := by ring
    have hF := abs_heatKernel_le m ht₀ hlo (coord m n z.1.val z.2.val) (coord m n w.1.val w.2.val)
    have hone : 1 ≤ N N₀ * delta m n := by
      calc (1 : ℝ) = N n * (N n)⁻¹ := (mul_inv_cancel₀ hN.ne').symm
        _ ≤ N N₀ * delta m n :=
            mul_le_mul hNle (inv_N_le_delta m n) (by positivity) (N_pos N₀).le
    have htri : ∀ a b : ℝ, |a - 1 - b| ≤ |a| + 1 + |b| := fun a b => by
      have h1 := abs_sub (a - 1) b
      have h2 := abs_sub a 1
      rw [abs_one] at h2
      linarith
    refine (htri _ _).trans ?_
    calc _ ≤ N N₀ ^ 2 + 1 + 2 * S := by linarith
      _ = (N N₀ ^ 2 + 1 + 2 * S) * 1 := (mul_one _).symm
      _ ≤ (N N₀ ^ 2 + 1 + 2 * S) * (N N₀ * delta m n) := by gcongr
      _ = V * delta m n := by ring

/-! ### Total variation comparison for Chapter 54 -/

/-- Total variation distance from uniform after `s` steps from `z`, in the form used by
`StripSpeed.time`. -/
def rowTV (m n s : ℕ) (z : Box m n) : ℝ :=
  1 / 2 * ∑ w : Box m n, |(P_box m n ^ s) z w - (Fintype.card (Box m n) : ℝ)⁻¹|

/-- Average of `|F_t(x, ·)| / 2` over the shifted midpoint grid of the strip. -/
def gridTV (m n : ℕ) (t x : ℝ) : ℝ :=
  1 / 2 * ((h m * N n)⁻¹ * ∑ w : Box m n, |heatKernel m t x (coord m n w.1.val w.2.val)|)

theorem card_box (m n : ℕ) : (Fintype.card (Box m n) : ℝ) = h m * N n := by
  simp [h, N]

/-- The mixing time of the `2 × 3` tables is the first time the worst `rowTV` is at most `1/4`. -/
theorem tableTime_eq {m n : ℕ} (hmn : m ≤ n) :
    tableTime hmn = sInf {s : ℕ | (⨆ z, rowTV m n s z) ≤ 1 / 4} := by
  letI := Fintype.ofEquiv _ (rectangle hmn).symm
  exact transport (rectangle hmn) (P_box m n) (tableP hmn) (P_box_eq_tableP hmn)

/-- A uniform kernel error passes to `rowTV`, uniformly in the initial state. -/
theorem abs_rowTV_sub_gridTV_le {m n s : ℕ} {t ε : ℝ} (z : Box m n)
    (hker : ∀ w : Box m n, |h m * N n * (P_box m n ^ s) z w - 1 -
      heatKernel m t (coord m n z.1.val z.2.val) (coord m n w.1.val w.2.val)| ≤ ε) :
    |rowTV m n s z - gridTV m n t (coord m n z.1.val z.2.val)| ≤ ε / 2 := by
  have hpos : 0 < h m * N n := mul_pos (h_pos m) (N_pos n)
  have hrow : rowTV m n s z =
      1 / 2 * ((h m * N n)⁻¹ * ∑ w : Box m n, |h m * N n * (P_box m n ^ s) z w - 1|) := by
    unfold rowTV
    rw [card_box, mul_sum (s := univ) (a := (h m * N n)⁻¹)]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [← abs_of_pos (inv_pos.mpr hpos), ← abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    congr 1
    rw [mul_sub, inv_mul_cancel_left₀ hpos.ne', mul_one]
  rw [hrow, gridTV, ← mul_sub, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hpos), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum : |∑ w : Box m n, (|h m * N n * (P_box m n ^ s) z w - 1| -
      |heatKernel m t (coord m n z.1.val z.2.val) (coord m n w.1.val w.2.val)|)| ≤
      h m * N n * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun w _ => (abs_abs_sub_abs_le_abs_sub _ _).trans (hker w)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, card_box]
  calc 1 / 2 * ((h m * N n)⁻¹ * _) ≤ 1 / 2 * ((h m * N n)⁻¹ * (h m * N n * ε)) := by gcongr
    _ = ε / 2 := by rw [inv_mul_cancel_left₀ hpos.ne']; ring

/-- Total variation comparison on the paper range, uniform in the initial state. -/
theorem exists_rowTV_error {t₀ : ℝ} (ht₀ : 0 < t₀) (t₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      ∀ s : ℕ, t₀ ≤ (s : ℝ) / (N n) ^ 2 → (s : ℝ) / (N n) ^ 2 ≤ t₁ → ∀ z : Box m n,
        |rowTV m n s z - gridTV m n ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)| ≤
          C * delta m n := by
  obtain ⟨C, hC, hker⟩ := exists_kernel_error ht₀ t₁
  refine ⟨C / 2, half_pos hC, fun n hn m hm s hlo hhi z => ?_⟩
  exact (abs_rowTV_sub_gridTV_le z (hker n hn m hm s hlo hhi z)).trans_eq (by ring)

/-- The same comparison for the worst initial state, the quantity inside `tableTime`. -/
theorem exists_worstTV_error {t₀ : ℝ} (ht₀ : 0 < t₀) (t₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      ∀ s : ℕ, t₀ ≤ (s : ℝ) / (N n) ^ 2 → (s : ℝ) / (N n) ^ 2 ≤ t₁ →
        |(⨆ z, rowTV m n s z) -
          ⨆ z : Box m n, gridTV m n ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)| ≤
          C * delta m n := by
  obtain ⟨C, hC, hrow⟩ := exists_rowTV_error ht₀ t₁
  refine ⟨C, hC, fun n hn m hm s hlo hhi => ?_⟩
  have hz := hrow n hn m hm s hlo hhi
  have hb1 : BddAbove (Set.range fun z => rowTV m n s z) := (Set.finite_range _).bddAbove
  have hb2 : BddAbove (Set.range fun z : Box m n =>
    gridTV m n ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)) := (Set.finite_range _).bddAbove
  rw [abs_le]
  constructor
  · have : (⨆ z : Box m n, gridTV m n ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)) ≤
        (⨆ z, rowTV m n s z) + C * delta m n :=
      ciSup_le fun z => by linarith [(abs_le.mp (hz z)).1, le_ciSup hb1 z]
    linarith
  · have : (⨆ z, rowTV m n s z) ≤
        (⨆ z : Box m n, gridTV m n ((s : ℝ) / (N n) ^ 2) (coord m n z.1.val z.2.val)) +
          C * delta m n :=
      ciSup_le fun z => by linarith [(abs_le.mp (hz z)).2, le_ciSup hb2 z]
    linarith

end
end ReflectedFiber.Applications.StripModes
