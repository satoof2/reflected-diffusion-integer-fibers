import ReflectedFiber.Consequences.NoCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import ReflectedFiber.Consequences.Prescribed.Midpoint

/-!
# Interval benchmark: existing first-mode results

These declarations connect the first cosine of the half-lazy rejected walk to the
spectral and scaling results already proved for the prescribed-start example.
The two inverse matrices below give the complete cosine expansion.
-/

namespace ReflectedFiber.Applications.Interval

open Matrix
open scoped BigOperators
open ReflectedFiber.Prescribed

/-- The first cosine is an eigenfunction for the rejected interval walk. -/
theorem first_mode (k : ℕ) :
    Test.segFamily.P k *ᵥ (fun w => mode k (idx w)) =
      lam k • (fun w => mode k (idx w)) :=
  P_mulVec_mode k

/-- The first cosine eigenvalue bounds the mean-zero spectrum. -/
theorem gap_upper (k : ℕ) :
    Precision.theta Test.segFamily k ≤ lam k :=
  theta_le_lam k

/-- The rescaled logarithmic first-mode decay has coefficient π²/4. -/
theorem first_mode_limit :
    Filter.Tendsto rho Filter.atTop (nhds (Real.pi ^ 2 / 4)) :=
  tendsto_rho

/-- The cosine with index `m` on the interval with `k + 2` states. -/
noncomputable def cosine (k m : ℕ) (j : ℤ) : ℝ :=
  Real.cos ((j + 1 / 2) * ((m : ℝ) * Real.pi / (k + 2)))

/-- Every cosine satisfies the eigenfunction equation, including both rejected steps. -/
theorem cosine_eigen (k m : ℕ) :
    Test.segFamily.P k *ᵥ (fun w => cosine k m (idx w)) =
      (1 / 2 + 1 / 2 * Real.cos ((m : ℝ) * Real.pi / (k + 2))) •
        (fun w => cosine k m (idx w)) := by
  let a : ℝ := (m : ℝ) * Real.pi / (k + 2)
  have hl : cosine k m (-1) = cosine k m 0 := by
    change Real.cos (((-1 : ℤ) : ℝ) + 1 / 2 |> fun x => x * a) =
      Real.cos (((0 : ℤ) : ℝ) + 1 / 2 |> fun x => x * a)
    push_cast
    rw [← Real.cos_neg ((0 + 1 / 2) * a)]
    congr 1
    ring
  have hr : cosine k m (k + 2) = cosine k m (k + 1) := by
    unfold cosine
    push_cast
    change Real.cos (((k : ℝ) + 2 + 1 / 2) * a) =
      Real.cos (((k : ℝ) + 1 + 1 / 2) * a)
    calc
      _ = Real.cos (-(((k : ℝ) + 1 + 1 / 2) * a) + m * (2 * Real.pi)) := by
        congr 1
        dsimp [a]
        field_simp <;> ring
      _ = _ := by rw [Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  funext z
  rw [P_mulVec hl hr]
  simp only [cosine, Int.cast_add, Int.cast_sub, Int.cast_one, Pi.smul_apply, smul_eq_mul]
  change 1 / 2 * Real.cos ((↑(idx z) + 1 / 2) * a) +
    1 / 4 * (Real.cos ((↑(idx z) + 1 + 1 / 2) * a) +
      Real.cos ((↑(idx z) - 1 + 1 / 2) * a)) = _
  rw [show (↑(idx z) + 1 + 1 / 2) * a = (↑(idx z) + 1 / 2) * a + a by ring,
      show (↑(idx z) - 1 + 1 / 2) * a = (↑(idx z) + 1 / 2) * a - a by ring,
      Real.cos_add, Real.cos_sub]
  change _ = (1 / 2 + 1 / 2 * Real.cos a) * Real.cos ((↑(idx z) + 1 / 2) * a)
  ring

theorem theta_eq_first (k : ℕ) : Precision.theta Test.segFamily k = lam k := by
  classical
  have hc : 1 < Test.segFamily.card k := by rw [card_seg]; omega
  obtain ⟨hθ, _, _, hbound⟩ := Precision.gap hc
  let f := fun z : Test.segFamily.State k => mode k (idx z)
  have hf : Test.segFamily.P k *ᵥ f = lam k • f := P_mulVec_mode k
  have hs : ∑ z, (Test.segFamily.P k *ᵥ f) z = ∑ z, f z := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => by
      rw [← Finset.sum_mul, Profile.sum_P_col, one_mul]
  rw [hf] at hs
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
  have hz : ∑ z, f z = 0 := by
    have he : (lam k - 1) * ∑ z, f z = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (lam_lt_one k).ne)
  let z₀ := st k 0 (Nat.zero_le _)
  have hp : 0 < f z₀ := by
    change 0 < mode k (idx (st k 0 (Nat.zero_le _)))
    rw [idx_st]
    simp only [mode, Nat.cast_zero, mul_zero, zero_add, mul_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hneg : -(Real.pi / 2) < 0 := by linarith [Real.pi_pos]
      exact hneg.trans_le (by positivity)
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hk]
  have hnorm : 0 < ∑ z, f z ^ 2 :=
    (sq_pos_of_pos hp).trans_le (Finset.single_le_sum
      (f := fun z => f z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ z₀))
  have hb := hbound f hz
  rw [hf] at hb
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at hb
  have hsq := le_of_mul_le_mul_right hb hnorm
  exact (theta_le_lam k).antisymm (by nlinarith [half_le_lam k])

theorem inverse_scaled_first_gap :
    Filter.Tendsto (fun k => ((Test.segFamily.scale k : ℝ) ^ 2 * (1 - lam k))⁻¹)
      Filter.atTop (nhds (4 / Real.pi ^ 2)) := by
  simpa only [inv_div] using tendsto_lam.inv₀ (by positivity : Real.pi ^ 2 / 4 ≠ 0)

theorem relaxation_limit :
    Filter.Tendsto (fun k =>
      ((Test.segFamily.scale k : ℝ) ^ 2 * (1 - Precision.theta Test.segFamily k))⁻¹)
      Filter.atTop (nhds (4 / Real.pi ^ 2)) := by
  simpa only [theta_eq_first] using inverse_scaled_first_gap

open Test
noncomputable section

def wave (k m : ℕ) (z : segFamily.State k) := cosine k m (idx z)
def rate (k m : ℕ) := 1 / 2 + 1 / 2 * Real.cos ((m : ℝ) * Real.pi / (k + 2))

private theorem eig (k m : ℕ) :
    segFamily.P k *ᵥ wave k m = rate k m • wave k m := cosine_eigen k m

private theorem angle_lt (k m : ℕ) (h : m < k + 2) :
    (m : ℝ) * Real.pi / (k + 2) < Real.pi := by
  rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos

theorem rate_strict (k : ℕ) : StrictAnti (fun m : Fin (k+2) => rate k m) := by
  intro i j h
  have h' : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from h)
  dsimp only [rate]
  gcongr
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (angle_lt k j j.isLt).le
    (by gcongr)

private theorem orth (k m n : ℕ) (h : rate k m ≠ rate k n) :
    wave k m ⬝ᵥ wave k n = 0 := by
  have ht : (segFamily.P k)ᵀ = segFamily.P k := by
    ext i j
    exact segData.P_comm j i
  have he := dotProduct_mulVec (wave k m) (segFamily.P k) (wave k n)
  rw [eig, ← ht, vecMul_transpose, eig, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at he
  exact (mul_eq_zero.mp (show (rate k m - rate k n) * (wave k m ⬝ᵥ wave k n) = 0
    by rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr h)

theorem normalization (k m : ℕ) (hp : 0 < m) (hm : m < k+2) :
    ∑ z, wave k m z ^ 2 = ((k : ℝ)+2)/2 := by
  have hn : rate k (2*m) ≠ rate k 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity) (angle_lt k m hm)
    unfold rate
    push_cast
    rw [zero_mul, zero_div, Real.cos_zero,
      show 2 * (m : ℝ) * Real.pi / (k + 2) = 2 * (m * Real.pi / (k + 2)) by ring,
      Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (m * Real.pi / (k + 2)), sq_pos_of_pos hs]
  have hz := orth k (2*m) 0 hn
  have h0 : ∀ z, wave k 0 z = 1 := by simp [wave, cosine]
  have hd (z : segFamily.State k) : wave k (2*m) z = 2 * wave k m z ^ 2 - 1 := by
    unfold wave cosine
    rw [← Real.cos_two_mul]
    push_cast
    congr 1
    ring
  have hc : Fintype.card (segFamily.State k) = k+2 := card_seg k
  simp only [dotProduct, hd, h0, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at hz
  linarith

def synthesis (k : ℕ) : Matrix (segFamily.State k) (Fin (k+2)) ℝ :=
  Matrix.of fun z m => wave k m z

def analysisMatrix (k : ℕ) : Matrix (Fin (k+2)) (segFamily.State k) ℝ :=
  Matrix.of fun m z => ((if m.val = 0 then 1 else 2) / ((k : ℝ)+2)) * wave k m z

theorem cosine_basis (k : ℕ) :
    analysisMatrix k * synthesis k = 1 ∧ synthesis k * analysisMatrix k = 1 := by
  classical
  have hc : Fintype.card (segFamily.State k) = k+2 := card_seg k
  have e := Fintype.equivOfCardEq (show Fintype.card (Fin (k+2)) =
    Fintype.card (segFamily.State k) by rw [hc, Fintype.card_fin])
  suffices h : analysisMatrix k * synthesis k = 1 from
    ⟨h, (Matrix.mul_eq_one_comm_of_equiv e).mp h⟩
  ext i j
  simp only [Matrix.mul_apply, analysisMatrix, synthesis, of_apply, mul_assoc,
    ← Finset.mul_sum, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, ← sq]
    by_cases hi : i.val = 0
    · simp [hi, wave, cosine, hc]
      field_simp
    · rw [ite_eq_right hi, normalization k i (Nat.pos_of_ne_zero hi) i.isLt]
      field_simp
  · rw [ite_eq_right hij, show ∑ z, wave k i z * wave k j z = 0 from
      orth k i j ((rate_strict k).injective.ne hij), mul_zero]

theorem density (k l : ℕ) (i j : segFamily.State k) :
    ((k : ℝ)+2) * (segFamily.P k ^ l) i j =
    ∑ m : Fin (k+2), (if m.val = 0 then 1 else 2) * rate k m ^ l *
      wave k m i * wave k m j := by
  have hp (m : ℕ) : (segFamily.P k ^ l) *ᵥ wave k m = rate k m ^ l • wave k m := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, eig, smul_smul, pow_succ]
  conv_lhs => rw [← Matrix.mul_one (segFamily.P k ^ l), ← (cosine_basis k).2,
    ← Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have he : ((segFamily.P k ^ l) * synthesis k) i m = rate k m ^ l * wave k m i :=
    congrFun (hp m) i
  rw [he, analysisMatrix, of_apply]
  field_simp

end

#check rate_strict
#print axioms rate_strict
#check normalization
#print axioms normalization
#check cosine_basis
#print axioms cosine_basis
#check density
#print axioms density
#print axioms theta_eq_first
#print axioms relaxation_limit
#print axioms cosine_eigen
#print axioms inverse_scaled_first_gap

#print axioms first_mode
#print axioms gap_upper
#print axioms first_mode_limit

noncomputable section
open intervalIntegral

def series (t v : ℝ) := ∑' n : ℕ,
  Real.exp (-(Real.pi^2*t/4) * ((n:ℝ)+1)^2) * Real.cos (v * ((n:ℝ)+1) * Real.pi)

theorem series_cont {t : ℝ} (ht : 0 < t) : Continuous (series t) := by
  unfold series
  let c := Real.pi^2*t/4
  have hc : 0 < c := by unfold c; positivity
  apply continuous_tsum (u := fun n : ℕ => Real.exp (-c) ^ n) (by intro n; fun_prop)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  intro n v
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
  apply Real.exp_le_exp.mpr
  change -c * _ ≤ _
  rw [mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonpos_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)

def distance (t u : ℝ) := ∫ v in (0:ℝ)..1, |series t (u-v) + series t (u+v)| / 2

set_option maxHeartbeats 600000 in
theorem endpoint {t : ℝ} (ht : 0 < t) (u : ℝ) :
    distance t u ≤ distance t 0 ∧ distance t 0 = ∫ v in (0:ℝ)..1, |series t v| := by
  have he (v : ℝ) : series t (-v) = series t v := by simp [series]
  have h0 : distance t 0 = ∫ v in (0:ℝ)..1, |series t v| := by
    unfold distance
    simp only [zero_sub, he, zero_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    funext x
    ring
  refine ⟨?_, h0⟩
  let f := fun x => |series t x|
  have hf : Continuous f := (series_cont ht).abs
  have hp : Function.Periodic f 2 := by
    intro x
    change |series t (x+2)| = |series t x|
    unfold series
    apply congrArg (abs : ℝ → ℝ)
    apply tsum_congr
    intro n
    rw [show (x+2)*((n:ℝ)+1)*Real.pi = x*(n+1)*Real.pi + ↑(n+1:ℕ)*(2*Real.pi) by
          push_cast; ring, Real.cos_add_nat_mul_two_pi]
  have hs (a : ℝ) :
      (∫ x in (0:ℝ)..1, (f (a-x) + f (a+x))/2) = (∫ x in a-1..a-1+2, f x)/2 := by
    rw [integral_div, integral_add (by exact (show Continuous (fun x => f (a-x)) by fun_prop).intervalIntegrable _ _)
      (by exact (show Continuous (fun x => f (a+x)) by fun_prop).intervalIntegrable _ _),
      integral_comp_sub_left, integral_comp_add_left, sub_zero, add_zero,
      integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      show a-1+2=a+1 by ring]
  have hc := series_cont ht
  unfold distance
  calc
    _ ≤ ∫ x in (0:ℝ)..1, (f (u-x) + f (u+x))/2 := by
      apply integral_mono (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ = ∫ x in (0:ℝ)..1, (f (0-x) + f (0+x))/2 := by
      rw [hs, hs, hp.intervalIntegral_add_eq (u-1) (0-1)]
    _ = _ := by simp only [f, zero_sub, zero_add, he, ← two_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]

end

#check series_cont
#print axioms series_cont
#check endpoint
#print axioms endpoint

open Contract Test Prescribed Body Filter Topology
noncomputable section

private theorem heat_exists : ∃ q : ℝ → segLimit.V → segLimit.V → ℝ,
    (KernelLimit segLimit q ∧ ∃ C, IsHeatKernel segLimit.body C q) ∧ ProfileLimit segLimit q ∧ StrictProfile segLimit.body q ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      0 < Body.mixTime segLimit.body q ε ∧
      Body.worstTV segLimit.body q (Body.mixTime segLimit.body q ε) = ε ∧
      Tendsto (fun k => (segFamily.mixTime k ε : ℝ) / (segFamily.scale k : ℝ)^2)
        atTop (𝓝 (Body.mixTime segLimit.body q ε)) := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA segLimit segLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel segLimit.isCompact_body
    (Profile.convex_body segLimit) (Columns.interior_nonempty segLimit) hC.toIsPosDef
  have hp := Prescribed.kernelProperties segLimit segLabels hC hq
  have hk := Kernel.kernelLimit segLimit segLabels hC hq
  refine ⟨q, ⟨hk, C, hq⟩, Profile.profileLimit hq hp hk, Profile.strictProfile_body hq hp, ?_⟩
  intro ε h0 h1
  have hs := NoCutoff.mixTime_spec hq hp h0 h1
  exact ⟨hs.1, hs.2, NoCutoff.tendsto_mixTime hq hp hk h0 h1⟩

def heat := heat_exists.choose
def H := Body.mixTime segLimit.body heat

theorem uniform_kernel : KernelLimit segLimit heat := heat_exists.choose_spec.1.1
theorem uniform_profile : ProfileLimit segLimit heat := heat_exists.choose_spec.2.1

theorem H_unique {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < H ε ∧ Body.worstTV segLimit.body heat (H ε) = ε ∧
    ∀ t : ℝ, 0 < t → Body.worstTV segLimit.body heat t = ε → t = H ε := by
  obtain ⟨hp, he, -⟩ := heat_exists.choose_spec.2.2.2 ε h0 h1
  exact ⟨hp, he, fun t ht ht' =>
    heat_exists.choose_spec.2.2.1.1.injOn ht hp (ht'.trans he.symm)⟩

theorem mixing_limit {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (segFamily.mixTime k ε : ℝ) / (segFamily.scale k : ℝ)^2)
      atTop (𝓝 (H ε)) := (heat_exists.choose_spec.2.2.2 ε h0 h1).2.2

end

#check uniform_kernel
#print axioms uniform_kernel
#check uniform_profile
#print axioms uniform_profile
#check H_unique
#print axioms H_unique
#check mixing_limit
#print axioms mixing_limit

open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 800000

private theorem scale_lim : Tendsto (fun k => (segFamily.scale k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp segFamily.tendsto_scale

private theorem scale_eq (k : ℕ) : (segFamily.scale k : ℝ) = k + 1 := by
  change ((k + 1 : ℕ) : ℝ) = _
  simp

private theorem inv_lim : Tendsto (fun k : ℕ => (1:ℝ) / (k + 2)) atTop (𝓝 0) := by
  simp only [one_div]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
    (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop

private theorem clock_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (segFamily.clock k t : ℝ) / (segFamily.scale k : ℝ)^2)
      atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp ((tendsto_pow_atTop two_ne_zero).comp scale_lim)

private theorem gap_sin (k m : ℕ) :
    1 - rate k m = Real.sin ((m:ℝ)*Real.pi/2 * (1/(k+2))) ^ 2 := by
  unfold rate
  rw [show (m:ℝ)*Real.pi/(k+2) = 2*((m:ℝ)*Real.pi/2 * (1/(k+2))) by ring,
    Real.cos_two_mul, Real.cos_sq']
  ring

private theorem multiplier {t : ℝ} (ht : 0 < t) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k => rate k m ^ segFamily.clock k t) atTop
      (𝓝 (Real.exp (-(Real.pi^2*t/4)*(m:ℝ)^2))) := by
  let a := (m:ℝ)*Real.pi/2
  have hz : Tendsto (fun k : ℕ => a * (1/((k:ℝ)+2))) atTop (𝓝 0) := by
    simpa using inv_lim.const_mul a
  have hs := (Real.continuous_sinc.tendsto 0).comp hz
  rw [Real.sinc_zero] at hs
  have hg : Tendsto (fun k => (segFamily.scale k : ℝ)^2 * (1-rate k m)) atTop
      (𝓝 (a^2)) := by
    have h := ((((tendsto_const_nhds (x := (1:ℝ))).sub inv_lim).mul_const a).mul hs).pow 2
    simp only [sub_zero, one_mul, mul_one, Function.comp_def] at h
    refine h.congr fun k => ?_
    have ha : 0 < a := by unfold a; positivity
    rw [Real.sinc_of_ne_zero (by positivity), scale_eq, gap_sin]
    unfold a
    field_simp
    ring
  have hr := Precision.tendsto_rate_of segFamily.scale_cast_pos scale_lim hg
  have h := ((hr.neg.mul (clock_lim ht))).rexp
  rw [show -(a^2)*t = -(Real.pi^2*t/4)*(m:ℝ)^2 by unfold a; ring] at h
  refine h.congr' ?_
  have hc := (Real.continuous_cos.tendsto 0).comp hz
  rw [Real.cos_zero] at hc
  filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one)] with k hk
  have hL := segFamily.scale_cast_pos k
  have hp : 0 < rate k m := by
    rw [show rate k m = Real.cos (a*(1/((k:ℝ)+2)))^2 by
      unfold a; rw [Real.cos_sq']; linarith [gap_sin k m]]
    exact pow_pos hk _
  rw [mul_div_cancel_left₀ _ (by positivity), sub_sub_cancel]
  conv_rhs => rw [← Real.exp_log hp, ← Real.exp_nat_mul]
  congr 1
  field_simp

def coord : segLimit.V ≃L[ℝ] ℝ := by
  let e : segLimit.V ≃ₗ[ℝ] ℝ := {
    toFun := fun x => x.val 0
    invFun := fun u => u • (⟨segPoint 1, segLimit.K_subset_V ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ : segLimit.V)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    right_inv := by intro u; change u * (1:ℝ) = u; ring
    left_inv := by
      intro x
      apply Subtype.ext
      change x.val 0 • segPoint 1 = x.val
      rcases x with ⟨x,hx⟩
      change x 0 • segPoint 1 = x
      change x ∈ Submodule.span ℝ segLimit.K at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, -, rfl⟩ := hy
        ext j
        fin_cases j <;> simp [segPoint]
      | zero => simp
      | add x y _ _ hx hy => simp [add_smul, hx, hy]
      | smul a x _ hx => simp [mul_smul, hx] }
  exact e.toContinuousLinearEquiv

private theorem coord_symm (u : ℝ) : (coord.symm u).val = segPoint u := by
  change u • segPoint 1 = _
  ext j
  fin_cases j <;> simp [segPoint]

private theorem body_eq : segLimit.body = coord ⁻¹' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, he⟩
    change x.val 0 ∈ Icc (0:ℝ) 1
    rw [← he]
    exact hu
  · intro hx
    exact ⟨coord x, hx, by rw [← coord_symm, coord.symm_apply_apply]⟩

private theorem coord_vol :
    (vol segLimit.body).map coord = volume.restrict (Icc 0 1) := by
  have hm := coord.continuous.measurable
  have hhaar : ((volume : Measure segLimit.V).map coord).IsAddHaarMeasure :=
    coord.toContinuousAddEquiv.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure segLimit.V).map coord) volume
  rw [← Measure.coe_nnreal_smul] at h
  obtain ⟨c,hc⟩ : ∃ c : ENNReal, (vol segLimit.body).map coord =
      c • volume.restrict (Icc 0 1) := by
    unfold vol ProbabilityTheory.cond
    rw [Measure.map_smul _ hm.aemeasurable, body_eq,
      ← Measure.restrict_map hm measurableSet_Icc, h, Measure.restrict_smul, smul_smul]
    exact ⟨_, rfl⟩
  have hp := isProbabilityMeasure_vol segLimit.isCompact_body (Columns.interior_nonempty segLimit)
  have ht := congrArg (fun μ : Measure ℝ => μ univ) hc
  simp [Measure.map_apply hm, Real.volume_Icc] at ht
  rw [hc, ← ht, one_smul]

private theorem coord_st (k i : ℕ) (hi : i ≤ k+1) :
    coord (segLimit.pos k (st k i hi)) = (i:ℝ) / (segFamily.scale k : ℝ) := by
  have hmem : segPoint ((i : ℝ) / (k + 1 : ℕ)) ∈ segLimit.K := by
    refine ⟨_, ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hi
  have h := dist_nearestPoint_le segLimit.isCompact (segLimit.scaled k (st k i hi)) hmem
  rw [scaled_st, dist_self] at h
  have he : (segLimit.pos k (st k i hi)).val = segPoint ((i : ℝ) / (k + 1 : ℕ)) := by
    change nearestPoint segLimit.K (segLimit.scaled k _) = _
    rw [scaled_st]
    exact (dist_le_zero.mp h).symm
  exact congrArg (fun v : E 2 => v 0) he

private theorem grid (x : segLimit.V) (hx : x ∈ segLimit.body) :
    ∃ z : ∀ k, segFamily.State k,
      Tendsto (fun k => segLimit.pos k (z k)) atTop (𝓝 x) ∧
      ∀ m : ℕ, Tendsto (fun k => wave k m (z k)) atTop
        (𝓝 (Real.cos (coord x * m * Real.pi))) := by
  rw [body_eq] at hx
  have hu : coord x ∈ Icc 0 1 := hx
  let i := fun k => ⌊coord x * (segFamily.scale k : ℝ)⌋₊
  have hi (k) : i k ≤ k + 1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hu.2)
  have h : Tendsto (fun k => (i k : ℝ)/(segFamily.scale k : ℝ)) atTop (𝓝 (coord x)) :=
    (tendsto_nat_floor_mul_div_atTop hu.1).comp scale_lim
  refine ⟨fun k => st k (i k) (hi k), ?_, fun m => ?_⟩
  · have hp := (coord.symm.continuous.tendsto _).comp h
    rw [coord.symm_apply_apply] at hp
    refine hp.congr fun k => ?_
    simp only [Function.comp_apply, ← coord_st k (i k) (hi k), ContinuousLinearEquiv.symm_apply_apply]
  have h' := ((h.mul ((tendsto_const_nhds (x := (1:ℝ))).sub inv_lim)).add
    (inv_lim.const_mul (1/2))).mul_const (m:ℝ)
  simp only [sub_zero, mul_one, mul_zero, add_zero] at h'
  refine ((Real.continuous_cos.tendsto _).comp (h'.mul_const Real.pi)).congr fun k => ?_
  simp only [Function.comp_apply, wave, cosine, idx, st, segState, Matrix.cons_val_zero,
    Int.cast_natCast, scale_eq]
  congr 1
  field_simp
  ring

private theorem gaussian {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k in atTop, ∀ m : ℕ, m < k+2 →
      |rate k m ^ segFamily.clock k t| ≤ Real.exp (-(t/8)*(m:ℝ)^2) := by
  filter_upwards [(clock_lim ht).eventually (lt_mem_nhds (show t/2 < t by linarith))] with k hk
  intro m hm
  have hl := segFamily.scale_cast_pos k
  have hc : t/2 * (segFamily.scale k : ℝ)^2 ≤ segFamily.clock k t :=
    ((lt_div_iff₀ (by positivity)).mp hk).le
  rw [scale_eq] at hc
  have hn : (0:ℝ) ≤ rate k m := by unfold rate; linarith [Real.neg_one_le_cos ((m:ℝ)*Real.pi/(k+2))]
  have hs := Real.le_sin_mul (x := (m:ℝ)/(k+2)) (by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hm.le))
  rw [show Real.pi/2*((m:ℝ)/(k+2)) = m*Real.pi/2*(1/((k:ℝ)+2)) by ring] at hs
  have hg : ((m:ℝ)/(k+2))^2 ≤ 1-rate k m := by
    rw [gap_sin]
    exact pow_le_pow_left₀ (by positivity) hs _
  rw [abs_of_nonneg (pow_nonneg hn _)]
  refine (pow_le_pow_left₀ hn (show rate k m ≤ Real.exp (rate k m - 1) by
    linarith [Real.add_one_le_exp (rate k m - 1)]) (segFamily.clock k t)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hb : t/8 * ((k:ℝ)+2)^2 ≤ segFamily.clock k t := by
    apply le_trans _ hc
    nlinarith [mul_nonneg ht.le (show (0:ℝ) ≤ 4*(k+1:ℝ)^2-(k+2:ℝ)^2 by
      nlinarith [Nat.cast_nonneg (α := ℝ) k])]
  have hd := mul_le_mul hb hg (by positivity) (by positivity)
  rw [show t/8 * ((k:ℝ)+2)^2 * ((m:ℝ)/(k+2))^2 = t/8 * (m:ℝ)^2 by field_simp] at hd
  linarith

private theorem dominated {f : ℕ → ℕ → ℝ} {g b : ℕ → ℝ} (hb : Summable b)
    (hf : ∀ n, Tendsto (fun k => f k n) atTop (𝓝 (g n)))
    (hd : ∀ᶠ k in atTop, ∀ n, ‖f k n‖ ≤ b n) :
    Tendsto (fun k => ∑' n, f k n) atTop (𝓝 (∑' n, g n)) := by
  have he (a : ℕ → ℝ) (ha : ∀ n, ‖a n‖ ≤ b n) :
      (∫ n, a n ∂Measure.count) = ∑' n, a n := by
    rw [integral_countable (integrable_count_iff.mpr (hb.of_nonneg_of_le
      (fun n => norm_nonneg _) ha))]
    simp [measureReal_def]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := Measure.count)
    (F := f) (f := g) b (Eventually.of_forall fun k => (measurable_of_countable _).aestronglyMeasurable)
    (hd.mono fun k h => Eventually.of_forall h) (integrable_count_iff.mpr hb.norm)
    (Eventually.of_forall hf)
  rw [he g (fun n => le_of_tendsto (hf n).norm (hd.mono fun k h => h n))] at h
  exact h.congr' (hd.mono fun k h => he _ h)

private def term (t v : ℝ) (n : ℕ) :=
  Real.exp (-(Real.pi^2*t/4) * ((n:ℝ)+1)^2) * Real.cos (v * ((n:ℝ)+1) * Real.pi)

private theorem term_sum {t : ℝ} (ht : 0 < t) (v : ℝ) : Summable (term t v) := by
  let c := Real.pi^2*t/4
  have hc : 0 < c := by unfold c; positivity
  apply Summable.of_norm_bounded (g := fun n : ℕ => Real.exp (-c) ^ n)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  intro n
  unfold term
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
  apply Real.exp_le_exp.mpr
  change -c * _ ≤ _
  rw [mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonpos_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)

private theorem term_pair (t u v : ℝ) (n : ℕ) : term t (u-v) n + term t (u+v) n =
    2 * Real.exp (-(Real.pi^2*t/4)*((n+1:ℕ):ℝ)^2) *
    Real.cos (u*(n+1:ℕ)*Real.pi) * Real.cos (v*(n+1:ℕ)*Real.pi) := by
  unfold term
  push_cast
  rw [sub_mul, sub_mul, add_mul u v, add_mul (u * _) (v * _), Real.cos_sub, Real.cos_add]
  ring

private theorem series_limit {t u v : ℝ} (ht : 0 < t)
    (i j : ∀ k, segFamily.State k)
    (hi : ∀ m : ℕ, Tendsto (fun k => wave k m (i k)) atTop (𝓝 (Real.cos (u*m*Real.pi))))
    (hj : ∀ m : ℕ, Tendsto (fun k => wave k m (j k)) atTop (𝓝 (Real.cos (v*m*Real.pi)))) :
    Tendsto (fun k => segFamily.density k (segFamily.clock k t) (i k) (j k)) atTop
      (𝓝 (1 + (series t (u-v) + series t (u+v)))) := by
  let f := fun k n : ℕ => if n < k+1 then
    2 * rate k (n+1) ^ segFamily.clock k t * wave k (n+1) (i k) * wave k (n+1) (j k)
    else 0
  have he (k) : segFamily.density k (segFamily.clock k t) (i k) (j k) = 1 + ∑' n, f k n := by
    rw [FiberFamily.density, card_seg, Nat.cast_add, Nat.cast_ofNat, density, Fin.sum_univ_succ,
      tsum_eq_sum (s := Finset.range (k+1)) (by intro n hn; exact ite_eq_right (mt Finset.mem_range.mpr hn)),
      Finset.sum_range]
    congr 1
    · norm_num [rate, wave, cosine]
    · apply Finset.sum_congr rfl
      intro n _
      simp [f, Nat.le_of_lt_succ n.isLt]
  simp only [he]
  change Tendsto _ _ (𝓝 (1 + ((∑' n, term t (u-v) n) + ∑' n, term t (u+v) n)))
  rw [← (term_sum ht _).tsum_add (term_sum ht _)]
  apply Tendsto.const_add
  refine dominated (b := fun n => 2 * Real.exp (-(t/8)) ^ n)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2) ?_ ?_
  · intro n
    have h := (((multiplier ht (n+1) (by omega)).const_mul 2).mul (hi (n+1))).mul (hj (n+1))
    rw [term_pair]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (ite_eq_left (show n < k+1 by omega)).symm
  · filter_upwards [gaussian ht] with k hk
    intro n
    unfold f
    split_ifs with hn
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (hk (n+1) (by omega)).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm (n:ℝ)]
      apply mul_le_mul_of_nonpos_left _ (by linarith)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [norm_zero]; positivity

/-- The heat kernel in interval coordinates, in the reflected form of the cosine sum. -/
theorem heat_eq {t : ℝ} (ht : 0 < t) {x y : segLimit.V}
    (hx : x ∈ segLimit.body) (hy : y ∈ segLimit.body) :
    heat t x y = 1 + (series t (coord x - coord y) + series t (coord x + coord y)) := by
  obtain ⟨i, hi, hi'⟩ := grid x hx
  obtain ⟨j, hj, hj'⟩ := grid y hy
  obtain ⟨C, hq⟩ := heat_exists.choose_spec.1.2
  have hc : Tendsto (fun k => heat t (segLimit.pos k (i k)) (segLimit.pos k (j k)))
      atTop (𝓝 (heat t x y)) :=
    (hq.continuousOn (x := (t,x,y)) ⟨ht,hx,hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨
        ((tendsto_const_nhds (x := t)).prodMk_nhds (hi.prodMk_nhds hj)),
        (Eventually.of_forall fun k => ⟨ht, segLimit.pos_mem_body k _, segLimit.pos_mem_body k _⟩)⟩)
  apply tendsto_nhds_unique _ (series_limit ht i j hi' hj')
  rw [Metric.tendsto_nhds] at hc ⊢
  intro ε hε
  filter_upwards [uniform_kernel t ht (ε/2) (by positivity), hc (ε/2) (by positivity)] with k hk hk'
  refine (dist_triangle _ (heat t (segLimit.pos k (i k)) (segLimit.pos k (j k))) _).trans_lt ?_
  rw [Real.dist_eq]
  linarith [hk t le_rfl (i k) (j k)]

/-- Product form of the Neumann series, indexed by positive frequencies. -/
theorem heat_cosine {t : ℝ} (ht : 0 < t) {x y : segLimit.V}
    (hx : x ∈ segLimit.body) (hy : y ∈ segLimit.body) :
    heat t x y = 1 + ∑' n : ℕ,
      2 * Real.exp (-(Real.pi^2*t/4)*((n+1:ℕ):ℝ)^2) *
        Real.cos (coord x*(n+1:ℕ)*Real.pi) * Real.cos (coord y*(n+1:ℕ)*Real.pi) := by
  rw [heat_eq ht hx hy]
  congr 1
  exact ((term_sum ht _).tsum_add (term_sum ht _)).symm.trans
    (tsum_congr (term_pair t (coord x) (coord y)))

theorem explicit_kernel : KernelLimit segLimit
    (fun t x y => 1 + (series t (coord x - coord y) + series t (coord x + coord y))) := by
  intro b hb ε hε
  filter_upwards [uniform_kernel b hb ε hε] with k hk
  intro t ht i j
  rw [← heat_eq (hb.trans_le ht) (segLimit.pos_mem_body k i) (segLimit.pos_mem_body k j)]
  exact hk t ht i j

theorem tv_eq {t : ℝ} (ht : 0 < t) {x : segLimit.V} (hx : x ∈ segLimit.body) :
    Body.tv segLimit.body heat t x = distance t (coord x) := by
  let f := fun v => |series t (coord x - v) + series t (coord x + v)|
  have he : (∫ y, |heat t x y - 1| ∂vol segLimit.body) =
      ∫ v in Icc (0:ℝ) 1, f v := by
    rw [← coord_vol, (show MeasurableEmbedding coord from coord.toHomeomorph.measurableEmbedding).integral_map]
    apply integral_congr_ae
    filter_upwards [ae_mem_vol segLimit.isCompact_body] with y hy
    rw [heat_eq ht hx hy, add_sub_cancel_left]
  rw [Body.tv, he, integral_Icc_eq_integral_Ioc, distance, intervalIntegral.integral_div,
    intervalIntegral.integral_of_le zero_le_one]
  unfold f
  ring

theorem worst_endpoint {t : ℝ} (ht : 0 < t) :
    Body.worstTV segLimit.body heat t = Body.tv segLimit.body heat t 0 ∧
    Body.tv segLimit.body heat t 0 = ∫ v in (0:ℝ)..1, |series t v| := by
  have h0 : (0 : segLimit.V) ∈ segLimit.body := segLimit.zero_mem_K
  have he := tv_eq ht h0
  rw [map_zero] at he
  refine ⟨?_, he.trans (endpoint ht 0).2⟩
  have hb (x : segLimit.body) : Body.tv segLimit.body heat t x ≤ Body.tv segLimit.body heat t 0 := by
    rw [tv_eq ht x.property, he]
    exact (endpoint ht _).1
  have : Nonempty segLimit.body := ⟨⟨0,h0⟩⟩
  exact le_antisymm (ciSup_le hb) (le_ciSup (f := fun x : segLimit.body =>
    Body.tv segLimit.body heat t x) ⟨_, by rintro _ ⟨x,rfl⟩; exact hb x⟩ ⟨0,h0⟩)

theorem H_integral_unique {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < H ε ∧ (∫ v in (0:ℝ)..1, |series (H ε) v|) = ε ∧
    ∀ t : ℝ, 0 < t → (∫ v in (0:ℝ)..1, |series t v|) = ε → t = H ε := by
  obtain ⟨hp, he, hu⟩ := H_unique h0 h1
  have eq (t : ℝ) (ht : 0 < t) := (worst_endpoint ht).1.trans (worst_endpoint ht).2
  exact ⟨hp, (eq _ hp).symm.trans he, fun t ht h => hu t ht ((eq t ht).trans h)⟩

end

#check coord
#print axioms coord
#check heat_eq
#print axioms heat_eq
#check heat_cosine
#print axioms heat_cosine
#check explicit_kernel
#print axioms explicit_kernel
#check tv_eq
#print axioms tv_eq
#check worst_endpoint
#print axioms worst_endpoint
#check H_integral_unique
#print axioms H_integral_unique

end ReflectedFiber.Applications.Interval
