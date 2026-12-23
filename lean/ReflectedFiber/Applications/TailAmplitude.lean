module

public import ReflectedFiber.Contracts
import ReflectedFiber.NeumannTheory
import ReflectedFiber.Precision.Continuous
import ReflectedFiber.Profile

/-!
# The large-time coefficient of the reflected heat kernel

`paper/spectra.tex`, section "The large-time coefficient on the limit body" (lines 33-44). `K` is a
compact convex body, `q` the reflected heat kernel, `β 0 = 0 < β 1 ≤ …` the eigenvalues with
multiplicity, `β'` the least eigenvalue larger than `β 1` and `J` the kernel of the projection onto
the whole eigenspace of `β 1`.

* `hasSum_kernel`: `q t x y = ∑ exp (-β i t) u i x u i y` at all positive times and all points.
* `tail_expansion`: `|q t x y - 1 - exp (-β 1 t) J x y| ≤ B exp (-β' (t - 2))` for `t ≥ 2`, with one
  constant for all points; `tail_bound` has the constant `(q 2 x x + q 2 y y) / 2`.
* `tendsto_worstTV`: `exp (β 1 t)` times the worst distance tends to `amplitude K J`, with the rate
  in `worstTV_expansion`.
* `exists_amplitude_eq`, `amplitude_pos`: the supremum `amplitude K J` is attained and positive.
* `leadKernel_unique`, `amplitude_unique`: neither depends on the choice of eigenfunctions.
* `clusterKernel_eq_leadKernel`: `J` is the projection kernel of Theorem C for every window that
  isolates `β 1`.
* `exists_tail`: the spectrum, the next eigenvalue and the kernel exist.

## Difference from the paper

The paper applies the semigroup on the orthogonal complement to two time-one densities. Here the
same splitting is made in each term of the expansion: if `β i ≥ β'` and `t ≥ 2`, then
`exp (-β i t) ≤ exp (-β' (t - 2)) exp (-2 β i)`. The remaining series is bounded by the kernel at
time two on the diagonal. The operator norm on the complement is not a separate statement.

Nothing is claimed about the walk. If the eigenvalue `β 1` splits in finite volume, its modes decay
at different rates, and no statement uniform in time follows from the results here.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.TailAmplitude

open Body Contract

/-- A function with leading term `exp (-r t) l` and a remainder of a higher rate `b`, multiplied by
`exp (r t)`, tends to `l`. -/
theorem tendsto_of_expansion {f : ℝ → ℝ} {l B r b : ℝ} (hr : r < b)
    (hf : ∀ t, 2 ≤ t → |f t - Real.exp (-(r * t)) * l| ≤ B * Real.exp (-(b * (t - 2)))) :
    Tendsto (fun t => Real.exp (r * t) * f t) atTop (𝓝 l) := by
  have h1 : Tendsto (fun t => B * Real.exp (2 * b) * Real.exp (-((b - r) * t))) atTop (𝓝 0) := by
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hr))
    simpa using h2.const_mul (B * Real.exp (2 * b))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 2] with t ht
  have e : Real.exp (r * t) * f t - l = Real.exp (r * t) * (f t - Real.exp (-(r * t)) * l) := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hf t ht) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The kernel relative to `ν` of the projection onto the eigenspace of `β 1`. All indices with this
eigenvalue contribute, so the multiplicity is included. -/
noncomputable def leadKernel (β : ℕ → ℝ) (u : ℕ → V → ℝ) (x y : V) : ℝ :=
  ∑ᶠ (i : ℕ) (_ : β i = β 1), u i x * u i y

/-- `a_* = sup_x ∫ |J x y| dν(y) / 2`. The supremum is attained, see `exists_amplitude_eq`. -/
noncomputable def amplitude (K : Set V) (J : V → V → ℝ) : ℝ :=
  ⨆ x : K, 1 / 2 * ∫ y, |J x y| ∂vol K

/-- `b` is the least eigenvalue larger than `β 1`. -/
def IsNext (β : ℕ → ℝ) (b : ℝ) : Prop := IsLeast {c | c ∈ range β ∧ β 1 < c} b

variable {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ} {β : ℕ → ℝ} {u : ℕ → V → ℝ} {b : ℝ}

/-! ### The first positive eigenvalue and its multiplicity -/

theorem finite_le (hs : IsSpectrum K C β u) (c : ℝ) : {i | β i ≤ c}.Finite := by
  obtain ⟨N, hN⟩ := (hs.tendsto.eventually_gt_atTop c).exists_forall_of_atTop
  refine (finite_lt_nat N).subset fun i hi => ?_
  by_contra hle
  exact (hN i (not_lt.1 hle)).not_ge hi

/-- The indices of the first positive eigenvalue; their number is its multiplicity. -/
noncomputable def leadModes (hs : IsSpectrum K C β u) : Finset ℕ :=
  (show {i | β i = β 1}.Finite from (finite_le hs (β 1)).subset fun _ hi => le_of_eq hi).toFinset

@[simp] theorem mem_leadModes (hs : IsSpectrum K C β u) {i : ℕ} :
    i ∈ leadModes hs ↔ β i = β 1 := by simp [leadModes]

theorem leadKernel_eq_sum (hs : IsSpectrum K C β u) (x y : V) :
    leadKernel β u x y = ∑ i ∈ leadModes hs, u i x * u i y :=
  finsum_cond_eq_sum_of_cond_iff _ fun _ => (mem_leadModes hs).symm

theorem exists_isNext (hs : IsSpectrum K C β u) : ∃ b, IsNext β b := by
  classical
  have hex : ∃ n, β 1 < β n := (hs.tendsto.eventually_gt_atTop (β 1)).exists
  refine ⟨β (Nat.find hex), ⟨mem_range_self _, Nat.find_spec hex⟩, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact hs.mono (Nat.find_min' hex hi)

/-- Each index belongs to the zero mode, to the eigenspace of `β 1`, or to the remainder. -/
theorem index_cases (hs : IsSpectrum K C β u) (hb : IsNext β b) (i : ℕ) :
    i = 0 ∨ β i = β 1 ∨ b ≤ β i := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact .inl h0
  · rcases (hs.mono h0 : β 1 ≤ β i).eq_or_lt with h1 | h1
    · exact .inr (.inl h1.symm)
    · exact .inr (.inr (hb.2 ⟨mem_range_self i, h1⟩))

theorem continuousOn_leadKernel (hs : IsSpectrum K C β u) :
    ContinuousOn (fun a : V × V => leadKernel β u a.1 a.2) (K ×ˢ K) := by
  simp only [leadKernel_eq_sum hs]
  exact continuousOn_finsetSum _ fun i _ =>
    ((hs.continuousOn i).comp (s := K ×ˢ K) continuousOn_fst fun _ ha => ha.1).mul
      ((hs.continuousOn i).comp (s := K ×ˢ K) continuousOn_snd fun _ ha => ha.2)

section Body

variable (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
include hK hi

theorem integrable_mul (hs : IsSpectrum K C β u) (i j : ℕ) :
    Integrable (fun y => u i y * u j y) (vol K) :=
  Profile.integrable_of_continuousOn hK hi ((hs.continuousOn i).mul (hs.continuousOn j))

/-- The kernel `J` reproduces the eigenfunctions of `β 1` and annihilates all others. -/
theorem integral_leadKernel_mul (hs : IsSpectrum K C β u) (x : V) (j : ℕ) :
    ∫ y, leadKernel β u x y * u j y ∂vol K = if β j = β 1 then u j x else 0 := by
  classical
  simp only [leadKernel_eq_sum hs, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (integrable_mul hK hi hs i j).const_mul (u i x)]
  simp only [integral_const_mul, hs.orthonormal, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (leadModes hs) j]
  simp only [mem_leadModes]

/-- The trace of `J` is the multiplicity of `β 1`. -/
theorem integral_leadKernel_diag (hs : IsSpectrum K C β u) :
    ∫ x, leadKernel β u x x ∂vol K = (leadModes hs).card := by
  simp only [leadKernel_eq_sum hs]
  rw [integral_finsetSum _ fun i _ => integrable_mul hK hi hs i i]
  simp [hs.orthonormal]

theorem continuousOn_half_integral (hs : IsSpectrum K C β u) :
    ContinuousOn (fun x => 1 / 2 * ∫ y, |leadKernel β u x y| ∂vol K) K := by
  have h1 : ContinuousOn (fun a : ℝ × V × V => |leadKernel β u a.2.1 a.2.2|)
      (Ioi 0 ×ˢ K ×ˢ K) :=
    ((continuousOn_leadKernel hs).comp (s := Ioi 0 ×ˢ K ×ˢ K) continuousOn_snd
      fun _ ha => ha.2).abs
  exact continuousOn_const.mul ((Profile.continuousOn_integral hK hi h1).comp
    (f := fun x => ((1 : ℝ), x)) (by fun_prop) fun x hx => ⟨one_pos, hx⟩)

/-- The supremum in `amplitude` is a maximum. -/
theorem exists_isMaxOn_amplitude (hs : IsSpectrum K C β u) :
    ∃ x ∈ K, 1 / 2 * ∫ y, |leadKernel β u x y| ∂vol K = amplitude K (leadKernel β u) ∧
      ∀ z ∈ K, 1 / 2 * ∫ y, |leadKernel β u z y| ∂vol K ≤ amplitude K (leadKernel β u) := by
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn (hi.mono interior_subset)
    (continuousOn_half_integral hK hi hs)
  have : Nonempty K := ⟨⟨x, hx⟩⟩
  have hbd : BddAbove (range fun z : K => 1 / 2 * ∫ y, |leadKernel β u z y| ∂vol K) :=
    ⟨_, by rintro _ ⟨z, rfl⟩; exact hm z.2⟩
  have h1 (z : V) (hz : z ∈ K) := le_ciSup hbd (⟨z, hz⟩ : K)
  exact ⟨x, hx, (h1 x hx).antisymm (ciSup_le fun z => hm z.2), h1⟩

theorem exists_amplitude_eq (hs : IsSpectrum K C β u) :
    ∃ x ∈ K, 1 / 2 * ∫ y, |leadKernel β u x y| ∂vol K = amplitude K (leadKernel β u) := by
  obtain ⟨x, hx, h, -⟩ := exists_isMaxOn_amplitude hK hi hs
  exact ⟨x, hx, h⟩

/-- **The amplitude is positive**: the projection onto a nonzero space has a nonzero kernel. -/
theorem amplitude_pos (hs : IsSpectrum K C β u) : 0 < amplitude K (leadKernel β u) := by
  obtain ⟨-, -, -, hle⟩ := exists_isMaxOn_amplitude hK hi hs
  by_contra! h0
  have huL := memLp_of_continuousOn hK hi (hs.continuousOn 1) 2
  -- otherwise `J` vanishes and annihilates `u 1`
  have h1 : ∀ x ∈ K, u 1 x = 0 := fun x hx => by
    have hJ : ContinuousOn (leadKernel β u x) K :=
      (continuousOn_leadKernel hs).comp (f := fun y => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩
    have h2 : ∫ y, |leadKernel β u x y| ∂vol K = 0 :=
      le_antisymm (by linarith [hle x hx]) (integral_nonneg fun _ => abs_nonneg _)
    have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
      (Profile.integrable_of_continuousOn hK hi hJ.abs)).1 h2
    have h4 := integral_leadKernel_mul hK hi hs x 1
    rw [ite_eq_left rfl] at h4
    rw [← h4]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3] with y hy
    rw [abs_eq_zero.1 hy, zero_mul]; rfl
  have h5 := hs.orthonormal 1 1
  rw [ite_eq_left rfl, integral_eq_zero_of_ae] at h5
  · exact zero_ne_one h5
  · filter_upwards [ae_mem_vol hK] with x hx
    rw [h1 x hx, zero_mul]; rfl

include hc hC

/-! ### The expansion of the kernel -/

/-- **Spectral expansion of the heat kernel** at every positive time and every pair of points. -/
theorem hasSum_kernel (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {t : ℝ} (ht : 0 < t)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    HasSum (fun i => Real.exp (-(β i * t)) * (u i x * u i y)) (q t x y) := by
  have hp := NeumannKernel.kernelProperties_heatKernel hK hc hi hC h
  have ht2 : 0 < t / 2 := half_pos ht
  have huL (i : ℕ) := memLp_of_continuousOn hK hi (hs.continuousOn i) 2
  have hqL {z : V} (hz : z ∈ K) : MemLp (q (t / 2) z) 2 (vol K) :=
    memLp_of_continuousOn hK hi (h.continuousOn_section ht2 hz) 2
  have hco {z : V} (hz : z ∈ K) (i : ℕ) :
      ∫ w, q (t / 2) z w * u i w ∂vol K = Real.exp (-(β i * (t / 2))) * u i z :=
    Precision.heatOp_eigen hK hc hi hC h hs i ht2 hz
  have hP {f : V → ℝ} (hf : MemLp f 2 (vol K)) :=
    Precision.hasSum_coeff_sq huL hs.orthonormal hs.complete hf
  -- polarization of Parseval's identity
  have h1 := (((hP ((hqL hx).add (hqL hy))).sub (hP (hqL hx))).sub (hP (hqL hy))).mul_left (1 / 2)
  have hval : 1 / 2 * (∫ w, (q (t / 2) x + q (t / 2) y) w ^ 2 ∂vol K -
      ∫ w, q (t / 2) x w ^ 2 ∂vol K - ∫ w, q (t / 2) y w ^ 2 ∂vol K) = q t x y := by
    have i1 : Integrable (fun w => q (t / 2) x w ^ 2) (vol K) := (hqL hx).integrable_sq
    have i2 : Integrable (fun w => q (t / 2) y w ^ 2) (vol K) := (hqL hy).integrable_sq
    have i3 : Integrable (fun w => 2 * (q (t / 2) x w * q (t / 2) y w)) (vol K) :=
      ((hqL hx).integrable_mul (hqL hy)).const_mul 2
    have i4 : Integrable (fun w => q (t / 2) x w ^ 2 + q (t / 2) y w ^ 2) (vol K) := i1.add i2
    have e : ∫ w, (q (t / 2) x + q (t / 2) y) w ^ 2 ∂vol K =
        ∫ w, q (t / 2) x w ^ 2 ∂vol K + ∫ w, q (t / 2) y w ^ 2 ∂vol K +
          2 * ∫ w, q (t / 2) x w * q (t / 2) y w ∂vol K := by
      rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i4 i3]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [Pi.add_apply]
      ring
    have e2 : ∫ w, q (t / 2) x w * q (t / 2) y w ∂vol K = q t x y := by
      rw [← add_halves t, ← hp.comp _ ht2 _ ht2 x hx y hy, add_halves]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_vol hK] with w hw
      rw [hp.symm _ ht2 y hy w hw]
    rw [e, e2]
    ring
  rw [hval] at h1
  refine h1.congr_fun fun i => ?_
  have e : ∫ w, (q (t / 2) x + q (t / 2) y) w * u i w ∂vol K =
      Real.exp (-(β i * (t / 2))) * u i x + Real.exp (-(β i * (t / 2))) * u i y := by
    have i1 : Integrable (fun w => q (t / 2) x w * u i w) (vol K) :=
      (hqL hx).integrable_mul (huL i)
    have i2 : Integrable (fun w => q (t / 2) y w * u i w) (vol K) :=
      (hqL hy).integrable_mul (huL i)
    rw [← hco hx i, ← hco hy i, ← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun w => add_mul _ _ _)
  rw [e, hco hx i, hco hy i, show -(β i * t) = -(β i * (t / 2)) + -(β i * (t / 2)) by ring,
    Real.exp_add]
  ring

/-- The zero mode contributes the constant one. -/
theorem zero_mode (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {x y : V} (hx : x ∈ K)
    (hy : y ∈ K) : β 0 = 0 ∧ u 0 x * u 0 y = 1 := by
  have := isProbabilityMeasure_vol hK hi
  have hp := NeumannKernel.kernelProperties_heatKernel hK hc hi hC h
  have h0 := Precision.beta_zero hK hi hC h hp hs
  obtain ⟨a, ha⟩ := Precision.eigen_const hK hc hi hC h hp hs h0
  refine ⟨h0, ?_⟩
  have h1 := hs.orthonormal 0 0
  rw [ite_eq_left rfl, integral_congr_ae (g := fun _ => a * a)
    ((ae_mem_vol hK).mono fun z hz => by simp only [ha z hz])] at h1
  rw [ha x hx, ha y hy]
  simpa using h1

theorem beta_one_pos (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) : 0 < β 1 :=
  Precision.beta_one_pos hK hc hi hC h (NeumannKernel.kernelProperties_heatKernel hK hc hi hC h) hs

/-- `J` is the projection kernel of Theorem C for every window containing `β 1` and no other
eigenvalue. -/
theorem clusterKernel_eq_leadKernel (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u)
    (hb : IsNext β b) {a c : ℝ} (ha0 : 0 ≤ a) (ha : a < β 1) (hc1 : β 1 < c) (hcb : c ≤ b)
    (x y : V) : clusterKernel β u a c x y = leadKernel β u x y := by
  obtain ⟨z, hz⟩ := hi.mono interior_subset
  have h0 := (zero_mode hK hc hi hC h hs hz hz).1
  have e (i : ℕ) : (a < β i ∧ β i < c) ↔ β i = β 1 := by
    refine ⟨fun h1 => ?_, fun h1 => by rw [h1]; exact ⟨ha, hc1⟩⟩
    rcases index_cases hs hb i with rfl | h2 | h2
    · exact absurd h1.1 (by rw [h0]; exact ha0.not_gt)
    · exact h2
    · exact absurd h1.2 (hcb.trans h2).not_gt
  simp only [clusterKernel, leadKernel, e]

/-- **The remainder after the first eigenspace**, with an explicit constant. -/
theorem tail_bound (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) (hb : IsNext β b) {t : ℝ}
    (ht : 2 ≤ t) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    |q t x y - 1 - Real.exp (-(β 1 * t)) * leadKernel β u x y| ≤
      (q 2 x x + q 2 y y) / 2 * Real.exp (-(b * (t - 2))) := by
  classical
  obtain ⟨h0, h00⟩ := zero_mode hK hc hi hC h hs hx hy
  have hβ := beta_one_pos hK hc hi hC h hs
  set a : ℕ → ℝ := fun i => Real.exp (-(β i * t)) * (u i x * u i y) with ha
  set S : Finset ℕ := insert 0 (leadModes hs) with hS
  have hnot : 0 ∉ leadModes hs := by rw [mem_leadModes, h0]; exact hβ.ne
  have hhead : HasSum (fun i => if i ∈ S then a i else 0)
      (1 + Real.exp (-(β 1 * t)) * leadKernel β u x y) := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
      (f := fun i => if i ∈ S then a i else 0) (s := S) fun i hi => ite_eq_right hi
    convert h1 using 1
    rw [Finset.sum_congr rfl fun i hi => ite_eq_left (α := ℝ) hi, hS, Finset.sum_insert hnot,
      leadKernel_eq_sum hs, Finset.mul_sum]
    congr 1
    · simp only [h0, h00, zero_mul, neg_zero, Real.exp_zero, one_mul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(mem_leadModes hs).1 hi]
  have hrem := (hasSum_kernel hK hc hi hC h hs (by linarith : 0 < t) hx hy).sub hhead
  have hdom := (((hasSum_kernel hK hc hi hC h hs two_pos hx hx).add
    (hasSum_kernel hK hc hi hC h hs two_pos hy hy)).mul_left (1 / 2)).mul_left
      (Real.exp (-(b * (t - 2))))
  suffices hle : ∀ i, ‖a i - (if i ∈ S then a i else 0)‖ ≤ Real.exp (-(b * (t - 2))) *
      (1 / 2 * (Real.exp (-(β i * 2)) * (u i x * u i x) +
        Real.exp (-(β i * 2)) * (u i y * u i y))) by
    have h1 := hrem.norm_le_of_bounded hdom hle
    rw [Real.norm_eq_abs, ← sub_sub] at h1
    exact h1.trans_eq (by ring)
  intro i
  have hnn : 0 ≤ Real.exp (-(b * (t - 2))) * (1 / 2 * (Real.exp (-(β i * 2)) * (u i x * u i x) +
      Real.exp (-(β i * 2)) * (u i y * u i y))) := by
    have := mul_self_nonneg (u i x)
    have := mul_self_nonneg (u i y)
    positivity
  by_cases hiS : i ∈ S
  · simpa only [ite_eq_left hiS, ha, sub_self, norm_zero] using hnn
  · have hbi : b ≤ β i := by
      rcases index_cases hs hb i with h2 | h2 | h2
      · exact absurd (h2 ▸ Finset.mem_insert_self _ _) hiS
      · exact absurd (Finset.mem_insert_of_mem ((mem_leadModes hs).2 h2)) hiS
      · exact h2
    have h3 : Real.exp (-(β i * t)) ≤ Real.exp (-(b * (t - 2))) * Real.exp (-(β i * 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hbi (sub_nonneg.2 ht)]
    have h4 : |u i x * u i y| ≤ 1 / 2 * (u i x * u i x + u i y * u i y) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (u i x + u i y), sq_nonneg (u i x - u i y)]
    simp only [ite_eq_right hiS, sub_zero, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- **The large-time expansion of the kernel**, uniformly over all points and all `t ≥ 2`. -/
theorem tail_expansion (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) (hb : IsNext β b) :
    ∃ B, 0 ≤ B ∧ ∀ t, 2 ≤ t → ∀ x ∈ K, ∀ y ∈ K,
      |q t x y - 1 - Real.exp (-(β 1 * t)) * leadKernel β u x y| ≤
        B * Real.exp (-(b * (t - 2))) := by
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (Profile.continuousOn_kernel h two_pos)
  have hB' (x : V) (hx : x ∈ K) : q 2 x x ≤ B := (le_abs_self _).trans (hB (x, x) ⟨hx, hx⟩)
  obtain ⟨z, hz⟩ := hi.mono interior_subset
  refine ⟨B, (norm_nonneg _).trans (hB (z, z) ⟨hz, hz⟩), fun t ht x hx y hy => ?_⟩
  refine (tail_bound hK hc hi hC h hs hb ht hx hy).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  linarith [hB' x hx, hB' y hy]

/-! ### The distance to equilibrium -/

/-- The expansion of the distance from each start, uniformly over the starts. -/
theorem tv_expansion (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) (hb : IsNext β b) :
    ∃ B, 0 ≤ B ∧ ∀ t, 2 ≤ t → ∀ x ∈ K,
      |tv K q t x - Real.exp (-(β 1 * t)) * (1 / 2 * ∫ y, |leadKernel β u x y| ∂vol K)| ≤
        B * Real.exp (-(b * (t - 2))) := by
  have := isProbabilityMeasure_vol hK hi
  obtain ⟨B, hB0, hB⟩ := tail_expansion hK hc hi hC h hs hb
  refine ⟨B / 2, by positivity, fun t ht x hx => ?_⟩
  have hJ : ContinuousOn (leadKernel β u x) K :=
    (continuousOn_leadKernel hs).comp (f := fun y => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩
  have i1 : Integrable (fun y => |q t x y - 1|) (vol K) :=
    Profile.integrable_of_continuousOn hK hi
      ((h.continuousOn_section (two_pos.trans_le ht) hx).sub continuousOn_const).abs
  have i2 : Integrable (fun y => Real.exp (-(β 1 * t)) * |leadKernel β u x y|) (vol K) :=
    (Profile.integrable_of_continuousOn hK hi hJ.abs).const_mul _
  have h1 : |∫ y, (|q t x y - 1| - Real.exp (-(β 1 * t)) * |leadKernel β u x y|) ∂vol K| ≤
      B * Real.exp (-(b * (t - 2))) := by
    have h2 := norm_integral_le_of_norm_le_const (μ := vol K)
      (f := fun y => |q t x y - 1| - Real.exp (-(β 1 * t)) * |leadKernel β u x y|)
      (C := B * Real.exp (-(b * (t - 2)))) ?_
    · simpa using h2
    filter_upwards [ae_mem_vol hK] with y hy
    have e : Real.exp (-(β 1 * t)) * |leadKernel β u x y| =
        |Real.exp (-(β 1 * t)) * leadKernel β u x y| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [Real.norm_eq_abs, e]
    exact (abs_abs_sub_abs_le _ _).trans (hB t ht x hx y hy)
  rw [integral_sub i1 i2, integral_const_mul] at h1
  have e : tv K q t x - Real.exp (-(β 1 * t)) * (1 / 2 * ∫ y, |leadKernel β u x y| ∂vol K) =
      1 / 2 * (∫ y, |q t x y - 1| ∂vol K -
        Real.exp (-(β 1 * t)) * ∫ y, |leadKernel β u x y| ∂vol K) := by
    rw [tv]; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- The expansion of the worst distance. -/
theorem worstTV_expansion (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) (hb : IsNext β b) :
    ∃ B, 0 ≤ B ∧ ∀ t, 2 ≤ t →
      |worstTV K q t - Real.exp (-(β 1 * t)) * amplitude K (leadKernel β u)| ≤
        B * Real.exp (-(b * (t - 2))) := by
  have hp := NeumannKernel.kernelProperties_heatKernel hK hc hi hC h
  obtain ⟨B, hB0, hB⟩ := tv_expansion hK hc hi hC h hs hb
  obtain ⟨z, hz, hze, hle⟩ := exists_isMaxOn_amplitude hK hi hs
  refine ⟨B, hB0, fun t ht => abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 := (abs_le.1 (hB t ht z hz)).1
    rw [hze] at h1
    linarith [Profile.tv_le_worstTV hK hi h hp (two_pos.trans_le ht) hz]
  · have h1 : worstTV K q t ≤ Real.exp (-(β 1 * t)) * amplitude K (leadKernel β u) +
        B * Real.exp (-(b * (t - 2))) := by
      refine Profile.worstTV_le hi fun x hx => ?_
      have h2 := (abs_le.1 (hB t ht x hx)).2
      have h3 := mul_le_mul_of_nonneg_left (hle x hx) (Real.exp_pos (-(β 1 * t))).le
      linarith
    linarith

/-- **The leading amplitude of the worst distance.** -/
theorem tendsto_worstTV (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) :
    Tendsto (fun t => Real.exp (β 1 * t) * worstTV K q t) atTop
      (𝓝 (amplitude K (leadKernel β u))) := by
  obtain ⟨b, hb⟩ := exists_isNext hs
  obtain ⟨B, -, hB⟩ := worstTV_expansion hK hc hi hC h hs hb
  exact tendsto_of_expansion hb.1.2 hB

/-- The pointwise limit that determines `J`. -/
theorem tendsto_kernel (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {x y : V} (hx : x ∈ K)
    (hy : y ∈ K) :
    Tendsto (fun t => Real.exp (β 1 * t) * (q t x y - 1)) atTop (𝓝 (leadKernel β u x y)) := by
  obtain ⟨b, hb⟩ := exists_isNext hs
  obtain ⟨B, -, hB⟩ := tail_expansion hK hc hi hC h hs hb
  exact tendsto_of_expansion hb.1.2 fun t ht => hB t ht x hx y hy

/-! ### Independence of the eigenfunctions -/

/-- The kernel `J` does not depend on the orthonormal system. -/
theorem leadKernel_unique (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {β' : ℕ → ℝ}
    {u' : ℕ → V → ℝ} (hs' : IsSpectrum K C β' u') {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    leadKernel β u x y = leadKernel β' u' x y := by
  obtain rfl := Neumann.isSpectrum_unique hC hs hs'
  exact tendsto_nhds_unique (tendsto_kernel hK hc hi hC h hs hx hy)
    (tendsto_kernel hK hc hi hC h hs' hx hy)

theorem amplitude_unique (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {β' : ℕ → ℝ}
    {u' : ℕ → V → ℝ} (hs' : IsSpectrum K C β' u') :
    amplitude K (leadKernel β u) = amplitude K (leadKernel β' u') := by
  obtain rfl := Neumann.isSpectrum_unique hC hs hs'
  exact tendsto_nhds_unique (tendsto_worstTV hK hc hi hC h hs) (tendsto_worstTV hK hc hi hC h hs')

/-- **All objects exist**, for every convex body and positive definite coefficient. -/
theorem exists_tail [Nontrivial V] : ∃ β u q b, IsSpectrum K C β u ∧ IsHeatKernel K C q ∧
    IsNext β b ∧ 0 < β 1 ∧
    (∃ B, 0 ≤ B ∧ ∀ t, 2 ≤ t → ∀ x ∈ K, ∀ y ∈ K,
      |q t x y - 1 - Real.exp (-(β 1 * t)) * leadKernel β u x y| ≤
        B * Real.exp (-(b * (t - 2)))) ∧
    0 < amplitude K (leadKernel β u) ∧
    Tendsto (fun t => Real.exp (β 1 * t) * worstTV K q t) atTop
      (𝓝 (amplitude K (leadKernel β u))) := by
  obtain ⟨-, -, -, ⟨β, u, hs⟩, q, hq, -⟩ := Neumann.theory K C ‹_› hK hc hi hC
  obtain ⟨b, hb⟩ := exists_isNext hs
  exact ⟨β, u, q, b, hs, hq, hb, beta_one_pos hK hc hi hC hq hs,
    tail_expansion hK hc hi hC hq hs hb, amplitude_pos hK hi hs, tendsto_worstTV hK hc hi hC hq hs⟩

end Body

end ReflectedFiber.TailAmplitude
