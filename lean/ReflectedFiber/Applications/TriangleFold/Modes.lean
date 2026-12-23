module

public import ReflectedFiber.Applications.TriangleFold.Divergence
public import ReflectedFiber.Applications.TriangleFold.Eigen

/-!
# Neumann eigenfunctions of the triangle

The group averages of the plane waves of the torus are smooth, satisfy the conormal condition on the
three edges and are weak eigenfunctions of `-(9/4) Δ` on the triangle with eigenvalue `2 π² Q`.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

/-- The generator `(9/4) Δ`: the coefficient in `div (C ∇)`. -/
def speed : V →L[ℝ] V := (9 / 4 : ℝ) • ContinuousLinearMap.id ℝ V

theorem speed_apply (v : V) : speed v = (9 / 4 : ℝ) • v := rfl

theorem isPosDef_speed : Body.IsPosDef speed where
  symm v w := by simp only [speed_apply, real_inner_smul_left, real_inner_smul_right]
  pos v hv := by
    rw [speed_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 hv
    positivity

/-- A plane wave with covector `(α, β)` and phase `θ`. -/
def wave (α β θ : ℝ) (p : P) : ℝ := cos (2 * π * (α * p.1 + β * p.2) + θ)

theorem contDiff_wave (α β θ : ℝ) : ContDiff ℝ ∞ (wave α β θ) := by
  unfold wave; fun_prop

theorem dot_dual (h l : ℤ) (p : P) :
    dot (dual h l) p = ((h : ℝ) - l) / 3 * p.1 + (2 * (h : ℝ) + l) / 3 * p.2 := by
  simp only [dot, dual, period]; ring

/-- The torus wave with frequency `k` and phase `θ`. -/
def tw (k : Index) (θ : ℝ) : P → ℝ := wave (((k.1 : ℝ) - k.2) / 3) ((2 * (k.1 : ℝ) + k.2) / 3) θ

theorem tw_apply (k : Index) (θ : ℝ) (p : P) :
    tw k θ p = cos (2 * π * dot (dual k.1 k.2) p + θ) := by
  rw [dot_dual]; rfl

theorem tw_period (k : Index) (θ : ℝ) (u : P) :
    tw k θ (period u) = cos (2 * π * (k.1 * u.1 + k.2 * u.2) + θ) := by
  rw [tw_apply, (dualFormula k.1 k.2 u 0).1]

/-- The six covectors of the group orbit of `(A, B)`. -/
def orb (A B : ℝ) : Fin 6 → ℝ × ℝ
  | 0 => (A, B)
  | 1 => (A, A - B)
  | 2 => (B - A, B)
  | 3 => (-B, A - B)
  | 4 => (B - A, -A)
  | 5 => (-B, -A)

theorem avg_wave (A B θ : ℝ) (p : P) :
    avg (wave A B θ) p = (∑ j, wave (orb A B j).1 (orb A B j).2 θ p) / 6 := by
  simp only [avg, Fin.sum_univ_six, orb, wave, S, T]
  congr 1
  congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals (congr 1; ring)

/-- The components of `(9/4) ∇` of the averaged wave in the coordinates `P`. -/
def flux₁ (A B θ : ℝ) (p : P) : ℝ :=
  -(π / 4) * ∑ j, (2 * (orb A B j).1 - (orb A B j).2) *
    sin (2 * π * ((orb A B j).1 * p.1 + (orb A B j).2 * p.2) + θ)

def flux₂ (A B θ : ℝ) (p : P) : ℝ :=
  -(π / 4) * ∑ j, (2 * (orb A B j).2 - (orb A B j).1) *
    sin (2 * π * ((orb A B j).1 * p.1 + (orb A B j).2 * p.2) + θ)

theorem contDiff_flux₁ (A B θ : ℝ) : ContDiff ℝ ∞ (flux₁ A B θ) := by unfold flux₁; fun_prop
theorem contDiff_flux₂ (A B θ : ℝ) : ContDiff ℝ ∞ (flux₂ A B θ) := by unfold flux₂; fun_prop

theorem flux_wall₁ (A B θ b : ℝ) : flux₁ A B θ (0, b) = 0 := by
  simp only [flux₁, Fin.sum_univ_six, orb, mul_zero, zero_add]
  ring

theorem flux_wall₂ (A B θ a : ℝ) : flux₂ A B θ (a, 0) = 0 := by
  simp only [flux₂, Fin.sum_univ_six, orb, mul_zero, add_zero]
  ring

/-- On the third edge the phases agree modulo `2π` because the frequencies are integers. -/
theorem flux_wall₃ (k : Index) (θ a : ℝ) :
    flux₁ (((k.1 : ℝ) - k.2) / 3) ((2 * (k.1 : ℝ) + k.2) / 3) θ (a, 1 - a) +
      flux₂ (((k.1 : ℝ) - k.2) / 3) ((2 * (k.1 : ℝ) + k.2) / 3) θ (a, 1 - a) = 0 := by
  simp only [flux₁, flux₂, Fin.sum_univ_six, orb]
  set A : ℝ := ((k.1 : ℝ) - k.2) / 3 with hA
  set B : ℝ := (2 * (k.1 : ℝ) + k.2) / 3 with hB
  have e1 : sin (2 * π * (A * a + B * (1 - a)) + θ) =
      sin (2 * π * (-B * a + -A * (1 - a)) + θ) := by
    rw [← sin_add_int_mul_two_pi (2 * π * (-B * a + -A * (1 - a)) + θ) k.1]
    congr 1; rw [hA, hB]; ring
  have e2 : sin (2 * π * (A * a + (A - B) * (1 - a)) + θ) =
      sin (2 * π * ((B - A) * a + -A * (1 - a)) + θ) := by
    rw [← sin_add_int_mul_two_pi (2 * π * ((B - A) * a + -A * (1 - a)) + θ) (-k.2)]
    congr 1; rw [hA, hB]; push_cast; ring
  have e3 : sin (2 * π * ((B - A) * a + B * (1 - a)) + θ) =
      sin (2 * π * (-B * a + (A - B) * (1 - a)) + θ) := by
    rw [← sin_add_int_mul_two_pi (2 * π * (-B * a + (A - B) * (1 - a)) + θ) (k.1 + k.2)]
    congr 1; rw [hA, hB]; push_cast; ring
  rw [e1, e2, e3]
  ring

theorem hasFDerivAt_phase (α β θ : ℝ) (p : P) :
    HasFDerivAt (fun p : P => 2 * π * (α * p.1 + β * p.2) + θ)
      ((2 * π) • (α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (((hasFDerivAt_fst.const_mul α).add (hasFDerivAt_snd.const_mul β)).const_mul (2 * π)).add_const θ

theorem fderiv_wave (α β θ : ℝ) (p w : P) :
    fderiv ℝ (wave α β θ) p w =
      -(2 * π) * (α * w.1 + β * w.2) * sin (2 * π * (α * p.1 + β * p.2) + θ) := by
  have h := (hasFDerivAt_phase α β θ p).cos
  unfold wave
  rw [h.fderiv]
  simp
  ring

theorem fderiv_avg_wave (A B θ : ℝ) (p w : P) :
    fderiv ℝ (avg (wave A B θ)) p w = (∑ j, -(2 * π) * ((orb A B j).1 * w.1 + (orb A B j).2 * w.2) *
      sin (2 * π * ((orb A B j).1 * p.1 + (orb A B j).2 * p.2) + θ)) / 6 := by
  have e : avg (wave A B θ) = fun p => (∑ j, wave (orb A B j).1 (orb A B j).2 θ p) * (1 / 6) := by
    funext p; rw [avg_wave]; ring
  have h : HasFDerivAt (fun p => (∑ j, wave (orb A B j).1 (orb A B j).2 θ p) * (1 / 6))
      ((1 / 6 : ℝ) • ∑ j, fderiv ℝ (wave (orb A B j).1 (orb A B j).2 θ) p) p :=
    (HasFDerivAt.fun_sum fun j _ =>
      ((contDiff_wave _ _ θ).differentiable (by simp) p).hasFDerivAt).mul_const (1 / 6)
  rw [e, h.fderiv, smul_apply, ContinuousLinearMap.sum_apply]
  simp only [fderiv_wave, smul_eq_mul]
  ring

theorem fderiv_sin_sum (c : Fin 6 → ℝ) (A B θ : ℝ) (p w : P) :
    fderiv ℝ (fun p : P => -(π / 4) * ∑ j, c j *
      sin (2 * π * ((orb A B j).1 * p.1 + (orb A B j).2 * p.2) + θ)) p w =
    -(π / 4) * ∑ j, c j * (2 * π * ((orb A B j).1 * w.1 + (orb A B j).2 * w.2) *
      wave (orb A B j).1 (orb A B j).2 θ p) := by
  have h : HasFDerivAt (fun p : P => -(π / 4) * ∑ j, c j *
      sin (2 * π * ((orb A B j).1 * p.1 + (orb A B j).2 * p.2) + θ)) _ p :=
    (HasFDerivAt.fun_sum fun j _ =>
      ((hasFDerivAt_phase (orb A B j).1 (orb A B j).2 θ p).sin).const_mul (c j)).const_mul (-(π / 4))
  rw [h.fderiv, smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [wave]
  ring

/-- The divergence of the flux: the eigenvalue is `6 π² (A² - A B + B²)`. -/
theorem div_flux (A B θ : ℝ) (p : P) :
    fderiv ℝ (flux₁ A B θ) p (1, 0) + fderiv ℝ (flux₂ A B θ) p (0, 1) =
      -(6 * π ^ 2 * (A ^ 2 - A * B + B ^ 2)) * avg (wave A B θ) p := by
  unfold flux₁ flux₂
  rw [fderiv_sin_sum, fderiv_sin_sum, avg_wave]
  simp only [Fin.sum_univ_six, orb]
  ring

/-- The gradient of a function given in the coordinates `P`. -/
theorem gradient_comp_symm {Ψ : P → ℝ} (h : Differentiable ℝ Ψ) (x : V) :
    gradient (fun x => Ψ (embed.symm x)) x =
      embed ((2 * fderiv ℝ Ψ (embed.symm x) (1, 0) - fderiv ℝ Ψ (embed.symm x) (0, 1)) / 3,
        (2 * fderiv ℝ Ψ (embed.symm x) (0, 1) - fderiv ℝ Ψ (embed.symm x) (1, 0)) / 3) := by
  refine ext_inner_right ℝ fun w => ?_
  have hd : HasFDerivAt (fun x => Ψ (embed.symm x))
      ((fderiv ℝ Ψ (embed.symm x)).comp (embed.symm : V →L[ℝ] P)) x :=
    (h (embed.symm x)).hasFDerivAt.comp x embed.symm.hasFDerivAt
  rw [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv]
  obtain ⟨p, rfl⟩ := embed.surjective w
  rw [inner_embed]
  have e : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have e2 : fderiv ℝ Ψ (embed.symm x) p =
      p.1 * fderiv ℝ Ψ (embed.symm x) (1, 0) + p.2 * fderiv ℝ Ψ (embed.symm x) (0, 1) := by
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]; rfl
  change fderiv ℝ Ψ (embed.symm x) (embed.symm (embed p)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, e2]
  simp only [dot]
  ring

theorem hasWeakGrad_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    Body.HasWeakGrad tri f (gradient f) where
  memLp := Body.memLp_of_continuousOn isCompact_tri nonempty_interior_tri
    hf.continuous.continuousOn 2
  memLp_grad := by
    have := Body.isProbabilityMeasure_vol isCompact_tri nonempty_interior_tri
    have hc : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv (by simp))
    obtain ⟨B, hB⟩ := isCompact_tri.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable B ((Body.ae_mem_vol isCompact_tri).mono hB)
  integral_eq φ h1 h2 h3 w :=
    Neumann.weakGrad_of_contDiff (hf.of_le (by simp)) φ ⟨h1, h2, h3⟩ w

/-- **The averaged torus waves are weak Neumann eigenfunctions** of `-(9/4) Δ` on the triangle, with
eigenvalue `2 π² Q`. The test functions range over all of `H¹(tri)`. -/
theorem avg_tw_eigen (k : Index) (θ : ℝ) :
    ∃ G, Body.HasWeakGrad tri (fun x => avg (tw k θ) (embed.symm x)) G ∧
      ∀ v Gv, Body.HasWeakGrad tri v Gv → Body.form tri speed G Gv =
        2 * π ^ 2 * Q k.1 k.2 * ∫ x, avg (tw k θ) (embed.symm x) * v x ∂Body.vol tri := by
  set A : ℝ := ((k.1 : ℝ) - k.2) / 3 with hA
  set B : ℝ := (2 * (k.1 : ℝ) + k.2) / 3 with hB
  have htw : tw k θ = wave A B θ := rfl
  have hs : ContDiff ℝ ∞ (avg (wave A B θ)) := by
    have e : avg (wave A B θ) = fun p => (∑ j, wave (orb A B j).1 (orb A B j).2 θ p) / 6 :=
      funext (avg_wave A B θ)
    rw [e]
    exact (ContDiff.sum fun j _ => contDiff_wave _ _ θ).div_const 6
  refine ⟨gradient (fun x => avg (wave A B θ) (embed.symm x)),
    hasWeakGrad_smooth (hs.comp embed.symm.contDiff), fun v Gv hv => ?_⟩
  have key := div_tri ((contDiff_flux₁ A B θ).of_le (by simp)) ((contDiff_flux₂ A B θ).of_le (by simp))
    (flux_wall₁ A B θ) (flux_wall₂ A B θ) (flux_wall₃ k θ) hv
  have e1 : ∀ x : V, speed (gradient (fun x => avg (wave A B θ) (embed.symm x)) x) =
      embed (flux₁ A B θ (embed.symm x), flux₂ A B θ (embed.symm x)) := by
    intro x
    refine (congrArg speed (gradient_comp_symm (hs.differentiable (by simp)) x)).trans ?_
    rw [speed_apply, ← map_smul]
    congr 1
    simp only [fderiv_avg_wave, flux₁, flux₂, Fin.sum_univ_six, mul_one, mul_zero, add_zero, zero_add]
    ext
    · simp only [Prod.smul_mk, smul_eq_mul]; ring
    · simp only [Prod.smul_mk, smul_eq_mul]; ring
  have e2 : 6 * π ^ 2 * (A ^ 2 - A * B + B ^ 2) = 2 * π ^ 2 * Q k.1 k.2 := by
    rw [hA, hB, Q]; ring
  simp only [div_flux, e2] at key
  rw [htw, Body.form, ← integral_const_mul]
  simp only [e1]
  rw [eq_neg_of_add_eq_zero_left key, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  ring

/-- Heat kernels of `(9/4) Δ` on the triangle multiply the averaged waves by `exp (-2π² t Q)`. -/
theorem heatOp_avg_tw {q : ℝ → V → V → ℝ} (hq : Body.IsHeatKernel tri speed q) {t : ℝ} (ht : 0 < t)
    {x : V} (hx : x ∈ tri) (k : Index) (θ : ℝ) :
    ∫ y, q t x y * avg (tw k θ) (embed.symm y) ∂Body.vol tri =
      exp (-2 * π ^ 2 * t * Q k.1 k.2) * avg (tw k θ) (embed.symm x) := by
  obtain ⟨G, hG, he⟩ := avg_tw_eigen k θ
  have hc : Continuous fun x => avg (tw k θ) (embed.symm x) := by
    have h : Continuous (tw k θ) := (contDiff_wave _ _ θ).continuous
    have h' : Continuous (avg (tw k θ)) := by
      unfold avg S T; fun_prop
    exact h'.comp embed.symm.continuous
  have h := heatOp_eigen isCompact_tri convex_tri nonempty_interior_tri isPosDef_speed hq
    hc.continuousOn hG he ht hx
  refine h.trans ?_
  congr 2
  ring

end ReflectedFiber.TriangleFold
