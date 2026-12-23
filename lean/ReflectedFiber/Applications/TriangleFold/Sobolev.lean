module

public import ReflectedFiber.Applications.TriangleFold.Fold
public import ReflectedFiber.Applications.TriangleFold.Modes
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Folding preserves `H¹` and its energy

`HasTorusGrad F G`: the function `F` on the flat torus has weak gradient `G`, tested against smooth
periodic functions and integrated over the fundamental hexagon.

* `hasTorusGrad_lift`: the pullback of an element of `H¹(tri)` under folding is in `H¹` of the torus.
* `energy_lift`, `l2_lift`: the normalized gradient energy and the `L²` product are preserved.
* `hasWeakGrad_restrict`, `lift_restrict`: conversely every invariant element of `H¹` of the torus is
  the pullback of its restriction, with the same energy.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

/-- `F ∈ H¹` of the flat torus with weak gradient `G`, in the coordinates `P` with metric `dot`. -/
structure HasTorusGrad (F : P → ℝ) (G : P → P) : Prop where
  memLp : MemLp F 2 (volume.restrict hexP)
  memLp_grad : MemLp G 2 (volume.restrict hexP)
  integral_eq : ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → Periodic φ → ∀ w,
    ∫ p in hexP, F p * fderiv ℝ φ p w = -∫ p in hexP, φ p * dot (G p) w

/-- The pullback of a gradient field: on the sector `g (triP)` it is `g ∘ G ∘ g⁻¹`. -/
def liftGrad (Gv : V → V) (p : P) : P :=
  ∑ i : Fin 6, (groupElem i '' triP).indicator
    (fun p => groupElem i (embed.symm (Gv (embed ((groupElem i).symm p))))) p

theorem ae_sector_unique (i : Fin 6) :
    ∀ᵐ p ∂volume.restrict triP, ∀ j, j ≠ i → groupElem i p ∉ groupElem j '' triP := by
  rw [ae_all_iff]
  intro j
  by_cases hij : j = i
  · exact .of_forall fun p h => (h hij).elim
  have h1 : ∀ᵐ p : P, p ∉ (groupElem i '' triP) ∩ (groupElem j '' triP) :=
    measure_eq_zero_iff_ae_notMem.1 (aedisjoint_sectors (Ne.symm hij))
  have h2 := (measurePreserving_groupElem i).quasiMeasurePreserving.ae h1
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem isClosed_triP.measurableSet] with p a b _ c
  exact a ⟨mem_image_of_mem _ b, c⟩

theorem liftGrad_ae (Gv : V → V) (i : Fin 6) :
    ∀ᵐ p ∂volume.restrict triP,
      liftGrad Gv (groupElem i p) = groupElem i (embed.symm (Gv (embed p))) := by
  filter_upwards [ae_sector_unique i, ae_restrict_mem isClosed_triP.measurableSet] with p h hp
  rw [liftGrad, Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (h j hj) _) (by simp),
    indicator_of_mem (mem_image_of_mem _ hp), ContinuousLinearEquiv.symm_apply_apply]

theorem memLp_triP {E : Type*} [NormedAddCommGroup E] {f : V → E} :
    MemLp (fun p => f (embed p)) 2 (volume.restrict triP) ↔ MemLp f 2 (Body.vol tri) := by
  have h1 : MemLp f 2 (Body.vol tri) ↔
      MemLp (fun p => f (embed p)) 2 (ProbabilityTheory.cond (volume : Measure P) triP) := by
    rw [← measurePreserving_embed.map_eq]
    exact embed.toHomeomorph.measurableEmbedding.memLp_map_measure_iff
  have h0 : volume triP ≠ 0 := fun h => by
    have := volumeReal_triP; rw [measureReal_def, h] at this; norm_num at this
  have ht : volume triP ≠ ⊤ := isCompact_triP.measure_lt_top.ne
  rw [h1, ProbabilityTheory.cond]
  refine ⟨fun h => h.smul_measure (ENNReal.inv_ne_top.2 h0), fun h => ?_⟩
  have h2 := h.smul_measure ht
  rwa [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul] at h2

/-- Square integrability on the hexagon can be checked on the six sectors. -/
theorem memLp_hexP {E : Type*} [NormedAddCommGroup E] {f : P → E}
    (h : ∀ i, MemLp (fun p => f (groupElem i p)) 2 (volume.restrict triP)) :
    MemLp f 2 (volume.restrict hexP) := by
  have h1 (i : Fin 6) : MemLp f 2 (volume.restrict (groupElem i '' triP)) := by
    have hm := (groupElem i).toHomeomorph.measurableEmbedding
    have hr : (volume.restrict triP).map (groupElem i) = volume.restrict (groupElem i '' triP) := by
      have := hm.restrict_map (volume : Measure P) (groupElem i '' triP)
      change ((volume : Measure P).map (groupElem i)).restrict _ =
        (volume.restrict (groupElem i ⁻¹' (groupElem i '' triP))).map (groupElem i) at this
      rw [(measurePreserving_groupElem i).map_eq,
        preimage_image_eq _ (groupElem i).injective] at this
      exact this.symm
    rw [← hr]
    exact hm.memLp_map_measure_iff.2 (h i)
  have h2 (s : Finset (Fin 6)) : MemLp f 2 (volume.restrict (⋃ i ∈ s, groupElem i '' triP)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (memLp_add_measure.2 ⟨h1 i, ih⟩).mono_measure (Measure.restrict_union_le _ _)
  have h3 := h2 Finset.univ
  simpa only [Finset.mem_univ, iUnion_true, ← hexP_eq_iUnion] using h3

theorem memLp_sector {E : Type*} [NormedAddCommGroup E] {f : P → E}
    (h : MemLp f 2 (volume.restrict hexP)) : MemLp f 2 (volume.restrict triP) := by
  refine h.mono_measure (Measure.restrict_mono_set _ fun p hp => ?_)
  rw [mem_hexP, hn_of_mem_triP hp]
  exact hp.2.2

theorem memLp_lift {f : V → ℝ} (h : MemLp f 2 (Body.vol tri)) :
    MemLp (fun p => f (embed (fold p))) 2 (volume.restrict hexP) := by
  refine memLp_hexP fun i => ((memLp_congr_ae ?_).1 (memLp_triP.2 h))
  filter_upwards [ae_restrict_mem isClosed_triP.measurableSet] with p hp
  rw [fold_groupElem, fold_of_mem hp]

theorem memLp_liftGrad {Gv : V → V} (h : MemLp Gv 2 (Body.vol tri)) :
    MemLp (liftGrad Gv) 2 (volume.restrict hexP) := by
  refine memLp_hexP fun i => (memLp_congr_ae ((liftGrad_ae Gv i).mono fun p hp => hp.symm)).1 ?_
  exact ((groupElem i : P →L[ℝ] P).comp (embed.symm : V →L[ℝ] P)).comp_memLp' (memLp_triP.2 h)

theorem dot_groupElem_symm (i : Fin 6) (p w : P) :
    dot (groupElem i p) w = dot p ((groupElem i).symm w) := by
  conv_lhs => rw [← (groupElem i).apply_symm_apply w]
  exact dot_groupElem i _ _

/-- The averaged test field on the triangle. -/
def testField (φ : P → ℝ) (w p : P) : P :=
  ∑ i : Fin 6, φ (groupElem i p) • (groupElem i).symm w

theorem testField_apply (φ : P → ℝ) (w p : P) : testField φ w p =
    φ p • w + φ (S p) • S w + φ (T p) • T w + φ (S (T p)) • T (S w) + φ (T (S p)) • S (T w) +
      φ (S (T (S p))) • S (T (S w)) := by
  rw [testField, Fin.sum_univ_six]; rfl

theorem contDiff_testField {φ : P → ℝ} (h : ContDiff ℝ ∞ φ) (w : P) :
    ContDiff ℝ ∞ (testField φ w) :=
  ContDiff.sum fun i _ => (h.comp (groupElem i).contDiff).smul contDiff_const

theorem testField_wall₁ (φ : P → ℝ) (w : P) (b : ℝ) : (testField φ w (0, b)).1 = 0 := by
  rw [testField_apply]
  have h : T (0, b) = (0, b) := by simp [T]
  have h' : S (T (S (0, b))) = T (S (0, b)) := by simp [S, T]
  rw [h, h']
  simp [S, T]
  ring

theorem testField_wall₂ (φ : P → ℝ) (w : P) (a : ℝ) : (testField φ w (a, 0)).2 = 0 := by
  rw [testField_apply]
  have h : S (a, 0) = (a, 0) := by simp [S]
  rw [h]
  simp [S, T]
  ring

theorem testField_wall₃ {φ : P → ℝ} (h : Periodic φ) (w : P) (a : ℝ) :
    (testField φ w (a, 1 - a)).1 + (testField φ w (a, 1 - a)).2 = 0 := by
  rw [testField_apply]
  have e1 : φ (a, 1 - a) = φ (S (T (S (a, 1 - a)))) := by
    rw [← h 1 0 (S (T (S (a, 1 - a))))]; congr 1; ext <;> simp [S, T, period] <;> ring
  have e2 : φ (S (a, 1 - a)) = φ (T (S (a, 1 - a))) := by
    rw [← h 0 (-1) (T (S (a, 1 - a)))]; congr 1; ext <;> simp [S, T, period] <;> ring
  have e3 : φ (S (T (a, 1 - a))) = φ (T (a, 1 - a)) := by
    rw [← h (-1) (-1) (T (a, 1 - a))]; congr 1; ext <;> simp [S, T, period] <;> ring
  rw [e1, e2, e3]
  simp [S, T]
  ring

theorem div_testField {φ : P → ℝ} (h : ContDiff ℝ ∞ φ) (w p : P) :
    fderiv ℝ (fun p => (testField φ w p).1) p (1, 0) +
      fderiv ℝ (fun p => (testField φ w p).2) p (0, 1) =
      ∑ i : Fin 6, fderiv ℝ φ (groupElem i p) w := by
  have hd (i : Fin 6) : HasFDerivAt (fun p => φ (groupElem i p))
      ((fderiv ℝ φ (groupElem i p)).comp (groupElem i : P →L[ℝ] P)) p :=
    ((h.differentiable (by simp) _).hasFDerivAt).comp p (groupElem i).hasFDerivAt
  have h1 : HasFDerivAt (testField φ w) (∑ i : Fin 6,
      ((fderiv ℝ φ (groupElem i p)).comp (groupElem i : P →L[ℝ] P)).smulRight
        ((groupElem i).symm w)) p :=
    HasFDerivAt.fun_sum fun i _ => (hd i).smul_const _
  rw [h1.fst.fderiv, h1.snd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
    Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set c := (groupElem i).symm w with hc
  have e : w = c.1 • groupElem i (1, 0) + c.2 • groupElem i (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    have : c.1 • ((1 : ℝ), (0 : ℝ)) + c.2 • ((0 : ℝ), (1 : ℝ)) = c := by ext <;> simp
    rw [this, hc, ContinuousLinearEquiv.apply_symm_apply]
  conv_rhs => rw [e, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  change fderiv ℝ φ (groupElem i p) (groupElem i (1, 0)) * c.1 +
    fderiv ℝ φ (groupElem i p) (groupElem i (0, 1)) * c.2 = _
  ring

theorem bounded_mul_integrable {f : P → ℝ} {φ : P → ℝ}
    (hf : MemLp f 2 (volume.restrict hexP)) (hφ : Continuous φ) :
    IntegrableOn (fun p => f p * φ p) hexP := by
  have : IsFiniteMeasure (volume.restrict hexP) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_hexP.measure_lt_top⟩
  obtain ⟨B, hB⟩ := isCompact_hexP.exists_bound_of_continuousOn hφ.continuousOn
  have h2 : MemLp φ 2 (volume.restrict hexP) :=
    MemLp.of_bound hφ.aestronglyMeasurable B
      ((ae_restrict_mem isClosed_hexP.measurableSet).mono hB)
  exact hf.integrable_mul h2

theorem memLp_dot {G : P → P} {μ : Measure P} (h : MemLp G 2 μ) (w : P) :
    MemLp (fun p => dot (G p) w) 2 μ := by
  let L : P →L[ℝ] ℝ := (2 * w.1 + w.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (w.1 + 2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have e : (fun p => dot (G p) w) = fun p => L (G p) := by
    funext p; simp [L, dot]; ring
  rw [e]
  exact L.comp_memLp' h

/-- **Pullback under folding maps `H¹(tri)` into `H¹` of the torus.** No condition on boundary traces
is needed: the contributions of neighbouring sectors cancel. -/
theorem hasTorusGrad_lift {v : V → ℝ} {Gv : V → V} (hv : Body.HasWeakGrad tri v Gv) :
    HasTorusGrad (fun p => v (embed (fold p))) (liftGrad Gv) where
  memLp := memLp_lift hv.memLp
  memLp_grad := memLp_liftGrad hv.memLp_grad
  integral_eq φ hφ hper w := by
    have hc' : Continuous fun p => fderiv ℝ φ p w :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : IntegrableOn (fun p => v (embed (fold p)) * fderiv ℝ φ p w) hexP :=
      bounded_mul_integrable (memLp_lift hv.memLp) hc'
    have i2 : IntegrableOn (fun p => φ p * dot (liftGrad Gv p) w) hexP := by
      simpa only [mul_comm] using
        bounded_mul_integrable (memLp_dot (memLp_liftGrad hv.memLp_grad) w) hφ.continuous
    rw [setIntegral_hexP_sum i1, setIntegral_hexP_sum i2,
      ← integral_finsetSum _ fun i _ => integrableOn_sector i1 i,
      ← integral_finsetSum _ fun i _ => integrableOn_sector i2 i]
    have hs := contDiff_testField hφ w
    have key := div_tri (z₁ := fun p => (testField φ w p).1) (z₂ := fun p => (testField φ w p).2)
      ((contDiff_fst.comp hs).of_le (by simp)) ((contDiff_snd.comp hs).of_le (by simp))
      (testField_wall₁ φ w) (testField_wall₂ φ w) (testField_wall₃ hper w) hv
    simp only [div_testField hφ, integral_vol_tri, ContinuousLinearEquiv.symm_apply_apply,
      smul_eq_mul] at key
    have e1 : ∫ p in triP, ∑ i, v (embed (fold (groupElem i p))) * fderiv ℝ φ (groupElem i p) w =
        ∫ p in triP, (∑ i, fderiv ℝ φ (groupElem i p) w) * v (embed p) := by
      refine setIntegral_congr_fun isClosed_triP.measurableSet fun p hp => ?_
      simp only [fold_groupElem, fold_of_mem hp]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e2 : ∫ p in triP, ∑ i, φ (groupElem i p) * dot (liftGrad Gv (groupElem i p)) w =
        ∫ p in triP, ⟪embed ((testField φ w p).1, (testField φ w p).2), Gv (embed p)⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (liftGrad_ae Gv)] with p hp
      obtain ⟨g, hg⟩ := embed.surjective (Gv (embed p))
      rw [Prod.mk.eta, ← hg, inner_embed]
      simp only [hp, dot_groupElem_symm, ← hg, ContinuousLinearEquiv.symm_apply_apply, testField]
      simp only [dot, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    linarith

theorem integrable_dot {G G' : P → P} {μ : Measure P} (h : MemLp G 2 μ) (h' : MemLp G' 2 μ) :
    Integrable (fun p => dot (G p) (G' p)) μ := by
  have a := (embed : P →L[ℝ] V).comp_memLp' h
  have b := (embed : P →L[ℝ] V).comp_memLp' h'
  have c := (a.norm.integrable_mul b.norm).mono' (a.aestronglyMeasurable.inner b.aestronglyMeasurable)
    (.of_forall fun p => norm_inner_le_norm (𝕜 := ℝ) _ _)
  refine c.congr (.of_forall fun p => ?_)
  exact inner_embed _ _

/-- **The normalized gradient energy is preserved**, for the form of `(9/4) Δ`. The left side is the
mean over the torus, whose fundamental hexagon has area three in the coordinates `P`. -/
theorem energy_lift {Gv Gv' : V → V} (h : MemLp Gv 2 (Body.vol tri))
    (h' : MemLp Gv' 2 (Body.vol tri)) :
    (1 / 3) * ∫ p in hexP, (9 / 4) * dot (liftGrad Gv p) (liftGrad Gv' p) =
      Body.form tri speed Gv Gv' := by
  have hi : IntegrableOn (fun p => dot (liftGrad Gv p) (liftGrad Gv' p)) hexP :=
    integrable_dot (memLp_liftGrad h) (memLp_liftGrad h')
  have e (i : Fin 6) : ∫ p in triP, dot (liftGrad Gv (groupElem i p)) (liftGrad Gv' (groupElem i p)) =
      ∫ p in triP, ⟪Gv (embed p), Gv' (embed p)⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [liftGrad_ae Gv i, liftGrad_ae Gv' i] with p a b
    rw [a, b, dot_groupElem, ← inner_embed, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [integral_const_mul, setIntegral_hexP_sum hi, Body.form]
  simp only [e, speed_apply, real_inner_smul_left, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [integral_const_mul, integral_vol_tri, smul_eq_mul]
  push_cast
  ring

/-- **Pullback is an `L²` isometry.** -/
theorem l2_lift {f g : V → ℝ} (hf : MemLp f 2 (Body.vol tri)) (hg : MemLp g 2 (Body.vol tri)) :
    ∫ u in Set.Icc (0 : P) (1, 1), f (foldTorus u) * g (foldTorus u) =
      ∫ x, f x * g x ∂Body.vol tri := by
  have h := measurePreserving_fold
  rw [← h.map_eq] at hf hg ⊢
  exact (integral_map h.measurable.aemeasurable
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).symm

/-! ### The converse: invariant functions descend -/

/-- The periodization of a function. -/
def per (φ : P → ℝ) (p : P) : ℝ := ∑' m : Index, φ (p + period ((m.1 : ℝ), (m.2 : ℝ)))

theorem per_periodic (φ : P → ℝ) : Periodic (per φ) := fun m n p => by
  rw [per, per, ← (Equiv.addRight ((m, n) : Index)).tsum_eq
    (fun k : Index => φ (p + period ((k.1 : ℝ), (k.2 : ℝ))))]
  refine tsum_congr fun k => congrArg φ ?_
  rw [add_assoc, ← period_add]
  congr 2
  ext
  · simp; ring
  · simp; ring

/-- Only finitely many periods matter near a given point. -/
theorem per_eq_sum {φ : P → ℝ} (h : ∀ p, φ p ≠ 0 → hn p ≤ 1) (p₀ : P) :
    ∃ s : Finset Index, ∀ p, hn (p - p₀) < 1 →
      per φ p = ∑ m ∈ s, φ (p + period ((m.1 : ℝ), (m.2 : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (hn p₀ + 2)
  refine ⟨Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N, fun p hp => ?_⟩
  refine tsum_eq_sum fun m hm => ?_
  by_contra hne
  apply hm
  have h1 := h _ hne
  have h2 := hn_add_le (p + period ((m.1 : ℝ), (m.2 : ℝ))) (-(p - p₀))
  have h3 := hn_add_le (p + period ((m.1 : ℝ), (m.2 : ℝ)) + -(p - p₀)) (-p₀)
  rw [show p + period ((m.1 : ℝ), (m.2 : ℝ)) + -(p - p₀) + -p₀ = period ((m.1 : ℝ), (m.2 : ℝ)) by
    abel, hn_neg] at h3
  rw [hn_neg] at h2
  have h4 : hn (period ((m.1 : ℝ), (m.2 : ℝ))) ≤ N := by linarith
  obtain ⟨a, b, c⟩ := hn_le.1 h4
  simp only [period] at a b c
  rw [abs_le] at a b c
  have a1 : -(N : ℤ) ≤ m.1 - 2 * m.2 := by exact_mod_cast a.1
  have a2 : m.1 - 2 * m.2 ≤ (N : ℤ) := by exact_mod_cast a.2
  have b1 : -(N : ℤ) ≤ m.1 + m.2 := by exact_mod_cast b.1
  have b2 : m.1 + m.2 ≤ (N : ℤ) := by exact_mod_cast b.2
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

theorem hn_nhds (p₀ : P) : ∀ᶠ p in 𝓝 p₀, hn (p - p₀) < 1 := by
  have h : Continuous fun p => hn (p - p₀) := continuous_hn.comp (continuous_id.sub continuous_const)
  refine (isOpen_lt h continuous_const).mem_nhds ?_
  change hn (p₀ - p₀) < 1
  simp [hn]

theorem contDiff_per {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ∀ p, φ p ≠ 0 → hn p ≤ 1) :
    ContDiff ℝ ∞ (per φ) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨s, hs⟩ := per_eq_sum h p₀
  have h1 : ContDiff ℝ ∞ fun p => ∑ m ∈ s, φ (p + period ((m.1 : ℝ), (m.2 : ℝ))) :=
    ContDiff.sum fun m _ => hφ.comp (contDiff_id.add contDiff_const)
  exact h1.contDiffAt.congr_of_eventuallyEq ((hn_nhds p₀).mono hs)

/-- Inside the hexagon the periodization is the function itself. -/
theorem per_eq {φ : P → ℝ} (h : ∀ p, φ p ≠ 0 → hn p ≤ 1) {p : P} (hp : hn p < 1) :
    per φ p = φ p := by
  rw [per, tsum_eq_single 0]
  · congr 1
    ext <;> simp [period]
  · intro m hm
    by_contra hne
    have h1 := h _ hne
    have h2 := two_le_hn_period hm
    have h3 := hn_add_le (p + period ((m.1 : ℝ), (m.2 : ℝ))) (-p)
    rw [show p + period ((m.1 : ℝ), (m.2 : ℝ)) + -p = period ((m.1 : ℝ), (m.2 : ℝ)) by abel,
      hn_neg] at h3
    linarith

theorem ae_hexP_interior : ∀ᵐ p ∂volume.restrict hexP, hn p < 1 := by
  filter_upwards [ae_restrict_of_ae ae_off_lines, ae_restrict_mem isClosed_hexP.measurableSet]
    with p h1 h2
  exact lt_of_le_of_ne h2 h1.2

/-- Weak derivatives on the torus may be tested with functions supported in the hexagon. -/
theorem HasTorusGrad.test {F : P → ℝ} {G : P → P} (h : HasTorusGrad F G) {φ : P → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ p, φ p ≠ 0 → hn p ≤ 1) (w : P) :
    ∫ p in hexP, F p * fderiv ℝ φ p w = -∫ p in hexP, φ p * dot (G p) w := by
  have h1 := h.integral_eq _ (contDiff_per hφ hs) (per_periodic φ) w
  have e1 : ∫ p in hexP, F p * fderiv ℝ (per φ) p w = ∫ p in hexP, F p * fderiv ℝ φ p w := by
    refine integral_congr_ae ?_
    filter_upwards [ae_hexP_interior] with p hp
    have : per φ =ᶠ[𝓝 p] φ := by
      filter_upwards [(isOpen_lt continuous_hn continuous_const).mem_nhds hp] with r hr
      exact per_eq hs hr
    rw [this.fderiv_eq]
  have e2 : ∫ p in hexP, per φ p * dot (G p) w = ∫ p in hexP, φ p * dot (G p) w := by
    refine integral_congr_ae ?_
    filter_upwards [ae_hexP_interior] with p hp
    rw [per_eq hs hp]
  rw [← e1, ← e2, h1]

/-- The weak gradient on the torus is unique. -/
theorem HasTorusGrad.unique {F : P → ℝ} {G G' : P → P} (h : HasTorusGrad F G)
    (h' : HasTorusGrad F G') : G =ᵐ[volume.restrict hexP] G' := by
  have hfin : IsFiniteMeasure (volume.restrict hexP) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_hexP.measure_lt_top⟩
  have key (w : P) : ∀ᵐ p ∂volume.restrict hexP, dot (G p) w - dot (G' p) w = 0 := by
    have hU : IsOpen {p : P | hn p < 1} := isOpen_lt continuous_hn continuous_const
    have hsub : {p : P | hn p < 1} ⊆ hexP := fun p (hp : hn p < 1) => mem_hexP.2 hp.le
    have hm : MemLp (fun p => dot (G p) w - dot (G' p) w) 2 (volume.restrict hexP) :=
      (memLp_dot h.memLp_grad w).sub (memLp_dot h'.memLp_grad w)
    have hi : IntegrableOn (fun p => dot (G p) w - dot (G' p) w) hexP :=
      hm.integrable (by norm_num)
    have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure P))
      ((hi.mono_set hsub).locallyIntegrableOn)
      fun g hg _ hgs => ?_
    · filter_upwards [ae_restrict_of_ae h1, ae_hexP_interior] with p a b using a b
    · have hsupp (p : P) (hp : g p ≠ 0) : hn p ≤ 1 :=
        le_of_lt (hgs (subset_tsupport g hp))
      have t1 := h.test hg hsupp w
      have t2 := h'.test hg hsupp w
      have i1 : IntegrableOn (fun p => g p * dot (G p) w) hexP := by
        simpa only [mul_comm] using
          bounded_mul_integrable (memLp_dot h.memLp_grad w) hg.continuous
      have i2 : IntegrableOn (fun p => g p * dot (G' p) w) hexP := by
        simpa only [mul_comm] using
          bounded_mul_integrable (memLp_dot h'.memLp_grad w) hg.continuous
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := hexP)
        (fun p hp => by
          have : g p = 0 := by_contra fun hne => hp (hsupp p hne)
          rw [this, zero_smul])]
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub i1 i2]
      linarith
  filter_upwards [key (1, 0), key (0, 1)] with p a b
  simp only [dot, mul_one, mul_zero, add_zero, zero_add] at a b
  ext <;> linarith

/-- **Restriction to the triangle maps `H¹` of the torus into `H¹(tri)`.** -/
theorem hasWeakGrad_restrict {F : P → ℝ} {G : P → P} (h : HasTorusGrad F G) :
    Body.HasWeakGrad tri (fun x => F (embed.symm x)) (fun x => embed (G (embed.symm x))) where
  memLp := memLp_triP.1 (by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using memLp_sector h.memLp)
  memLp_grad := memLp_triP.1 (by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (embed : P →L[ℝ] V).comp_memLp' (memLp_sector h.memLp_grad))
  integral_eq φ h1 h2 h3 w := by
    obtain ⟨w, rfl⟩ := embed.surjective w
    have hs : ContDiff ℝ ∞ fun p => φ (embed p) := h1.comp embed.contDiff
    have hz (p : P) (hp : p ∉ triP) : φ (embed p) = 0 := by
      by_contra hne
      exact hp (embed_mem_tri.1 (interior_subset (h3 (subset_tsupport φ hne))))
    have hd (p : P) : fderiv ℝ (fun p => φ (embed p)) p w = fderiv ℝ φ (embed p) (embed w) := by
      have : HasFDerivAt (fun p => φ (embed p)) ((fderiv ℝ φ (embed p)).comp (embed : P →L[ℝ] V)) p :=
        ((h1.differentiable (by simp) _).hasFDerivAt).comp p embed.hasFDerivAt
      rw [this.fderiv]; rfl
    have hz' (p : P) (hp : p ∉ triP) : fderiv ℝ φ (embed p) = 0 := by
      by_contra hne
      exact hp (embed_mem_tri.1 (interior_subset (h3 (support_fderiv_subset ℝ hne))))
    have hsub : triP ⊆ hexP := fun p hp => by
      rw [mem_hexP, hn_of_mem_triP hp]; exact hp.2.2
    have t := h.test hs (fun p hp => by
      by_contra hne
      exact hp (hz p fun hm => hne (hsub hm))) w
    simp only [hd] at t
    rw [integral_vol_tri, integral_vol_tri]
    simp only [ContinuousLinearEquiv.symm_apply_apply, inner_embed, smul_eq_mul]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_hexP.measurableSet hsub
        (fun p hp => by rw [hz' p hp.2]; simp),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_hexP.measurableSet hsub
        (fun p hp => by rw [hz p hp.2, zero_mul])] at t
    rw [t]
    ring

/-- **Every invariant element of `H¹` of the torus is the pullback of its restriction**, gradient
included. With `energy_lift` the restriction has the same energy. -/
theorem lift_restrict {F : P → ℝ} {G : P → P} (h : HasTorusGrad F G) (hp : Periodic F)
    (hS : ∀ p, F (S p) = F p) (hT : ∀ p, F (T p) = F p) :
    G =ᵐ[volume.restrict hexP] liftGrad fun x => embed (G (embed.symm x)) := by
  have h1 := hasTorusGrad_lift (hasWeakGrad_restrict h)
  have e : (fun p => F (embed.symm (embed (fold p)))) = F :=
    funext fun p => by
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact (eq_of_invariant hp hS hT p).symm
  rw [e] at h1
  exact h.unique h1

theorem energy_restrict {F : P → ℝ} {G : P → P} (h : HasTorusGrad F G) (hp : Periodic F)
    (hS : ∀ p, F (S p) = F p) (hT : ∀ p, F (T p) = F p) :
    (1 / 3) * ∫ p in hexP, (9 / 4) * dot (G p) (G p) =
      Body.form tri speed (fun x => embed (G (embed.symm x))) fun x => embed (G (embed.symm x)) := by
  have h1 := (hasWeakGrad_restrict h).memLp_grad
  rw [← energy_lift h1 h1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [lift_restrict h hp hS hT] with p hp
  rw [← hp]

end ReflectedFiber.TriangleFold
