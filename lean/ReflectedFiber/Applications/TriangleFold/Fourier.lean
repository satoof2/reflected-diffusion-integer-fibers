module

public import ReflectedFiber.Applications.TriangleFold.Base
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fourier inversion on the square

`fourier_inversion`: a continuous function on `ℝ²` with periods `ℤ²` and summable Fourier
coefficients is the sum of its Fourier series at every point. This is the theorem of Mathlib on
`UnitAddTorus (Fin 2)`, restated with integrals over the unit square.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set Topology

/-- The character of the square torus with frequency `k`. -/
def char (k : Index) (u : P) : ℂ := Complex.exp ((2 * π * (k.1 * u.1 + k.2 * u.2) : ℝ) * Complex.I)

/-- The projection of the plane to the torus. -/
def toTorus (u : Fin 2 → ℝ) : UnitAddTorus (Fin 2) := fun i => (u i : UnitAddCircle)

theorem isOpenQuotientMap_toTorus : IsOpenQuotientMap toTorus :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem mFourier_toTorus (n : Fin 2 → ℤ) (u : Fin 2 → ℝ) :
    UnitAddTorus.mFourier n (toTorus u) = char (n 0, n 1) (u 0, u 1) := by
  change ∏ i, fourier (n i) ((u i : ℝ) : UnitAddCircle) = _
  rw [Fin.prod_univ_two, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add, char]
  congr 1
  push_cast
  ring

theorem fourier_inversion {H : P → ℝ} (hc : Continuous H)
    (hp : ∀ (m n : ℤ) (u : P), H (u + ((m : ℝ), (n : ℝ))) = H u) {c : Index → ℂ}
    (hcoef : ∀ k, ∫ u in Set.Icc (0 : P) (1, 1), char (-k) u * (H u : ℂ) = c k)
    (hs : Summable c) (u : P) : HasSum (fun k => c k * char k u) (H u) := by
  let g : C(Fin 2 → ℝ, ℂ) := ⟨fun a => ((H (a 0, a 1) : ℝ) : ℂ), by fun_prop⟩
  let π₀ : C(Fin 2 → ℝ, UnitAddTorus (Fin 2)) := ⟨toTorus, isOpenQuotientMap_toTorus.continuous⟩
  have hq : IsQuotientMap π₀ := isOpenQuotientMap_toTorus.isQuotientMap
  have hlift : Function.FactorsThrough g π₀ := by
    intro a b hab
    change ((H (a 0, a 1) : ℝ) : ℂ) = H (b 0, b 1)
    have h (i : Fin 2) : ∃ m : ℤ, a i = b i + m := by
      have h1 : ((a i : ℝ) : UnitAddCircle) = (b i : ℝ) := congrFun hab i
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 h1)
      refine ⟨m, ?_⟩
      rw [zsmul_eq_mul, mul_one] at hm
      linarith
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    rw [hm, hn, ← hp m n (b 0, b 1)]
    rfl
  let f : C(UnitAddTorus (Fin 2), ℂ) := hq.lift g hlift
  have hf (a : Fin 2 → ℝ) : f (toTorus a) = H (a 0, a 1) :=
    DFunLike.congr_fun (hq.lift_comp g hlift) a
  have hcf (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff f n = c (n 0, n 1) := by
    rw [← hcoef, UnitAddTorus.mFourierCoeff_eq_integral f n 0]
    have hmp := (measurePreserving_finTwoArrow (volume : Measure ℝ))
    rw [← setIntegral_congr_set (μ := (volume : Measure P)) (s := Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1)
      (t := Set.Icc (0 : P) (1, 1))]
    · have h2 := hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
        (fun u : P => char (-(n 0, n 1)) u * (H u : ℂ)) (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1)
      refine Eq.trans ?_ h2
      have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} =
          MeasurableEquiv.finTwoArrow ⁻¹' (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) := by
        ext x
        simp [Fin.forall_fin_two, MeasurableEquiv.finTwoArrow]
      rw [hset]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change UnitAddTorus.mFourier (-n) (toTorus x) • f (toTorus x) = _
      rw [mFourier_toTorus, hf, smul_eq_mul]
      rfl
    · rw [← Set.Icc_prod_Icc, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  have hsum : Summable (UnitAddTorus.mFourierCoeff f) := by
    have : UnitAddTorus.mFourierCoeff f = c ∘ (finTwoArrowEquiv ℤ) := funext hcf
    rw [this]
    exact (finTwoArrowEquiv ℤ).summable_iff.2 hs
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum (toTorus ![u.1, u.2])
  rw [hf] at h
  refine (finTwoArrowEquiv ℤ).hasSum_iff.1 (h.congr_fun fun n => ?_)
  rw [smul_eq_mul, hcf, mFourier_toTorus]
  rfl

end ReflectedFiber.TriangleFold
