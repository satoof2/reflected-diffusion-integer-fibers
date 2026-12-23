/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/{Smoothing,Upper,Main,Salez,SalezChain,SalezGradient,SalezApplication,Window}.lean.
Used with permission. The gap is `gap_bounds_unconditional` of SquareReflection, so the
isoperimetric hypothesis of the original is gone.

`th:square`, `co:ratio` and `co:window` of `paper/square.tex`, proved as in
`paper/regularization.tex`. -/
module
public import ReflectedFiber.Applications.SquareMixing.Window
import all ReflectedFiber.Applications.SquareReflection.HeatAPI

/-!
# The mixing threshold of the square Birkhoff polytope and its window

`K k` is any Neumann kernel of the unit body with generator `Δ`, for `k ≥ 2`. In the notation of the
manuscript `identityTV (K k) t = F_k(I,t)`, `worstTV (K k) t = D_k(t)`, and
`hit g α = inf {t ≥ 0 | g t ≤ α}` gives `τ_k^I(α)` and `τ_k^*(α)`. The kernels live in the centered
coordinates of `V k`; `heatTV_eq_affine` identifies the distances with those of the laws on the body.
The value of the profile at `c = 1/2` is not asserted.
-/

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareMixing
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection
open MeasureTheory Set Filter Asymptotics
open scoped NNReal Topology

variable {k : ℕ} {K : (k : ℕ) → HeatKernel k}

/-- The distance does not depend on whether the tables are centered. -/
theorem heatTV_eq_affine {P : HeatKernel k} (hk : 0 < k) (hP : NeumannSpec k 1 P) (t : ℝ≥0)
    (x : V k) : heatTV P 1 t x = tv (affineHeatLaw P 1 t x) (bodyUniform k 1) := by
  have := hP.markov t
  have := relativeUniform_prob hk one_pos
  have hf : Measurable (translate (k := k) 1) := continuous_translate.measurable
  let g : E k → V k := fun y => (V k).orthogonalProjectionOnto (y - SquareBridge.center k 1)
  have hg : Measurable g :=
    ((V k).orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hgf : g ∘ translate 1 = id := by
    funext v
    simp [g, translate]
  have back (μ : Measure (V k)) : (μ.map (translate 1)).map g = μ := by
    rw [Measure.map_map hg hf, hgf, Measure.map_id]
  have : IsProbabilityMeasure ((P t x).map (translate 1)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((relativeUniform k 1).map (translate 1)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply le_antisymm
  · have h := tv_map_le ((P t x).map (translate 1)) ((relativeUniform k 1).map (translate 1)) hg
    rwa [back, back] at h
  · exact tv_map_le _ _ hf

/-- `F_k(I,·)` is also the profile from every permutation matrix. -/
theorem permutation_start {P : HeatKernel k} (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (σ τ : Equiv.Perm (Fin k)) (t : ℝ) :
    heatTV P 1 t.toNNReal (permuteV σ τ (identityStart k)) = identityTV P t :=
  hP.symmetricTV (neumannUnique (by omega) one_pos) hk one_pos σ τ _ (identityStart_mem k)

/-- `th:square`: the two thresholds, at every fixed level, and the two profiles away from the
critical constant. -/
theorem square (hK : ∀ k ≥ 2, NeumannSpec k 1 (K k)) :
    (∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ => (k : ℝ) * hit (identityTV (K k)) α) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k : ℕ => (k : ℝ) * hit (worstTV (K k)) α) atTop (𝓝 (1 / 2))) ∧
    ∀ c : ℝ, 0 < c → c ≠ 1 / 2 →
      Tendsto (fun k : ℕ => identityTV (K k) (c / k)) atTop (𝓝 (if c < 1 / 2 then 1 else 0)) ∧
      Tendsto (fun k : ℕ => worstTV (K k) (c / k)) atTop (𝓝 (if c < 1 / 2 then 1 else 0)) :=
  ⟨fun α hα => ⟨(main hK .vertex).2 α hα, (main hK .worst).2 α hα⟩,
    fun c hc hne => ⟨Fσ_tendsto hK .vertex c hc hne, Fσ_tendsto hK .worst c hc hne⟩⟩

/-- `co:ratio`: two levels from the same start, and the two starts at the same level. -/
theorem ratios (hK : ∀ k ≥ 2, NeumannSpec k 1 (K k)) :
    (∀ a b : ℝ, 0 < a → a < b → b < 1 →
      Tendsto (fun k => hit (identityTV (K k)) a / hit (identityTV (K k)) b) atTop (𝓝 1) ∧
      Tendsto (fun k => hit (worstTV (K k)) a / hit (worstTV (K k)) b) atTop (𝓝 1)) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k => hit (worstTV (K k)) a / hit (identityTV (K k)) a) atTop (𝓝 1) :=
  ⟨fun _ _ ha hab hb =>
    ⟨ratio hK .vertex .vertex ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩,
      ratio hK .worst .worst ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩⟩,
    fun _ ha => ratio hK .worst .vertex ha ha⟩

/-- `co:window`: the larger of `w_k^*(a)` and `w_k^I(a)` is `O_a(√(log k) / k^(3/2))`. -/
theorem windows (hK : ∀ k ≥ 2, NeumannSpec k 1 (K k)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    (fun k : ℕ => max (hit (worstTV (K k)) a - hit (worstTV (K k)) (1 - a))
      (hit (identityTV (K k)) a - hit (identityTV (K k)) (1 - a))) =O[atTop]
      fun k : ℕ => √(Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) := by
  have h := window hK a ha
  rwa [show windowScale = fun k : ℕ => √(Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) from
    funext windowScale_eq] at h

/-- The sharper window at the end of `paper/regularization.tex`, from the dimension-free gap. -/
theorem windows_sharp (hK : ∀ k ≥ 2, NeumannSpec k 1 (K k)) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    (fun k : ℕ => max (hit (worstTV (K k)) a - hit (worstTV (K k)) (1 - a))
      (hit (identityTV (K k)) a - hit (identityTV (K k)) (1 - a))) =O[atTop]
      fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
  have h := window_sharp hK a ha
  have e : (fun k : ℕ => 1 / ((k : ℝ) * √k)) = fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    funext k
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rwa [e] at h

end ReflectedFiber.SquareMixing
