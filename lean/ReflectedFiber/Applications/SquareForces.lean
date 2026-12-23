/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/{Grid,Overlap,Concentration,Global,Average,Copy,Matching,Median,Dyadic,Row,Cost,RowRate,
Canonical}.lean. Used with permission. `GaussianWalk` and the tail bound in `Copy` are
new: they replace the stochastic calculus of the original.

The two reflection estimates of `paper/square.tex`, `prop:A` and `prop:B`, in the macroscopic
time of the manuscript. -/
module
public import ReflectedFiber.Applications.SquareForces.Average
public import ReflectedFiber.Applications.SquareForces.RowRate
public import ReflectedFiber.Applications.SquareReflection.Stationary
import ReflectedFiber.Applications.SquareReflection.Skorokhod
import all ReflectedFiber.Applications.SquareReflection.Uniform

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareForces
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection
open Reflection Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

variable {k : ℕ}

/-- The conclusion of `prop:A` for one path `Y` with pushes `L`, both in microscopic time. The
interval `[u,t]` and the cell `(i,j)` are quantified after the path. -/
def RowForce (x lam η : ℝ) (Y L : ℝ → E k) : Prop :=
  ∀ u t : ℝ, 0 ≤ u → t ≤ 3 → lam ≤ t - u → ∀ i j,
    (∀ s ∈ Icc u t, k * x ≤ Y (k * s) (i,j)) →
    1 / (1 - x) - η ≤
      min (rowSum (L (k * t)) i / k - rowSum (L (k * u)) i / k)
        (colSum (L (k * t)) j / k - colSum (L (k * u)) j / k) / (k * (t - u))

/-- The conclusion of `prop:B` for one path. The hypotheses are `Q ≥ b` and `M ≤ m` on `[u,t]`. -/
def TableForce (b m lam η : ℝ) (Y L : ℝ → E k) : Prop :=
  ∀ u t : ℝ, 0 ≤ u → t ≤ 3 → lam ≤ t - u →
    (∀ s ∈ Icc u t, b ≤ (∑ p, Y (k * s) p ^ 2) / (k : ℝ) ^ 3 ∧ ∀ p, Y (k * s) p / k ≤ m) →
    1 / (1 - b / m) - η ≤ (meanPush (L (k * t)) - meanPush (L (k * u))) / (k * (t - u))

theorem rowForce_of_cellRate {x lam η : ℝ} {Y L : ℝ → E k} (hk : 0 < k) (hl : 0 < lam)
    (h : RowRate.cellRate x lam η (fun t => Y t) (fun t => L t)) : RowForce x lam η Y L := by
  intro u t hu ht hlen i j hy
  have ht0 : 0 ≤ t := by linarith
  lift u to ℝ≥0 using hu
  lift t to ℝ≥0 using ht0
  have := h.normalized hk hl (u := u) (t := t) (by exact_mod_cast ht) hlen i j fun s hs => by
    simpa using hy s ⟨NNReal.coe_le_coe.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
  simpa [Median.R, Median.C] using this

theorem tableForce_of_globalRate {b m lam η : ℝ} {Y L : ℝ → E k} (hk : 0 < k) (hl : 0 < lam)
    (h : Average.globalRate b m lam η (fun t => Y t) (fun t => L t)) :
    TableForce b m lam η Y L := by
  intro u t hu ht hlen hy
  have ht0 : 0 ≤ t := by linarith
  lift u to ℝ≥0 using hu
  lift t to ℝ≥0 using ht0
  have hk' : 0 < (k : ℝ≥0) := by positivity
  have hkr : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : ((k * t : ℝ≥0) : ℝ) - ((k * u : ℝ≥0) : ℝ) = k * ((t : ℝ) - u) := by push_cast; ring
  have ht3 : t ≤ 3 := by exact_mod_cast ht
  rw [le_div_iff₀ (mul_pos hkr (hl.trans_le hlen)), ← hd]
  have := h (k * u) (k * t) (by rw [mul_comm]; gcongr) (by rw [hd, mul_comm lam]; gcongr)
    fun v hv => by
      have h1 : u ≤ v / k := (le_div_iff₀ hk').mpr (by rw [mul_comm]; exact hv.1)
      have h2 : v / k ≤ t := (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact hv.2)
      have hs := hy ((v / k : ℝ≥0) : ℝ) ⟨NNReal.coe_le_coe.mpr h1, NNReal.coe_le_coe.mpr h2⟩
      have e : (k : ℝ) * ((v / k : ℝ≥0) : ℝ) = v := by push_cast; field_simp
      rw [e] at hs
      refine ⟨hs.1.trans_eq ?_, fun p => (div_le_iff₀' hkr).mp (hs.2 p)⟩
      rw [energyQ, norm_sq]
      field_simp
  simpa using this

variable {S : ℕ → Type*} {K : (k : ℕ) → S k → HeatKernel k}
  {ν : (k : ℕ) → S k → Measure (Driver k)}

/-- `HighProb` is convergence to zero of the worst failure probability over the starts. -/
theorem highProb_iff_tendsto_iSup {A : (k : ℕ) → S k → Set (Driver k)} :
    HighProb ν A ↔ Tendsto (fun k => ⨆ x, ν k x (A k x)ᶜ) atTop (𝓝 0) := by
  simp only [ENNReal.tendsto_nhds_zero, iSup_le_iff]
  rfl

private theorem highProb_mono_pos {A B : (k : ℕ) → S k → Set (Driver k)} (hA : HighProb ν A)
    (h : ∀ k, 0 < k → ∀ x, A k x ⊆ B k x) : HighProb ν B := by
  intro ε hε
  filter_upwards [hA ε hε, eventually_gt_atTop 0] with k hk h0 x
  exact (measure_mono (compl_subset_compl.mpr (h k h0 x))).trans (hk x)

/-- `prop:A`, for the reflected path and the pushes produced by any normal reflection map. The
starts, laws and maps may vary with the index in `S k`. -/
theorem row_reflection {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w)))
    {x lam η : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hl : 0 < lam) (he : 0 < η) :
    HighProb ν (fun k s => {w | RowForce x lam η
      ((A k s).Z (y k s,w)) ((A k s).L (y k s,w))}) :=
  highProb_mono_pos (RowRate.rowRate h ⟨hx, hx', hl, he⟩)
    fun _ hk _ _ hw => rowForce_of_cellRate hk hl hw

/-- `prop:B`, for every reflected realization. -/
theorem table_reflection {z : (k : ℕ) → S k → E k} {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (z k s) (Z k s) (L k s))
    {b m lam η : ℝ} (hb : 0 ≤ b) (hbm : b < m) (hl : 0 < lam) (he : 0 < η) :
    HighProb ν (fun k s => {w | TableForce b m lam η (Z k s w) (L k s w)}) :=
  highProb_mono_pos (Average.average h ⟨hb, hbm, hl, he⟩)
    fun _ hk _ _ hw => tableForce_of_globalRate hk hl hw

/-- One choice of reflected paths, from all starting points of the bodies of scale `k` and for
given Neumann kernels and drivers, satisfies `prop:A`, `prop:B` and `lem:cost` for all parameters.
The driver law is the same for all starts. -/
theorem forces_of_neumann {P : (k : ℕ) → HeatKernel k} {μ : (k : ℕ) → Measure (Driver k)}
    (hP : ∀ k, 2 ≤ k → NeumannSpec k k (P k))
    (hA : ∀ k, 2 ≤ k → RawBM (μ k) (fun t w => w t)) :
    ∃ Z L : (k : ℕ) → BodyStart k → Driver k → ℝ → E k,
      (∀ (k : ℕ) (z : BodyStart k), ReflectedRealization k (P k) (μ k) z.1 (Z k z) (L k z)) ∧
      (∀ x lam η : ℝ, 0 ≤ x → x < 1 → 0 < lam → 0 < η →
        HighProb (fun k (_ : BodyStart k) => μ k)
          (fun k z => {w | RowForce x lam η (Z k z w) (L k z w)})) ∧
      (∀ b m lam η : ℝ, 0 ≤ b → b < m → 0 < lam → 0 < η →
        HighProb (fun k (_ : BodyStart k) => μ k)
          (fun k z => {w | TableForce b m lam η (Z k z w) (L k z w)})) ∧
      ∀ x c θ : ℝ, 0 ≤ x → x < 1 → 0 < c → c < 1 / (1 - x) → 0 < θ →
        ∃ C : ℝ, 0 < C ∧ HighProb (fun k (_ : BodyStart k) => μ k)
          (fun k z => {w | Cost.intervalCost x c θ C
            (fun t => Z k z w t) (fun t => L k z w t)}) := by
  have hN (k : ℕ) (z : BodyStart k) : Nonempty (NormalMap k k) :=
    Skorokhod.reflectionNormalMap (by have := z.2.1; omega)
      (Nat.cast_pos.mpr (by have := z.2.1; omega))
  have hy (k : ℕ) (z : BodyStart k) : ∃ y : V k, y ∈ relativeBody k k ∧ translate k y = z.1 := by
    exact (translate_image k (k : ℝ)).superset z.property.2
  choose y hy hz using hy
  let N (k : ℕ) (z : BodyStart k) : NormalMap k k := Classical.choice (hN k z)
  have h (k : ℕ) (z : BodyStart k) : ReflectedRealization k (P k) (μ k) (translate k (y k z))
      (fun w => (N k z).Z (y k z,w)) (fun w => (N k z).L (y k z,w)) := by
    have hk := z.2.1
    have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have := (hA k hk).isProbabilityMeasure
    exact reflected_at hk hk0 (hP k hk) (N k z) (hA k hk)
      ((hP k hk).stationaryNormalLaw (by omega) hk0 (hA k hk)) (hy k z)
  refine ⟨fun k z w => (N k z).Z (y k z,w), fun k z w => (N k z).L (y k z,w),
    fun k z => by simpa only [hz] using h k z, ?_, ?_, ?_⟩
  · exact fun x lam η hx hx' hl he =>
      row_reflection (K := fun k _ => P k) (ν := fun k _ => μ k) h hx hx' hl he
  · exact fun b m lam η hb hbm hl he =>
      table_reflection (K := fun k _ => P k) (ν := fun k _ => μ k) h hb hbm hl he
  · exact fun x c θ hx hx' hc hc' ht =>
      Cost.cost_at (K := fun k _ => P k) (ν := fun k _ => μ k) h ⟨hx, hx', hc, hc', ht⟩

/-- `prop:A` and `prop:B` with the kernels, drivers and reflected paths all constructed. -/
theorem exists_forces : ∃ (P : (k : ℕ) → HeatKernel k) (μ : (k : ℕ) → Measure (Driver k)),
    (∀ k, 2 ≤ k → NeumannSpec k k (P k)) ∧ (∀ k, IsProbabilityMeasure (μ k)) ∧
    (∀ k, RawBM (μ k) (fun t w => w t)) ∧
    ∃ Z L : (k : ℕ) → BodyStart k → Driver k → ℝ → E k,
      (∀ (k : ℕ) (z : BodyStart k), ReflectedRealization k (P k) (μ k) z.1 (Z k z) (L k z)) ∧
      (∀ x lam η : ℝ, 0 ≤ x → x < 1 → 0 < lam → 0 < η →
        Tendsto (fun k => ⨆ z : BodyStart k,
          μ k {w | RowForce x lam η (Z k z w) (L k z w)}ᶜ) atTop (𝓝 0)) ∧
      ∀ b m lam η : ℝ, 0 ≤ b → b < m → 0 < lam → 0 < η →
        Tendsto (fun k => ⨆ z : BodyStart k,
          μ k {w | TableForce b m lam η (Z k z w) (L k z w)}ᶜ) atTop (𝓝 0) := by
  obtain ⟨P, μ, hP, hμ, hA, -⟩ := exists_ito
  obtain ⟨Z, L, h, h1, h2, -⟩ := forces_of_neumann hP fun k _ => hA k
  exact ⟨P, μ, hP, hμ, hA, Z, L, h,
    fun x lam η a b c d => highProb_iff_tendsto_iSup.mp (h1 x lam η a b c d),
    fun b m lam η a b' c d => highProb_iff_tendsto_iSup.mp (h2 b m lam η a b' c d)⟩

end ReflectedFiber.SquareForces
