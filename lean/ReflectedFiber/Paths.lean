module

public import ReflectedFiber.Paths.Space
public import ReflectedFiber.Paths.Walk
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import ReflectedFiber.ColumnsContract
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Weak convergence of the interpolated paths

The path assertion of Theorem C (`paper/kernels.tex`, chapter "The process from a corner").

* `tendsto_fdd`: the finite-dimensional distributions converge.
* `isTightMeasureSet_pathLaw`: the laws from all states at all scales form a tight set.
* `pathLimit`: `PathLimit S q`, which includes the existence of the limiting law.

## Arguments supplied in Main.theoremC

`pathLimit` takes `Contract.MomentBounds D`, `KernelLimit S q` and
`Body.IsHeatKernel S.body C q` as arguments. The last one is part of the statement of Theorem C.

The starting points are arbitrary convergent sequences. Vertices need no separate argument: all
estimates are uniform over the states and `q` is continuous up to the boundary.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open ReflectedFiber.Body

namespace ReflectedFiber.Paths

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

theorem convex_body : Convex ℝ S.body := (Columns.convex_K S).linear_preimage S.V.subtype

theorem interior_body : (interior S.body).Nonempty := (Columns.polytope S).2

/-! ### Averages over the states -/

variable {S} in
theorem abs_average_sub_le {k : ℕ} {f g : F.State k → ℝ} {ε : ℝ} (h : ∀ w, |f w - g w| ≤ ε) :
    |(F.card k : ℝ)⁻¹ * ∑ w, f w - (F.card k : ℝ)⁻¹ * ∑ w, g w| ≤ ε := by
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => h w).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The averages of a function continuous on `K × K` converge uniformly in the first variable. -/
theorem average_uniform {G : S.V → S.V → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (S.body ×ˢ S.body)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ S.body,
      |(F.card k : ℝ)⁻¹ * ∑ w, G x (S.pos k w) - ∫ y, G x y ∂vol S.body| < ε := by
  have hK := S.isCompact_body
  have hi := interior_body S
  have hne : S.body.Nonempty := hi.mono interior_subset
  have := isProbabilityMeasure_vol hK hi
  have hsec {x : S.V} (hx : x ∈ S.body) : ContinuousOn (G x) S.body :=
    hG.comp (f := fun y => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩
  have hint {x : S.V} (hx : x ∈ S.body) : Integrable (G x) (vol S.body) :=
    memLp_one_iff_integrable.1 (memLp_of_continuousOn hK hi (hsec hx) 1)
  -- convergence for one point, by a continuous extension
  have hpt : ∀ x ∈ S.body, Tendsto (fun k => (F.card k : ℝ)⁻¹ * ∑ w, G x (S.pos k w)) atTop
      (𝓝 (∫ y, G x y ∂vol S.body)) := by
    intro x hx
    have hp : Continuous (nearestPoint S.body) := (LipschitzWith.mk_one fun a b =>
      Columns.dist_nearestPoint_nearestPoint_le hK (convex_body S) hne a b).continuous
    have hfix {y : S.V} (hy : y ∈ S.body) : nearestPoint S.body y = y :=
      nearestPoint_eq_of_convex hK (convex_body S) hy fun w _ => by simp
    have h := Columns.measureLimit S (fun y => G x (nearestPoint S.body y))
      ((hsec hx).comp_continuous hp fun y => nearestPoint_mem hK hne y)
    simp only [hfix (S.pos_mem_body _ _)] at h
    have e : ∫ y, G x (nearestPoint S.body y) ∂vol S.body = ∫ y, G x y ∂vol S.body :=
      integral_congr_ae ((ae_mem_vol hK).mono fun y hy => congrArg (G x) (hfix hy))
    rwa [e] at h
  have hunif : TendstoUniformlyOn (fun k x => (F.card k : ℝ)⁻¹ * ∑ w, G x (S.pos k w))
      (fun x => ∫ y, G x y ∂vol S.body) atTop S.body := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
      Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨t, ht, h⟩ := hK.mem_uniformity_of_prod hG hx
      (Metric.dist_mem_uniformity (show 0 < ε / 3 by positivity))
    refine ⟨t ∩ S.body, inter_mem ht self_mem_nhdsWithin, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 (hpt x hx) (ε / 3) (by positivity)] with k hk y hy
    have h1 : |(F.card k : ℝ)⁻¹ * ∑ w, G y (S.pos k w) - (F.card k : ℝ)⁻¹ * ∑ w, G x (S.pos k w)|
        ≤ ε / 3 := abs_average_sub_le fun w => (h y hy.1 _ (S.pos_mem_body k w)).le
    have h2 : |∫ w, G y w ∂vol S.body - ∫ w, G x w ∂vol S.body| ≤ ε / 3 := by
      rw [← integral_sub (hint hy.2) (hint hx)]
      have hb : ∀ w ∈ S.body, ‖G y w - G x w‖ ≤ ε / 3 := fun w hw => (h y hy.1 w hw).le
      refine (norm_integral_le_of_norm_le_const (C := ε / 3)
        ((ae_mem_vol hK).mono hb)).trans ?_
      simp
    rw [Real.dist_eq] at hk ⊢
    rw [abs_le] at h1 h2
    rw [abs_lt] at hk ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hk.1, hk.2]
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with k hk x hx
  rw [← Real.dist_eq, dist_comm]
  exact hk x hx

/-! ### Transition densities between two mesh times -/

theorem tendsto_scale_sq : Tendsto (fun k => (F.scale k : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp F.tendsto_scale)

theorem clock_mono (k : ℕ) {s t : ℝ} (h : s ≤ t) : F.clock k s ≤ F.clock k t :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

/-- The number of steps between the mesh points before `s` and `s + h` differs from `h L²` by at
most one, so the density is close to `q h`, uniformly in `s`. -/
theorem density_gap (hq : IsHeatKernel S.body C q) (hk : KernelLimit S q) {h : ℝ} (hh : 0 < h)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ s, 0 ≤ s → ∀ z w : F.State k,
      |F.density k (F.clock k (s + h) - F.clock k s) z w - q h (S.pos k z) (S.pos k w)| < ε := by
  have hKK := S.isCompact_body.prod S.isCompact_body
  obtain ⟨v, hv, hclose⟩ := hKK.mem_uniformity_of_prod (f := fun t (p : S.V × S.V) => q t p.1 p.2)
    (s := Ioi 0) hq.continuousOn (mem_Ioi.2 hh) (Metric.dist_mem_uniformity (half_pos hε))
  rw [isOpen_Ioi.nhdsWithin_eq (mem_Ioi.2 hh)] at hv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hv
  have hsmall : ∀ᶠ k in atTop, ((F.scale k : ℝ) ^ 2)⁻¹ < min δ (h / 2) :=
    (tendsto_inv_atTop_zero.comp (tendsto_scale_sq (F := F))).eventually_lt_const
      (lt_min hδ (half_pos hh))
  filter_upwards [hsmall, hk (h / 2) (half_pos hh) (ε / 2) (half_pos hε)] with k h1 h2 s hs z w
  have hr : (0 : ℝ) < (F.scale k : ℝ) ^ 2 := pow_pos (F.scale_cast_pos k) 2
  set r : ℝ := (F.scale k : ℝ) ^ 2 with hrdef
  set j := F.clock k (s + h) - F.clock k s with hj
  have hjr : (j : ℝ) = F.clock k (s + h) - F.clock k s :=
    Nat.cast_sub (clock_mono k (by linarith))
  have a1 : (F.clock k s : ℝ) ≤ s * r := Nat.floor_le (by positivity)
  have a2 : s * r < F.clock k s + 1 := Nat.lt_floor_add_one _
  have a3 : (F.clock k (s + h) : ℝ) ≤ (s + h) * r := Nat.floor_le (by positivity)
  have a4 : (s + h) * r < F.clock k (s + h) + 1 := Nat.lt_floor_add_one _
  have hclock : F.clock k (j / r) = j := by
    rw [FiberFamily.clock, ← hrdef, div_mul_cancel₀ _ hr.ne', Nat.floor_natCast]
  have hdist : |(j : ℝ) / r - h| ≤ r⁻¹ := by
    rw [abs_le, ← one_div, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor
    · have : (-(1 / r) + h) * r = h * r - 1 := by field_simp; ring
      rw [this]
      linarith
    · have : (1 / r + h) * r = h * r + 1 := by field_simp; ring
      rw [this]
      linarith
  have b1 := h2 (j / r) (by linarith [(abs_le.1 hdist).1, h1.trans_le (min_le_right _ _)]) z w
  rw [hclock] at b1
  have b2 : |q (j / r) (S.pos k z) (S.pos k w) - q h (S.pos k z) (S.pos k w)| < ε / 2 :=
    hclose (j / r) (hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist.trans_lt (h1.trans_le (min_le_left _ _)))) (S.pos k z, S.pos k w)
      ⟨S.pos_mem_body k z, S.pos_mem_body k w⟩
  rw [abs_lt] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ### Finite-dimensional distributions -/

theorem continuousOn_chainExp (hq : IsHeatKernel S.body C q) (l : List (ℝ × (S.V → ℝ)))
    (hl : ∀ a ∈ l, 0 < a.1 ∧ Continuous a.2) :
    ContinuousOn (fun x => chainExp S.body q x l) S.body := by
  induction l with
  | nil => exact continuousOn_const
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    have h1 := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    exact (hq.continuousOn_heatOp S.isCompact_body (interior_body S)
      (hb.2.continuousOn.mul h1)).comp (f := fun x => (b.1, x)) (by fun_prop) fun x hx => ⟨hb.1, hx⟩

/-- The numbers of steps between the mesh points before the observation times, with the tests as
functions of the state. -/
noncomputable def gaps (k : ℕ) : ℝ → List (ℝ × (S.V → ℝ)) → List (ℕ × (F.State k → ℝ))
  | _, [] => []
  | s, b :: l => (F.clock k (s + b.1) - F.clock k s, fun z => b.2 (S.pos k z)) ::
      gaps k (s + b.1) l

/-- Successive replacement of the densities, uniformly in the initial time and state. -/
theorem tendsto_dchain (hq : IsHeatKernel S.body C q) (hk : KernelLimit S q)
    (l : List (ℝ × (S.V → ℝ))) (hl : ∀ a ∈ l, 0 < a.1 ∧ Continuous a.2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s, 0 ≤ s → ∀ z : F.State k,
      |dchain z (gaps S k s l) - chainExp S.body q (S.pos k z) l| < ε := by
  induction l generalizing ε with
  | nil => exact .of_forall fun k s _ z => by simpa [gaps, dchain, chainExp] using hε
  | cons b l ih =>
    obtain ⟨h, f⟩ := b
    obtain ⟨hh, hf⟩ : 0 < h ∧ Continuous f := hl (h, f) List.mem_cons_self
    have hl' : ∀ a ∈ l, 0 < a.1 ∧ Continuous a.2 := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hK := S.isCompact_body
    have hc := continuousOn_chainExp S hq l hl'
    have hqh : ContinuousOn (fun p : S.V × S.V => q h p.1 p.2) (S.body ×ˢ S.body) :=
      hq.continuousOn.comp (f := fun p : S.V × S.V => (h, p.1, p.2)) (by fun_prop)
        fun p hp => ⟨hh, hp.1, hp.2⟩
    obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn hc
    obtain ⟨Bq, hBq⟩ := (hK.prod hK).exists_bound_of_continuousOn hqh
    have hx0 : S.pos 0 (S.base 0) ∈ S.body := S.pos_mem_body _ _
    have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf _ hx0)
    have hBc0 : 0 ≤ Bc := (norm_nonneg _).trans (hBc _ hx0)
    have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq (_, _) ⟨hx0, hx0⟩)
    set R := Bf * (Bc + 1) + Bq * Bf + 1 with hR
    have hR0 : 0 < R := by positivity
    set η := min 1 (ε / 2 / R) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hηR : η * R ≤ ε / 2 := (le_div_iff₀ hR0).1 (min_le_right _ _)
    have hG : ContinuousOn (Function.uncurry fun x y => q h x y * (f y * chainExp S.body q y l))
        (S.body ×ˢ S.body) :=
      hqh.mul ((hf.comp continuous_snd).continuousOn.mul
        (hc.comp continuous_snd.continuousOn fun p hp => hp.2))
    filter_upwards [density_gap S hq hk hh hη0, ih hl' hη0, average_uniform S hG (half_pos hε)]
      with k h1 h2 h3 s hs z
    have hM : (F.card k : ℝ) ≠ 0 := (Nat.cast_pos.2 (F.card_pos k)).ne'
    have e : dchain z (gaps S k s ((h, f) :: l)) = (F.card k : ℝ)⁻¹ * ∑ y,
        F.density k (F.clock k (s + h) - F.clock k s) z y *
          (f (S.pos k y) * dchain y (gaps S k (s + h) l)) := by
      simp only [gaps, dchain, FiberFamily.density, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
    have h4 := h3 (S.pos k z) (S.pos_mem_body k z)
    have h5 : |(F.card k : ℝ)⁻¹ * ∑ y, F.density k (F.clock k (s + h) - F.clock k s) z y *
          (f (S.pos k y) * dchain y (gaps S k (s + h) l)) -
        (F.card k : ℝ)⁻¹ * ∑ y, q h (S.pos k z) (S.pos k y) *
          (f (S.pos k y) * chainExp S.body q (S.pos k y) l)| ≤ ε / 2 := by
      refine abs_average_sub_le fun y => ?_
      have hy := S.pos_mem_body k y
      set d := F.density k (F.clock k (s + h) - F.clock k s) z y
      set d' := q h (S.pos k z) (S.pos k y)
      set c := dchain y (gaps S k (s + h) l)
      set c' := chainExp S.body q (S.pos k y) l
      set u := f (S.pos k y)
      have g1 : |d - d'| ≤ η := (h1 s hs z y).le
      have g2 : |c - c'| ≤ η := (h2 (s + h) (by linarith) y).le
      have g3 : |u| ≤ Bf := hBf _ hy
      have g4 : |c'| ≤ Bc := hBc _ hy
      have g5 : |d'| ≤ Bq := hBq (_, _) ⟨S.pos_mem_body k z, hy⟩
      have g6 : |c| ≤ Bc + 1 := by
        have : |c| ≤ |c - c'| + |c'| := by simpa using abs_add_le (c - c') c'
        linarith [min_le_left 1 (ε / 2 / R)]
      calc |d * (u * c) - d' * (u * c')| = |(d - d') * (u * c) + d' * (u * (c - c'))| := by ring_nf
        _ ≤ |(d - d') * (u * c)| + |d' * (u * (c - c'))| := abs_add_le _ _
        _ = |d - d'| * (|u| * |c|) + |d'| * (|u| * |c - c'|) := by simp only [abs_mul]
        _ ≤ η * (Bf * (Bc + 1)) + Bq * (Bf * η) := by gcongr
        _ ≤ η * R := by rw [hR]; nlinarith
        _ ≤ ε / 2 := hηR
    rw [e]
    change |_ - ∫ y, q h (S.pos k z) y * (f y * chainExp S.body q y l) ∂vol S.body| < ε
    rw [abs_le] at h5
    rw [abs_lt] at h4 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- The product of the tests at the mesh points before the observation times. -/
noncomputable def mobs (k : ℕ) {N : ℕ} (a : Fin (N + 1) → F.State k) : ℝ → List (ℝ × (S.V → ℝ)) → ℝ
  | _, [] => 1
  | s, b :: l => b.2 (S.pos k (a (cl N (F.clock k (s + b.1))))) * mobs k a (s + b.1) l

theorem mobs_eq_dobs (k : ℕ) {N : ℕ} (a : Fin (N + 1) → F.State k) (l : List (ℝ × (S.V → ℝ)))
    (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2) (s : ℝ) :
    mobs S k a s l = dobs a (F.clock k s) (gaps S k s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    have hb := (hl b List.mem_cons_self).1
    simp only [mobs, gaps, dobs]
    rw [Nat.add_sub_cancel' (clock_mono k (by linarith)),
      ih fun a ha => hl a (List.mem_cons_of_mem _ ha)]

theorem sum_gaps (k : ℕ) (l : List (ℝ × (S.V → ℝ)))
    (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2) (s : ℝ) :
    F.clock k s + ((gaps S k s l).map Prod.fst).sum = F.clock k (s + (l.map Prod.fst).sum) := by
  induction l generalizing s with
  | nil => simp [gaps]
  | cons b l ih =>
    have hb := (hl b List.mem_cons_self).1
    have h1 := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) (s + b.1)
    have h2 := clock_mono (F := F) k (show s ≤ s + b.1 by linarith)
    simp only [gaps, List.map_cons, List.sum_cons]
    rw [← add_assoc s, ← h1]
    omega

theorem sum_nonneg_of_pos {V : Type*} [TopologicalSpace V] (l : List (ℝ × (V → ℝ)))
    (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2) : 0 ≤ (l.map Prod.fst).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (hl b hb).1.le

section Obs

variable {T : ℝ} (hT : 0 ≤ T)

theorem continuous_pathObs (l : List (ℝ × (S.V → ℝ))) (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2)
    (s : ℝ) : Continuous fun ω : C(Icc 0 T, S.V) => pathObs hT ω s l := by
  induction l generalizing s with
  | nil => exact continuous_const
  | cons b l ih =>
    exact ((hl b List.mem_cons_self).2.comp (ContinuousEvalConst.continuous_eval_const _)).mul
      (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _)

theorem exists_bound_pathObs (l : List (ℝ × (S.V → ℝ))) (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2) :
    ∃ B, 0 ≤ B ∧ ∀ ω : C(Icc 0 T, S.V), (∀ t, ω t ∈ S.body) → ∀ s, |pathObs hT ω s l| ≤ B := by
  induction l with
  | nil => exact ⟨1, zero_le_one, fun ω _ s => by simp [pathObs]⟩
  | cons b l ih =>
    obtain ⟨B, hB0, hB⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    obtain ⟨B', hB'⟩ :=
      S.isCompact_body.exists_bound_of_continuousOn (hl b List.mem_cons_self).2.continuousOn
    refine ⟨|B'| * B, by positivity, fun ω hω s => ?_⟩
    rw [pathObs, abs_mul]
    exact mul_le_mul ((hB' _ (hω _)).trans (le_abs_self _)) (hB ω hω _) (abs_nonneg _)
      (abs_nonneg _)

/-- Interpolation changes the observations by a vanishing amount, uniformly over the paths. -/
theorem eventually_obs (l : List (ℝ × (S.V → ℝ))) (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ s, 0 ≤ s → s + (l.map Prod.fst).sum ≤ T →
      ∀ (z : F.State k) (a : Fin (steps F k T + 1) → F.State k), F.pathWeight k z a ≠ 0 →
        |pathObs hT (interp ((F.scale k : ℝ) ^ 2) T (track S k a)) s l - mobs S k a s l| < ε := by
  induction l generalizing ε with
  | nil => exact .of_forall fun k s _ _ z a _ => by simpa [pathObs, mobs] using hε
  | cons b l ih =>
    obtain ⟨h, f⟩ := b
    obtain ⟨hh, hf⟩ : 0 < h ∧ Continuous f := hl (h, f) List.mem_cons_self
    have hl' : ∀ a ∈ l, 0 < a.1 ∧ Continuous a.2 := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hK := S.isCompact_body
    obtain ⟨A, hA, hpos⟩ := exists_dist_pos_le D
    obtain ⟨By, hBy0, hBy⟩ := exists_bound_pathObs S hT l hl'
    obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf _ (S.pos_mem_body 0 (S.base 0)))
    set R := By + Bf + 1 with hR
    have hR0 : 0 < R := by positivity
    set η := ε / 2 / R with hη
    have hη0 : 0 < η := by positivity
    have hηR : η * R = ε / 2 := div_mul_cancel₀ _ hR0.ne'
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hf.continuousOn) η hη0
    have hstep : ∀ᶠ k in atTop, A / (F.scale k : ℝ) < δ :=
      (Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.comp F.tendsto_scale)
        A).eventually_lt_const hδ
    filter_upwards [hstep, ih hl' hη0] with k h1 h2 s hs hsT z a ha
    simp only [List.map_cons, List.sum_cons] at hsT
    have hsum := sum_nonneg_of_pos l hl'
    have hsh : s + h ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    have hL := F.scale_cast_pos k
    set ω := interp ((F.scale k : ℝ) ^ 2) T (track S k a) with hω
    have hωK (t : Icc 0 T) : ω t ∈ S.body :=
      poly_mem _ (convex_body S) (fun i => S.pos_mem_body k (a i))
        (mul_nonneg t.2.1 (by positivity)) (clock_le_steps k t.2.2)
    have h3 : dist (S.pos k (a (cl _ (F.clock k (s + h))))) (ω (projIcc 0 T hT (s + h))) ≤
        A / F.scale k := by
      rw [projIcc_of_mem hT hsh]
      exact dist_poly_floor_le (div_nonneg hA.le hL.le) (dist_track_le S hA (hpos F S k) ha)
        (mul_nonneg hsh.1 (by positivity)) (clock_le_steps k hsh.2)
    have h4 := hunif _ (S.pos_mem_body k (a (cl _ (F.clock k (s + h))))) _ (hωK _)
      (h3.trans_lt h1)
    have h5 := h2 (s + h) hsh.1 (by linarith) z a ha
    simp only [pathObs, mobs]
    set x := f (ω (projIcc 0 T hT (s + h)))
    set x' := f (S.pos k (a (cl _ (F.clock k (s + h)))))
    set y := pathObs hT ω (s + h) l
    set y' := mobs S k a (s + h) l
    have g1 : |x - x'| ≤ η := by
      rw [abs_sub_comm]
      exact h4.le
    have g2 : |y| ≤ By := hBy ω hωK _
    have g3 : |x'| ≤ Bf := hBf _ (S.pos_mem_body k _)
    calc |x * y - x' * y'| = |(x - x') * y + x' * (y - y')| := by ring_nf
      _ ≤ |x - x'| * |y| + |x'| * |y - y'| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ η * By + Bf * η := by gcongr
      _ ≤ η * R := by rw [hR]; nlinarith
      _ < ε := by rw [hηR]; exact half_lt_self hε

/-- **Convergence of the finite-dimensional distributions**, from any convergent starting states.
The limit point may be a boundary point or a vertex. -/
theorem tendsto_fdd (hq : IsHeatKernel S.body C q) (hk : KernelLimit S q) {z : ∀ k, F.State k}
    {x : S.V} (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) (l : List (ℝ × (S.V → ℝ)))
    (hl : ∀ b ∈ l, 0 < b.1 ∧ Continuous b.2) (hsum : (l.map Prod.fst).sum ≤ T) :
    Tendsto (fun k => ∫ ω, pathObs hT ω 0 l ∂S.pathLaw k T (z k)) atTop
      (𝓝 (chainExp S.body q x l)) := by
  have hx : x ∈ S.body :=
    S.isCompact_body.isClosed.mem_of_tendsto hz (.of_forall fun k => S.pos_mem_body k (z k))
  have hstart : Tendsto (fun k => chainExp S.body q (S.pos k (z k)) l) atTop
      (𝓝 (chainExp S.body q x l)) :=
    (continuousOn_chainExp S hq l hl x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz, .of_forall fun k => S.pos_mem_body k (z k)⟩)
  rw [Metric.tendsto_nhds] at hstart ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [hstart _ hε3, eventually_obs S hT l hl hε3, tendsto_dchain S hq hk l hl hε3]
    with k h1 h2 h3
  have h4 : |∫ ω, pathObs hT ω 0 l ∂S.pathLaw k T (z k) - dchain (z k) (gaps S k 0 l)| ≤ ε / 3 := by
    have h0 : F.clock k 0 = 0 := by simp [FiberFamily.clock]
    have hN : ((gaps S k 0 l).map Prod.fst).sum ≤ steps F k T := by
      have := sum_gaps S k l hl 0
      rw [h0, zero_add, zero_add] at this
      rw [this]
      exact (clock_mono k hsum).trans (Nat.floor_le_ceil _)
    rw [integral_pathLaw, ← pathExp_dobs _ _ _ hN]
    refine abs_pathExp_sub_le fun a ha => ?_
    have := h2 0 le_rfl (by simpa using hsum) (z k) a ha
    rw [mobs_eq_dobs S k a l hl, h0] at this
    exact this.le
  have h5 := h3 0 le_rfl (z k)
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_le] at h4
  rw [abs_lt] at h1 h5 ⊢
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2]

end Obs

/-! ### Tightness and the weak limit -/

/-- The laws from all states at all scales form a tight set. -/
theorem isTightMeasureSet_pathLaw (hM : Contract.MomentBounds D) {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet {μ | ∃ (k : ℕ) (z : F.State k), μ = S.pathLaw k T z} := by
  obtain ⟨B, -, hB⟩ := exists_moments hM
  refine isTightMeasureSet_of_moments S.isCompact_body hT B ?_
  rintro _ ⟨k, z, rfl⟩
  exact ⟨inferInstance, ae_mem_body S k T z, hB F S k T z⟩

section Weak

variable {T : ℝ} {hT : 0 ≤ T}

/-- The laws as points of the space of probability measures. -/
noncomputable def law (k : ℕ) (T : ℝ) (z : F.State k) : ProbabilityMeasure C(Icc 0 T, S.V) :=
  ⟨S.pathLaw k T z, inferInstance⟩

theorem isClosed_paths : IsClosed {ω : C(Icc 0 T, S.V) | ∀ t, ω t ∈ S.body} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun t =>
    S.isCompact_body.isClosed.preimage (ContinuousEvalConst.continuous_eval_const t)

variable {S} {z : ∀ k, F.State k} {U : Filter ℕ} [U.NeBot] {μ : ProbabilityMeasure C(Icc 0 T, S.V)}

theorem ae_mem_of_tendsto (h : Tendsto (fun k => law S k T (z k)) U (𝓝 μ)) :
    ∀ᵐ ω ∂(μ : Measure C(Icc 0 T, S.V)), ∀ t, ω t ∈ S.body := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_paths S)
  have h2 (k : ℕ) : (law S k T (z k) : Measure C(Icc 0 T, S.V)) {ω | ∀ t, ω t ∈ S.body} = 1 :=
    prob_eq_one_iff.2 (ae_mem_body S k T (z k))
  simp only [h2, limsup_const] at h1
  exact prob_eq_one_iff.1 (le_antisymm prob_le_one h1)
where
  prob_eq_one_iff {ν : Measure C(Icc 0 T, S.V)} [IsProbabilityMeasure ν] :
      ν {ω | ∀ t, ω t ∈ S.body} = 1 ↔ ∀ᵐ ω ∂ν, ∀ t, ω t ∈ S.body :=
    (mem_ae_iff_prob_eq_one (isClosed_paths S).measurableSet).symm

/-- Weak convergence tests continuous functions that are bounded on the paths in `K`. -/
theorem tendsto_integral_of_bound (h : Tendsto (fun k => law S k T (z k)) U (𝓝 μ))
    {Ψ : C(Icc 0 T, S.V) → ℝ} (hΨ : Continuous Ψ) {B : ℝ}
    (hB : ∀ ω : C(Icc 0 T, S.V), (∀ t, ω t ∈ S.body) → |Ψ ω| ≤ B) :
    Tendsto (fun k => ∫ ω, Ψ ω ∂S.pathLaw k T (z k)) U (𝓝 (∫ ω, Ψ ω ∂μ)) := by
  set Φ : BoundedContinuousFunction C(Icc 0 T, S.V) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => max (-|B|) (min |B| (Ψ ω)))
      (by fun_prop) |B| fun ω => abs_le.2 ⟨le_max_left _ _,
        max_le ((neg_nonpos.2 (abs_nonneg B)).trans (abs_nonneg B)) (min_le_left _ _)⟩ with hΦ
  have he (ω : C(Icc 0 T, S.V)) (hω : ∀ t, ω t ∈ S.body) : Φ ω = Ψ ω := by
    have h1 := abs_le.1 ((hB ω hω).trans (le_abs_self B))
    change max (-|B|) (min |B| (Ψ ω)) = Ψ ω
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h Φ
  rw [integral_congr_ae ((ae_mem_of_tendsto h).mono he)] at h1
  refine h1.congr fun k => ?_
  exact integral_congr_ae ((ae_mem_body S k T (z k)).mono he)

/-- Every weak limit of the laws is the law of reflected diffusion from the limiting start. -/
theorem isReflectedLaw_of_tendsto (hq : IsHeatKernel S.body C q) (hk : KernelLimit S q) {x : S.V}
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) (hU : U ≤ atTop)
    (h : Tendsto (fun k => law S k T (z k)) U (𝓝 μ)) :
    IsReflectedLaw S.body q hT x (μ : Measure C(Icc 0 T, S.V)) := by
  have hx : x ∈ S.body :=
    S.isCompact_body.isClosed.mem_of_tendsto hz (.of_forall fun k => S.pos_mem_body k (z k))
  have hmem := ae_mem_of_tendsto h
  refine ⟨inferInstance, ?_, hmem, fun l hl hsum => ?_⟩
  · have hc : Continuous fun ω : C(Icc 0 T, S.V) => dist (ω ⟨0, left_mem_Icc.2 hT⟩) x :=
      (ContinuousEvalConst.continuous_eval_const _).dist continuous_const
    have hb (ω : C(Icc 0 T, S.V)) (hω : ∀ t, ω t ∈ S.body) :
        |dist (ω ⟨0, left_mem_Icc.2 hT⟩) x| ≤ Metric.diam S.body := by
      rw [abs_of_nonneg dist_nonneg]
      exact Metric.dist_le_diam_of_mem S.isCompact_body.isBounded (hω _) hx
    have h1 := tendsto_integral_of_bound h hc hb
    have h2 (k : ℕ) : ∫ ω, dist (ω ⟨0, left_mem_Icc.2 hT⟩) x ∂S.pathLaw k T (z k) =
        dist (S.pos k (z k)) x := by
      rw [integral_congr_ae ((ae_start S k hT (z k)).mono fun ω hω => by
        change dist (ω ⟨0, left_mem_Icc.2 hT⟩) x = (fun _ => dist (S.pos k (z k)) x) ω
        rw [hω])]
      simp
    simp only [h2] at h1
    have h3 : ∫ ω, dist (ω ⟨0, left_mem_Icc.2 hT⟩) x ∂(μ : Measure C(Icc 0 T, S.V)) = 0 :=
      tendsto_nhds_unique h1 ((tendsto_iff_dist_tendsto_zero.1 hz).mono_left hU)
    have hint : Integrable (fun ω : C(Icc 0 T, S.V) => dist (ω ⟨0, left_mem_Icc.2 hT⟩) x)
        (μ : Measure C(Icc 0 T, S.V)) :=
      Integrable.of_bound hc.measurable.aestronglyMeasurable _ (hmem.mono hb)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg) hint).1 h3] with ω hω
    exact dist_eq_zero.1 hω
  · obtain ⟨B, -, hB⟩ := exists_bound_pathObs S hT l hl
    exact tendsto_nhds_unique
      (tendsto_integral_of_bound h (continuous_pathObs S hT l hl 0) fun ω hω => hB ω hω 0)
      ((tendsto_fdd S hT hq hk hz l hl hsum).mono_left hU)

end Weak

/-- **Theorem C, paths.** From any starting states with `X_L z_L → x`, vertices included, and for
every `T > 0`, the law of reflected diffusion from `x` exists and the laws of the interpolated walks
converge to it weakly in the uniform topology. The hypotheses `hM` and `hk` are the results of
Gaussian and Kernel. -/
theorem pathLimit (hM : Contract.MomentBounds D) (hq : IsHeatKernel S.body C q)
    (hk : KernelLimit S q) : PathLimit S q := by
  intro z x hz T hT
  set R : Set (ProbabilityMeasure C(Icc 0 T, S.V)) := range fun k => law S k T (z k) with hR
  have hcompact : IsCompact (closure R) := by
    refine isCompact_closure_of_isTightMeasureSet
      ((isTightMeasureSet_pathLaw S hM hT).subset ?_)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, z k, rfl⟩
  have hmem (k : ℕ) : law S k T (z k) ∈ closure R := subset_closure (mem_range_self k)
  have hcluster (μ : ProbabilityMeasure C(Icc 0 T, S.V))
      (h : MapClusterPt μ atTop fun k => law S k T (z k)) :
      IsReflectedLaw S.body q hT.le x (μ : Measure C(Icc 0 T, S.V)) := by
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.1 h
    exact isReflectedLaw_of_tendsto hq hk hz hU hlim
  constructor
  · obtain ⟨μ, -, hμ⟩ := hcompact.exists_mapClusterPt (f := atTop)
      (u := fun k => law S k T (z k)) (tendsto_principal.2 (.of_forall hmem))
    exact ⟨μ, hcluster μ hμ⟩
  · intro Q hQ Φ
    have := hQ.isProbabilityMeasure
    have hlim : Tendsto (fun k => law S k T (z k)) atTop (𝓝 ⟨Q, hQ.isProbabilityMeasure⟩) :=
      hcompact.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) fun μ _ hμ =>
        Subtype.ext (IsReflectedLaw.eq (hcluster μ hμ) hQ)
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim Φ

end ReflectedFiber.Paths
