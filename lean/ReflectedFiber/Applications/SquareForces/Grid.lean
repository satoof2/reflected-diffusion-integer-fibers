/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/Grid.lean. Used with permission. The stopping argument in `hit_bound`
is new and uses only the discrete walk of GaussianWalk.lean. -/
module
public import ReflectedFiber.Applications.SquareForces.GaussianWalk
import ReflectedFiber.Applications.SquareReflection.Doob
public import ReflectedFiber.Applications.SquareReflection.Noise
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareForces
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection
open MeasureTheory ProbabilityTheory Set Filter Real Topology
open scoped ENNReal NNReal NNRat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The argument B is standard Brownian motion. Evaluating it at twice the grid
time gives the variance rate two convention of the paper. -/
def gridScore (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (a : ℝ≥0) (ω : Ω) :=
  B (a * 2) ω - c * a

def gridMax (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) (ω : Ω) :=
  if h : F.Nonempty then F.sup' h (fun a => gridScore B c a ω) else 0

def gridWin (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) (a : ℝ≥0) : Set Ω :=
  {ω | ∀ b ∈ F, gridScore B c b ω ≤ gridScore B c a ω}

def gridGain (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) :=
  ∫ ω, gridMax B c F ω ∂P

def gridLength (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) :=
  ∑ a ∈ F, (a : ℝ) * P.real (gridWin B c F a)

variable {c : ℝ} {F : Finset ℝ≥0}

omit [MeasurableSpace Ω] in
theorem gridScore_le_max (B : ℝ≥0 → Ω → ℝ) (c : ℝ) {a : ℝ≥0} (ha : a ∈ F) (ω : Ω) :
    gridScore B c a ω ≤ gridMax B c F ω := by
  rw [gridMax, dite_eq_left (show F.Nonempty from ⟨a,ha⟩)]
  exact Finset.le_sup' (fun b => gridScore B c b ω) ha

theorem integrable_gridMax (h : IsBrownianReal B P) (c : ℝ) (F : Finset ℝ≥0) :
    Integrable (gridMax B c F) P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hi (a : ℝ≥0) : Integrable (gridScore B c a) P :=
    (h.integrable_eval _).sub (integrable_const _)
  induction F using Finset.induction_on with
  | empty => exact integrable_const 0
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [show gridMax B c {a} = gridScore B c a by ext; simp [gridMax]] using hi a
    have he : gridMax B c (insert a s) = gridScore B c a ⊔ gridMax B c s := by
      funext ω
      simp [gridMax, hs, Finset.sup'_insert]
    rw [he]
    exact (hi a).sup ih

theorem grid_no_tie (h : IsBrownianReal B P) (c : ℝ) {a b : ℝ≥0} (hab : a ≠ b) :
    ∀ᵐ ω ∂P, gridScore B c a ω ≠ gridScore B c b ω := by
  have hne : ((a * 2 : ℝ≥0) : ℝ) ≠ ((b * 2 : ℝ≥0) : ℝ) := by
    exact_mod_cast (mul_right_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0)).mt hab
  have hv := mt nndist_eq_zero.mp hne
  have hl := h.hasLaw_sub (a * 2) (b * 2)
  have hz := hl.measure_eq (p := fun x => x = c * a - c * b)
    (measurableSet_singleton _)
  replace hz := hz.trans (gaussianReal_absolutelyContinuous 0 hv (measure_singleton _))
  apply ae_iff.mpr
  refine measure_mono_null (fun ω hw => ?_) hz
  change B (a * 2) ω - B (b * 2) ω = _
  simp only [mem_ofPred_eq, not_not, gridScore] at hw
  linarith

private lemma increment_pos (h : IsBrownianReal B P) {s t : ℝ≥0} (hst : s < t)
    (u ε : ℝ) (he : 0 < ε) :
    0 < P {ω | |B t ω - B s ω - u| < ε} := by
  have hv : nndist (t : ℝ) (s : ℝ) ≠ 0 :=
    mt nndist_eq_zero.mp (by exact_mod_cast hst.ne')
  have hm : IsOpen {x : ℝ | |x - u| < ε} := isOpen_lt (by fun_prop) continuous_const
  rw [show P {ω | |B t ω - B s ω - u| < ε} = _ from
    (h.hasLaw_sub t s).measure_eq (p := fun x => |x - u| < ε) hm.measurableSet]
  exact pos_iff_ne_zero.mpr fun hz =>
    (hm.measure_pos volume ⟨u, by simpa⟩).ne' (gaussianReal_absolutelyContinuous' 0 hv hz)

/-- Full support on every finite family of times, with the value at zero fixed. -/
theorem brownian_box_pos (h : IsBrownianReal B P) (g : ℝ≥0 → ℝ) (hg : g 0 = 0)
    (F : Finset ℝ≥0) (ε : ℝ) (he : 0 < ε) :
    0 < P {ω | ∀ a ∈ insert 0 F, |B (a * 2) ω - g a| < ε} := by
  have := h.isGaussianProcess.isProbabilityMeasure
  induction F using Finset.induction_on_max generalizing ε with
  | empty =>
    have ha : ∀ᵐ ω ∂P, ∀ a ∈ insert (0 : ℝ≥0) (∅ : Finset ℝ≥0),
        |B (a * 2) ω - g a| < ε := by
      filter_upwards [h.eval_zero_ae_eq_zero] with ω hw
      simp [hg, hw, he]
    exact (show 0 < P univ by simp).trans_le (measure_mono_ae (by
      filter_upwards [ha] with ω hw using fun _ => hw))
  | insert a s hmax ih =>
    by_cases ha : a = 0
    · simpa [ha] using ih ε he
    let T := insert (0 : ℝ≥0) s
    let b := T.max' (by simp [T])
    have hb : b ∈ T := Finset.max'_mem _ _
    have hba : b < a := by
      rcases Finset.mem_insert.mp hb with h0 | hs
      · rw [h0]; exact pos_iff_ne_zero.mpr ha
      · exact hmax b hs
    let t := b * 2
    let u := a * 2
    have htu : t < u := mul_lt_mul_of_pos_right hba (by norm_num)
    let idx : T → Iic t := fun i => ⟨i.val * 2,
      mul_le_mul_of_nonneg_right (Finset.le_max' T _ i.property) (by norm_num)⟩
    let past : Set (Iic t → ℝ) := {f | ∀ i : T, |f (idx i) - g i| < ε/2}
    let next : Set (ℝ≥0 → ℝ) := {f | |f (u-t) - (g a - g b)| < ε/2}
    have hp : MeasurableSet past := by
      simp only [past, ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
    have hn : MeasurableSet next := measurableSet_lt (by fun_prop) measurable_const
    have eq := (h.indepFun_shift t).measure_inter_preimage_eq_mul next past hn hp
    have hp' : 0 < P ((fun ω (i : Iic t) => B i ω) ⁻¹' past) :=
      (ih _ (half_pos he)).trans_le (measure_mono fun ω hw i => hw i i.property)
    have hn' : 0 < P ((fun ω r => B (t + r) ω - B t ω) ⁻¹' next) := by
      change 0 < P {ω | |B (t + (u-t)) ω - B t ω - (g a - g b)| < ε/2}
      rw [add_tsub_cancel_of_le htu.le]
      exact increment_pos h htu _ _ (half_pos he)
    have hpos := pos_iff_ne_zero.mpr (mul_ne_zero hn'.ne' hp'.ne')
    rw [← eq] at hpos
    apply hpos.trans_le
    apply measure_mono
    rintro ω ⟨hnext,hpast⟩ i hi
    have hprev (j) (hj : j ∈ T) : |B (j * 2) ω - g j| < ε/2 := hpast ⟨j,hj⟩
    by_cases hi' : i = a
    · subst i
      change |B (t + (u-t)) ω - B t ω - (g a - g b)| < ε/2 at hnext
      rw [add_tsub_cancel_of_le htu.le] at hnext
      change |B u ω - g a| < ε
      have hbp : |B t ω - g b| < ε/2 := hprev b hb
      exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp hnext).1,
        (abs_lt.mp hnext).2, (abs_lt.mp hbp).1, (abs_lt.mp hbp).2])
    · exact (hprev i (by simpa [T,hi'] using hi)).trans (half_lt_self he)

theorem gridWin_pos (h : IsBrownianReal B P) (c : ℝ) {a : ℝ≥0} (ha : a ∈ F) :
    0 < P.real (gridWin B c F a) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let g := fun t : ℝ≥0 => c * t + (if t = a then 2 else 0) - (if 0 = a then 2 else 0)
  have hp := brownian_box_pos h g (by simp [g]) F 1 (by norm_num)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  apply hp.trans_le
  apply measure_mono
  intro ω hw b hb
  by_cases he : b = a
  · exact he ▸ le_rfl
  have hu := (abs_lt.mp (hw b (Finset.mem_insert_of_mem hb))).2
  have hl := (abs_lt.mp (hw a (Finset.mem_insert_of_mem ha))).1
  simp [g, he] at hu hl
  unfold gridScore
  linarith

theorem gridWin_nullMeasurable (h : IsBrownianReal B P) (c : ℝ) (F : Finset ℝ≥0) (a : ℝ≥0) :
    NullMeasurableSet (gridWin B c F a) P := by
  have hm (b) : AEMeasurable (gridScore B c b) P := (h.aemeasurable _).sub_const _
  have he : gridWin B c F a = ⋂ b : F, {ω | gridScore B c b ω ≤ gridScore B c a ω} := by
    ext ω
    simp [gridWin]
  rw [he]
  apply NullMeasurableSet.iInter
  intro b
  exact ((hm b).prodMk (hm a)).nullMeasurableSet_preimage
    (show MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} from measurableSet_le measurable_fst measurable_snd)

def gridChoice (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) (hne : F.Nonempty) (ω : Ω) :=
  (F.exists_max_image (fun a => gridScore B c a ω) hne).choose

omit [MeasurableSpace Ω] in
theorem gridChoice_spec (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (hne : F.Nonempty) (ω : Ω) :
    gridChoice B c F hne ω ∈ F ∧ ω ∈ gridWin B c F (gridChoice B c F hne ω) :=
  (F.exists_max_image (fun a => gridScore B c a ω) hne).choose_spec

theorem gridWin_unique (h : IsBrownianReal B P) (c : ℝ) (hne : F.Nonempty) :
    ∀ᵐ ω ∂P, ∀ a ∈ F, ω ∈ gridWin B c F a ↔ a = gridChoice B c F hne ω := by
  have hn : ∀ᵐ ω ∂P, ∀ a ∈ F, ∀ b ∈ F, gridScore B c a ω = gridScore B c b ω → a = b := by
    refine (ae_ball_iff F.countable_toSet).mpr fun a _ =>
      (ae_ball_iff F.countable_toSet).mpr fun b _ => ?_
    by_cases hab : a = b
    · exact ae_of_all _ fun _ _ => hab
    filter_upwards [grid_no_tie h c hab] with ω hw using fun e => (hw e).elim
  filter_upwards [hn] with ω hw a ha
  obtain ⟨hm,hm'⟩ := gridChoice_spec B c hne ω
  exact ⟨fun w => hw a ha _ hm (le_antisymm (hm' a ha) (w _ hm)), fun e => e.symm ▸ hm'⟩

theorem grid_selected_mean (h : IsBrownianReal B P) (c : ℝ) (hne : F.Nonempty) :
    (∫ ω, B (gridChoice B c F hne ω * 2) ω ∂P) =
      gridGain P B c F + c * gridLength P B c F := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let L := fun a : ℝ≥0 => (gridWin B c F a).indicator (fun _ => (a : ℝ))
  have hi (a) : Integrable (L a) P :=
    (integrable_const _).indicator₀ (gridWin_nullMeasurable h c F a)
  have he : (fun ω => B (gridChoice B c F hne ω * 2) ω) =ᵐ[P]
      fun ω => gridMax B c F ω + c * ∑ a ∈ F, L a ω := by
    filter_upwards [gridWin_unique h c hne] with ω hw
    obtain ⟨hm,hm'⟩ := gridChoice_spec B c hne ω
    have hm₁ : gridMax B c F ω = gridScore B c (gridChoice B c F hne ω) ω := by
      apply le_antisymm _ (gridScore_le_max B c hm ω)
      rw [gridMax, dite_eq_left hne, Finset.sup'_le_iff]
      exact hm'
    rw [hm₁, Finset.sum_eq_single_of_mem _ hm]
    · simp [L, Set.indicator_of_mem hm', gridScore]
    · exact fun b hb hne' => Set.indicator_of_notMem (mt (hw b hb).mp hne') _
  rw [integral_congr_ae he, integral_add (integrable_gridMax h c F)
    ((integrable_finsetSum _ (fun a _ => hi a)).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun a _ => hi a)]
  unfold gridGain gridLength
  congr 2
  exact Finset.sum_congr rfl fun a _ => by
    rw [show L a = _ from rfl, integral_indicator₀ (gridWin_nullMeasurable h c F a),
      setIntegral_const, smul_eq_mul, mul_comm]

private def ratTime (q : ℚ) := (q : ℝ).toNNReal

private def gridHit (B : ℝ≥0 → Ω → ℝ) (c x : ℝ) :=
  ⋃ q : ℚ, {ω | x < gridScore B c (ratTime q) ω}

private lemma hit_meas (h : IsBrownianReal B P) (c x : ℝ) :
    NullMeasurableSet (gridHit B c x) P := by
  apply NullMeasurableSet.iUnion
  intro q
  have hm : AEMeasurable (gridScore B c (ratTime q)) P := (h.aemeasurable _).sub_const _
  exact hm.nullMeasurableSet_preimage measurableSet_Ioi

omit [MeasurableSpace Ω] in
private lemma hit_dense {ω : Ω} (hw : Continuous (B · ω)) {x y : ℝ} (hxy : x < y)
    {t : ℝ≥0} (ht : y ≤ gridScore B c t ω) : ω ∈ gridHit B c x := by
  have hc : Continuous (fun u : ℝ => gridScore B c u.toNNReal ω) := by
    unfold gridScore
    exact (hw.comp (by fun_prop : Continuous (fun u : ℝ => u.toNNReal * 2))).sub (by fun_prop)
  have hn := (isOpen_lt (continuous_const (y := x)) hc).mem_nhds
    (show x < gridScore B c (t : ℝ).toNNReal ω by simpa using hxy.trans_le ht)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt (continuous_const (y := x)) hc)
    ⟨t, mem_of_mem_nhds hn⟩
  exact mem_iUnion.mpr ⟨q,hq⟩

/-- On paths without a hit, bound the terminal exponential by its square root
times exp(cy/2). The Gaussian MGF gives exponential decay in T. The stopped exponential is taken
along dyadic grids: its overshoot vanishes by continuity and its second moment is bounded. -/
private lemma hit_bound (h : IsBrownianReal B P)
    (hc : 0 < c) {x y : ℝ} (hy : 0 < y) (hxy : x < y) (T : ℝ≥0) :
    1 ≤ P.real (gridHit B c x) * exp (c*y) + exp (c*y/2) * exp ((-(c^2)/4) * T) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let A := gridHit B c x
  let U := A.indicator (fun _ => exp (c*y))
  let V := fun ω => exp (c*y/2) * (exp (-(c^2) * T / 2) * exp ((c/2) * B (T*2) ω))
  have hu : Integrable U P := (integrable_const _).indicator₀ (hit_meas h c x)
  have hl := h.hasLaw_eval (T*2)
  have hi : Integrable (fun ω => exp ((c/2) * B (T*2) ω)) P :=
    hl.integrable_comp (integrable_exp_mul_gaussianReal _)
  have hv : Integrable V P := (hi.const_mul _).const_mul _
  have hU0 (ω) : 0 ≤ U ω := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hV0 (ω) : 0 ≤ V ω := by unfold V; positivity
  obtain ⟨z, hz, hzy⟩ := exists_between (max_lt hy hxy)
  obtain ⟨hz0, hxz⟩ := max_lt_iff.mp hz
  -- the walk along the `m`-th dyadic grid
  let r : ℕ → ℝ≥0 := fun m => T / 2 ^ m
  let t : ℕ → ℕ → ℝ≥0 := fun m i => i * r m
  have htm (m : ℕ) : Monotone fun i => t m i * 2 := fun a b hab => by
    dsimp only [t]
    gcongr
  have hinc (m i : ℕ) : HasLaw (fun ω => B (t m (i+1) * 2) ω - B (t m i * 2) ω)
      (gaussianReal 0 (2 * r m : ℝ).toNNReal) P := by
    have hd : nndist ((t m (i+1) * 2 : ℝ≥0) : ℝ) ((t m i * 2 : ℝ≥0) : ℝ) =
        (2 * r m : ℝ).toNNReal := by
      have e : ((t m (i+1) * 2 : ℝ≥0) : ℝ) - ((t m i * 2 : ℝ≥0) : ℝ) = 2 * r m := by
        dsimp only [t]
        push_cast
        ring
      rw [← NNReal.coe_inj, coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (by positivity), e,
        abs_of_nonneg (by positivity)]
    rw [← hd]
    exact h.hasLaw_sub (t m (i+1) * 2) (t m i * 2)
  let D : ℕ → ℕ → Ω → ℝ := fun m i => (hinc m i).aemeasurable.mk _
  have hDm (m i) : Measurable (D m i) := (hinc m i).aemeasurable.measurable_mk
  have hDe (m i) : (fun ω => B (t m (i+1) * 2) ω - B (t m i * 2) ω) =ᵐ[P] D m i :=
    (hinc m i).aemeasurable.ae_eq_mk
  have hDi (m) : iIndepFun (D m) P := (h.hasIndepIncrements.nat (htm m)).congr (hDe m)
  have hDl (m i) : P.map (D m i) = gaussianReal 0 (2 * r m : ℝ).toNNReal := by
    rw [← Measure.map_congr (hDe m i)]
    exact (hinc m i).map_eq
  let G : ℕ → Ω → ℝ := fun m => walkStop (D m) (2 * r m) z (c * r m) c (2 ^ m)
  have hG (m) := walkStop_mean z (hDm m) (hDi m) (by positivity) (hDl m) (c * r m) c (2 ^ m)
  have hG2 (m) := walkStop_sq z (hDm m) (hDi m) (by positivity) (hDl m) (c * r m) c (2 ^ m)
  have hrT (m : ℕ) : ((2 ^ m : ℕ) : ℝ≥0) * r m = T := by
    dsimp only [r]
    push_cast
    field_simp
  have hG2' (m) : ∫ ω, G m ω ^ 2 ∂P ≤ exp (2 * c^2 * T) := by
    refine (hG2 m).2.trans_eq ?_
    have : ((2 ^ m : ℕ) : ℝ) * r m = T := by exact_mod_cast congrArg NNReal.toReal (hrT m)
    rw [← this]
    ring_nf
  let X : ℕ → Ω → ℝ := fun m ω => max (G m ω - (U ω + V ω)) 0
  have hXi (m) : Integrable (X m) P := ((hG m).1.sub (hu.add hv)).sup (integrable_const 0)
  have hG0 (m ω) : 0 ≤ G m ω := by
    obtain ⟨j, -, he, -⟩ := walkStop_spec (D m) (2 * r m) z (c * r m) (2 ^ m) ω
    exact (exp_pos _).le.trans_eq (he c).symm
  have hXG (m ω) : X m ω ^ 2 ≤ G m ω ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [hU0 ω, hV0 ω]) (hG0 m ω)) 2
  have hX2 (m) : Integrable (fun ω => X m ω ^ 2) P :=
    (hG2 m).1.integrable_sq.mono' ((hXi m).aestronglyMeasurable.pow 2)
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hXG m ω)
  have hX : ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 0) := by
    filter_upwards [h.cont, h.eval_zero_ae_eq_zero,
      ae_all_iff.mpr fun m => ae_all_iff.mpr (hDe m)] with ω hw h0 hD
    have hsc : Continuous fun s : ℝ≥0 => gridScore B c s ω := by
      unfold gridScore
      exact (hw.comp (by fun_prop : Continuous fun s : ℝ≥0 => s * 2)).sub (by fun_prop)
    have hwalk (m j : ℕ) :
        ∑ a ∈ Finset.range j, D m a ω - j * (c * r m) = gridScore B c (t m j) ω := by
      simp_rw [← hD m]
      rw [Finset.sum_range_sub (fun i => B (t m i * 2) ω)]
      simp only [t, Nat.cast_zero, zero_mul, h0, sub_zero, gridScore]
      push_cast
      ring
    have hwexp (m j : ℕ) : walkExp (D m) (2 * r m) c j ω = exp (c * gridScore B c (t m j) ω) := by
      rw [← hwalk, walkExp]
      congr 1
      ring
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hsc.continuousOn)
      (y - z) (sub_pos.mpr hzy)
    have hr : Tendsto (fun m => (r m : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (T : ℝ)
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      simp [r, div_eq_mul_inv]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually (gt_mem_nhds hδ)] with m hm
    refine (max_eq_right (sub_nonpos.mpr ?_)).symm
    obtain ⟨j, hj, he, hb, hs⟩ := walkStop_spec (D m) (2 * r m) z (c * r m) (2 ^ m) ω
    have hle {i : ℕ} (hi : i ≤ 2 ^ m) : t m i ≤ T := by
      rw [← hrT m]
      dsimp only [t]
      gcongr
    change walkStop _ _ _ _ _ _ _ ≤ _
    rw [he, hwexp]
    by_cases hhit : z ≤ gridScore B c (t m j) ω
    · have hjpos : j ≠ 0 := by
        rintro rfl
        simp [t, gridScore, h0] at hhit
        linarith
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
      have hprev := hb i (Nat.lt_succ_self i)
      rw [hwalk] at hprev
      have hd : dist (t m (i+1)) (t m i) < δ := by
        rw [NNReal.dist_eq]
        dsimp only [t]
        push_cast
        rwa [add_mul, one_mul, add_sub_cancel_left, abs_of_nonneg (r m).coe_nonneg]
      have hnear := hmod _ ⟨bot_le, hle hj⟩ _ ⟨bot_le, hle ((Nat.le_succ i).trans hj)⟩ hd
      rw [Real.dist_eq] at hnear
      have hsy : gridScore B c (t m (i+1)) ω ≤ y := by
        linarith [(abs_lt.mp hnear).2]
      have ha : ω ∈ A := hit_dense hw hxz hhit
      rw [show U ω = exp (c*y) from indicator_of_mem ha _]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsy hc.le)).trans
        (le_add_of_nonneg_right (hV0 ω))
    · have hjn : j = 2 ^ m := hs.resolve_right (by rwa [hwalk])
      subst hjn
      have hT : t m (2 ^ m) = T := hrT m
      rw [hT] at hhit ⊢
      refine le_add_of_nonneg_of_le (hU0 ω) ?_
      unfold V
      rw [← exp_add, ← exp_add, exp_le_exp]
      unfold gridScore at *
      nlinarith [mul_pos hc (sub_pos.mpr ((not_le.mp hhit).trans hzy))]
  have hlim := integral_tendsto_of_sq_bdd (Y := fun _ => 0) (C := exp (2 * c^2 * T))
    (fun m => (memLp_two_iff_integrable_sq (hXi m).aestronglyMeasurable).mpr (hX2 m))
    (memLp_const 0) (fun m => (integral_mono (hX2 m) (hG2 m).1.integrable_sq (hXG m)).trans
      (hG2' m)) (by simp [(exp_pos _).le]) hX
  have hle (m : ℕ) : 1 ≤ (∫ ω, (U ω + V ω) ∂P) + ∫ ω, X m ω ∂P := by
    have huv : Integrable (fun ω => U ω + V ω) P := hu.add hv
    rw [← (hG m).2, ← integral_add huv (hXi m)]
    refine integral_mono (hG m).1 (huv.add (hXi m)) fun ω => ?_
    change G m ω ≤ U ω + V ω + max (G m ω - (U ω + V ω)) 0
    linarith [le_max_left (G m ω - (U ω + V ω)) 0]
  have hh := ge_of_tendsto (hlim.const_add _) (Eventually.of_forall hle)
  have hv' : ∫ ω, V ω ∂P = exp (c*y/2) * exp ((-(c^2)/4) * T) := by
    unfold V
    rw [integral_const_mul, integral_const_mul, show ∫ ω, exp (c / 2 * B (T * 2) ω) ∂P =
      _ from mgf_gaussianReal hl (c/2), ← exp_add]
    push_cast
    ring_nf
  rw [integral_zero, add_zero, integral_add hu hv, hv'] at hh
  simpa [U,A, integral_indicator₀ (hit_meas h c x), setIntegral_const, smul_eq_mul] using hh

private lemma hit_tail (h : IsBrownianReal B P)
    (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (exp (-c*x)) ≤ P (gridHit B c x) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have he (y : ℝ) (hy : x < y) : 1 ≤ P.real (gridHit B c x) * exp (c*y) := by
    have ht : Tendsto (fun t : ℝ => exp ((-(c^2)/4) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hc)) (by norm_num)))
    have ht' := tendsto_const_nhds (x := P.real (gridHit B c x) * exp (c*y)) |>.add
      (ht.const_mul (exp (c*y/2)))
    rw [mul_zero, add_zero] at ht'
    apply ge_of_tendsto ht'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hit_bound h hc (hx.trans hy) hy ⟨t,ht⟩
  have hc' : Continuous (fun y : ℝ => P.real (gridHit B c x) * exp (c*y)) := by fun_prop
  have hh := ge_of_tendsto (hc'.continuousWithinAt (s := Ioi x) (x := x))
    (eventually_mem_nhdsWithin.mono fun y hy => he y hy)
  rw [neg_mul, exp_neg, ← one_div]
  exact ENNReal.ofReal_le_of_le_toReal ((div_le_iff₀ (exp_pos _)).mpr hh)

private def times (s : Finset ℚ) := insert (0 : ℝ≥0) (insert 1 (s.image ratTime))

private lemma times_zero (s : Finset ℚ) : 0 ∈ times s := by simp [times]

private lemma max_nonneg (h : IsBrownianReal B P) (c : ℝ) (s : Finset ℚ) :
    0 ≤ᵐ[P] gridMax B c (times s) := by
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hw
  simpa [gridScore, hw] using gridScore_le_max B c (times_zero s) ω

omit [MeasurableSpace Ω] in
private lemma max_mono (B : ℝ≥0 → Ω → ℝ) (c : ℝ) {s t : Finset ℚ} (hst : s ⊆ t)
    (ω : Ω) : gridMax B c (times s) ω ≤ gridMax B c (times t) ω := by
  rw [gridMax, dite_eq_left (show (times s).Nonempty from ⟨0,times_zero s⟩),
    Finset.sup'_le_iff]
  intro a ha
  exact gridScore_le_max B c (Finset.insert_subset_insert 0
    (Finset.insert_subset_insert 1 (Finset.image_mono ratTime hst)) ha) ω

private lemma exists_gain (h : IsBrownianReal B P)
    (hc : 0 < c) {r : ℝ} (hr : r < 1/c) :
    ∃ s : Finset ℚ, r < gridGain P B c (times s) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let f := fun (s : Finset ℚ) (x : ℝ) => P {ω | x < gridMax B c (times s) ω}
  have hm (s : Finset ℚ) : Measurable (f s) := by
    have ha : Antitone (f s) := fun _ _ hxy => measure_mono fun _ hw => lt_of_le_of_lt hxy hw
    exact ha.measurable
  have hmono : Monotone f := fun _ _ hst x =>
    measure_mono fun ω hw => lt_of_lt_of_le hw (max_mono B c hst ω)
  have hbound (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (exp (-c*x)) ≤ ⨆ s, f s x := by
    apply (hit_tail h hc hx).trans
    have hd : Monotone (fun s => {ω | x < gridMax B c (times s) ω}) :=
      fun _ _ hst ω hw => lt_of_lt_of_le hw (max_mono B c hst ω)
    change _ ≤ ⨆ s, P {ω | x < gridMax B c (times s) ω}
    rw [← hd.measure_iUnion]
    apply measure_mono
    refine iUnion_subset fun q ω hw => mem_iUnion.mpr ⟨{q}, ?_⟩
    exact lt_of_lt_of_le hw (gridScore_le_max B c (show ratTime q ∈ times {q} by simp [times]) ω)
  have hlim : ENNReal.ofReal (1/c) ≤ ⨆ s, ∫⁻ x in Ioi (0 : ℝ), f s x := by
    rw [← lintegral_iSup_directed (fun s => (hm s).aemeasurable) hmono.directed_le]
    have he : ∫ x : ℝ in Ioi 0, exp (-c*x) = 1/c := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hc)]
      simp
    rw [← he, ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi
      (neg_neg_of_pos hc) 0) (ae_of_all _ fun _ => (exp_pos _).le)]
    exact setLIntegral_mono' measurableSet_Ioi hbound
  obtain ⟨s,hs⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_lt_ofReal_iff
    (by positivity : 0 < 1/c)).mpr hr |>.trans_le hlim)
  have hi := integrable_gridMax h c (times s)
  have hn := max_nonneg h c s
  have he : ENNReal.ofReal (gridGain P B c (times s)) =
      ∫⁻ x in Ioi (0 : ℝ), f s x := by
    rw [gridGain, ofReal_integral_eq_lintegral_ofReal hi hn,
      lintegral_eq_lintegral_meas_lt P hn hi.aemeasurable]
  rw [← he] at hs
  exact ⟨s,lt_of_not_ge fun hle => hs.not_ge (ENNReal.ofReal_le_ofReal hle)⟩

/-- Public data for the fixed-grid estimates. -/
structure GridGain (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c r : ℝ) (F : Finset ℝ≥0) : Prop where
  zero_mem : 0 ∈ F
  positive_time : ∃ a ∈ F, 0 < a
  rational : ∀ a ∈ F, ∃ q : ℚ, (a : ℝ) = q
  gain : r < gridGain P B c F
  prob_pos : ∀ a ∈ F, 0 < P.real (gridWin B c F a)
  length_pos : 0 < gridLength P B c F
  unique : ∀ᵐ ω ∂P, ∀ a ∈ F, ω ∈ gridWin B c F a ↔
    a = gridChoice B c F ⟨0,zero_mem⟩ ω
  selected_mean : (∫ ω, B (gridChoice B c F ⟨0,zero_mem⟩ ω * 2) ω ∂P) =
    gridGain P B c F + c * gridLength P B c F

theorem exists_gridGain (h : IsBrownianReal B P)
    (hc : 0 < c) {r : ℝ} (hr : r < 1/c) : ∃ F, GridGain P B c r F := by
  obtain ⟨s,hs⟩ := exists_gain h hc hr
  have h1 : 1 ∈ times s := by simp [times]
  refine ⟨times s,times_zero s,⟨1,h1,one_pos⟩,?_,hs,fun _ ha => gridWin_pos h c ha,?_,
    gridWin_unique h c _,grid_selected_mean h c _⟩
  · intro a ha
    simp only [times, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | rfl | ⟨q,_,rfl⟩
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · by_cases hq : 0 ≤ (q : ℝ)
      · exact ⟨q,Real.coe_toNNReal _ hq⟩
      · exact ⟨0,by simp [ratTime,Real.toNNReal_of_nonpos (le_of_not_ge hq)]⟩
  · exact Finset.sum_pos' (fun a _ => mul_nonneg a.prop measureReal_nonneg)
      ⟨1,h1,mul_pos (by norm_num) (gridWin_pos h c h1)⟩

theorem RawBM.exists_gridGain {k : ℕ} {A : ℝ≥0 → Ω → E k} (h : RawBM P A) (p : Cell k)
    (hc : 0 < c) {r : ℝ} (hr : r < 1/c) :
    ∃ F, GridGain P (fun t ω => A (t/2) ω p) c r F :=
  ReflectedFiber.SquareForces.exists_gridGain (h.standard p) hc hr

end ReflectedFiber.SquareForces
