module

public import ReflectedFiber.Operators.Resolvent
public import ReflectedFiber.Operators.Discrete
public import ReflectedFiber.Operators.Continuum
import Mathlib.Topology.TietzeExtension
import ReflectedFiber.ColumnsContract

/-!
# From the resolvents to the discrete clock

* `spectral_limit`: operators that are asymptotically one continuous function of the resolvents
  converge strongly. The approximation errors in `functional_limit` are supplied by the discrete
  eigenbasis and by the spectrum of the reflected form.
* `heat_limit`: `P_L ^ ⌊t L²⌋` converges strongly to the reflected `L²` semigroup.
* `semigroupLimit`: `Contract.SemigroupLimit S q` for every heat kernel `q` of the effective matrix.
* `semigroup_uniform`: the convergence is uniform on every compact interval of positive times.
* `semigroup_moving`: strong convergence along times `t k → t > 0`.
* `semigroup_pairing`: convergence of the pairings with continuous functions.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Polynomial RealInnerProductSpace

namespace ReflectedFiber.Operators

open Compact Neumann

-- `S.V` is a submodule, which nests the instance problems of `sobolev S.body` more deeply.
set_option maxSynthPendingDepth 5

/-! ### Strong convergence of functions of the resolvent -/

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}

/-- The resolvents at `α = 1` converge strongly as operators. -/
theorem resolvent_operator_limit {C : S.V →L[ℝ] S.V} (hR : Contract.ResolventLimit S C)
    (hC : Body.IsPosDef C) {f : ∀ k, F.State k → ℝ} {u : L2 S.body} (hf : S.Strong f u) :
    S.Strong (fun k => resolvent F k (f k)) ((bodyForm S.body hC).res 1 u) := by
  obtain ⟨G, hG, h⟩ := exists_res_weak hC one_pos u
  exact hR 1 one_pos f _ u hf (fun k => resolvent_spec (f k)) _ G hG h

/-- **Continuous functional calculus.** Let `T k` be diagonal on the discrete modes and `v` have
the spectral coefficients of a function of the reflected form. If the multipliers of `T k` approach
`G ((1 + x)⁻¹)` uniformly on the spectrum, for a continuous `G` on `[0, 1]`, and the multipliers of
`v` are `G ((1 + β i)⁻¹)`, then `T k (f k)` converges strongly to `v`. -/
theorem spectral_limit {C : S.V →L[ℝ] S.V} (hR : Contract.ResolventLimit S C)
    (hC : Body.IsPosDef C) {β : ℕ → ℝ} {e : ℕ → sobolev S.body}
    (hs : (bodyForm S.body hC).IsSpectrum β e) {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc 0 1))
    {T : ∀ k, Module.End ℝ (F.State k → ℝ)} {c : ∀ k, F.State k → ℝ}
    (hT : ∀ k i, T k (mode F k i) = c k i • mode F k i)
    (hc : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, |c k i - G (1 + level F k i)⁻¹| < ε)
    {f : ∀ k, F.State k → ℝ} {u v : L2 S.body} (hf : S.Strong f u)
    (hv : ∀ i, ⟪v, (bodyForm S.body hC).ι (e i)⟫ =
      G (1 + β i)⁻¹ * ⟪u, (bodyForm S.body hC).ι (e i)⟫) :
    S.Strong (fun k => T k (f k)) v := by
  have hμ := Compact.measureLimit S
  obtain ⟨B, hB⟩ := Strong.exists_bound hμ hf
  have hB0 : 0 ≤ B := (nsq_nonneg F (f 0)).trans (hB 0)
  refine functional_limit hμ (Lp.memLp v) G hG
    (fun p k => Polynomial.aeval (resolvent F k) p (f k))
    (fun p => (Polynomial.aeval ((bodyForm S.body hC).res 1 : Module.End ℝ (L2 S.body)) p u :
      L2 S.body))
    (fun p => polynomial_limit hμ (resolvent F)
      ((bodyForm S.body hC).res 1 : Module.End ℝ (L2 S.body))
      (fun h => resolvent_operator_limit hR hC h) hf p)
    (M := ‖u‖ ^ 2 + 4 * B) (by positivity) fun p η hη hp => ⟨?_, ?_⟩
  · have h1 := norm_sq_sub_le_of_coeff hs (inner_aeval_res hs p u) hv
      fun i => (hp _ (inv_mem_Icc (hs.nonneg i))).le
    refine (integral_sub_sq_L2 _ v).trans_le (h1.trans ?_)
    nlinarith [mul_nonneg hB0 (sq_nonneg η)]
  · filter_upwards [hc η hη] with k hk
    have h1 := nsq_le_of_modes (T := Polynomial.aeval (resolvent F k) p - T k)
      (c := fun i => p.eval (1 + level F k i)⁻¹ - c k i) (η := 2 * η)
      (fun i => by rw [LinearMap.sub_apply, aeval_resolvent_mode, hT, sub_smul]) (fun i => by
        have h2 := hp _ (inv_mem_Icc (level_mem (F := F) (k := k) i).1)
        have h3 := hk i
        rw [abs_sub_comm] at h3
        linarith [abs_sub_le (p.eval (1 + level F k i)⁻¹) (G (1 + level F k i)⁻¹) (c k i)]) (f k)
    refine h1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (hB k) (sq_nonneg η),
      mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg η)]

/-- **The discrete clock.** `P_L ^ ⌊t L²⌋` converges strongly to the reflected semigroup. -/
theorem heat_limit {C : S.V →L[ℝ] S.V} (hR : Contract.ResolventLimit S C)
    (hC : Body.IsPosDef C) {f : ∀ k, F.State k → ℝ} {u : L2 S.body} (hf : S.Strong f u) {t : ℝ}
    (ht : 0 < t) :
    S.Strong (fun k => (F.P k ^ F.clock k t).mulVec (f k)) ((bodyForm S.body hC).heat t u) := by
  have : Nontrivial S.V := Submodule.nontrivial_iff_ne_bot.2 S.V_ne_bot
  obtain ⟨β, e, hs, hheat⟩ := exists_spectrum_heat hC S.isCompact_body (convex_body S)
    (Columns.polytope S).2
  refine spectral_limit hR hC hs (continuous_heatSymbol t).continuousOn
    (T := fun k => Matrix.toLin' (F.P k ^ F.clock k t)) (fun k i => pow_mulVec_mode _ i)
    (fun ε hε => ?_) hf (hheat t ht u)
  filter_upwards [fiber_discrete_clock (F := F) (b := t) ht hε] with k hk i
  rw [heatSymbol_inv ht (level_mem i).1]
  exact hk t ⟨le_rfl, le_rfl⟩ _ (level_mem i)

/-! ### The heat kernel -/

/-- **`Contract.SemigroupLimit`** from the convergence of the resolvents. -/
theorem semigroupLimit_of_resolventLimit {C : S.V →L[ℝ] S.V} (hR : Contract.ResolventLimit S C)
    (hC : Body.IsPosDef C) {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q) :
    Contract.SemigroupLimit S q := by
  intro f u hf t ht
  have h1 : S.Strong f (hf.1.toLp u : L2 S.body) := Strong.congr hf hf.1.coeFn_toLp.symm
  exact Strong.congr (heat_limit hR hC h1 ht) (heat_ae_eq_heatOp S.isCompact_body (convex_body S)
    (Columns.polytope S).2 hC hq ht hf.1.coeFn_toLp)

/-- **Strong convergence of the semigroups in the original discrete clock**, for the effective
matrix of Theorem A and every heat kernel of the limiting problem. -/
theorem semigroupLimit (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q) :
    Contract.SemigroupLimit S q :=
  semigroupLimit_of_resolventLimit (resolventLimit S Λ hC) hC.toIsPosDef hq

/-! ### Uniformity in time -/

/-- The restrictions of a continuous function converge strongly to it. -/
theorem strong_restrict {g : S.V → ℝ} (hg : Continuous g) :
    S.Strong (fun k z => g (S.pos k z)) g :=
  ⟨memLp_of_continuous (Compact.measureLimit S) hg, fun δ hδ =>
    ⟨g, hg, by simpa using hδ, .of_forall fun k => by simpa [FiberFamily.inner] using hδ⟩⟩

/-- If the strong limit is continuous on `K`, its values at the projected states approximate the
sequence. -/
theorem Strong.tendsto_nsq_sub {f : ∀ k, F.State k → ℝ} {w : S.V → ℝ} (hf : S.Strong f w)
    (hw : ContinuousOn w S.body) :
    Tendsto (fun k => nsq F k (fun z => f k z - w (S.pos k z))) atTop (𝓝 0) := by
  have hμ := Compact.measureLimit S
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq S.isCompact_body.isClosed
    ⟨S.body.domRestrict w, hw.domRestrict⟩
  have hgw (x : S.V) (hx : x ∈ S.body) : g x = w x := congrArg (fun h => h ⟨x, hx⟩) hg
  have hae : (g : S.V → ℝ) =ᵐ[Body.vol S.body] w :=
    (Body.ae_mem_vol S.isCompact_body).mono hgw
  have h1 : S.Strong (fun k z => w (S.pos k z)) w := by
    simpa only [hgw _ (S.pos_mem_body _ _)] using Strong.congr (strong_restrict g.continuous) hae
  have h2 := ((Strong.tendsto_nsq hμ hf).sub ((Strong.tendsto_inner hμ h1 hf).const_mul 2)).add
    (Strong.tendsto_nsq hμ h1)
  simp only [← sq] at h2
  refine (h2.congr fun k => (nsq_sub F (f k) _).symm).trans_eq ?_
  congr 1
  ring

/-- Strongly convergent data at two nearby times, uniformly on compact positive intervals. -/
theorem eventually_nsq_clock_sub_le {a b : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ f : F.State k → ℝ,
      nsq F k (fun z => (F.P k ^ F.clock k s).mulVec f z - (F.P k ^ F.clock k t).mulVec f z) ≤
        (η + |s - t| / a) ^ 2 * nsq F k f := by
  filter_upwards [fiber_discrete_clock (F := F) (b := b) ha (half_pos hη)] with k hk s hs t ht f
  refine nsq_pow_sub_pow_le (fun x hx => ?_) f
  have h1 := hk s hs x hx
  have h2 := hk t ht x hx
  have h3 := abs_exp_sub_exp_le ha hs.1 ht.1 hx.1
  rw [abs_sub_comm] at h2
  have h4 := abs_sub_le ((1 - x / (F.scale k : ℝ) ^ 2) ^ F.clock k s) (Real.exp (-s * x))
    ((1 - x / (F.scale k : ℝ) ^ 2) ^ F.clock k t)
  have h5 := abs_sub_le (Real.exp (-s * x)) (Real.exp (-t * x))
    ((1 - x / (F.scale k : ℝ) ^ 2) ^ F.clock k t)
  linarith

/-- **Uniform strong convergence on compact intervals of positive times**, with the rounding in
`⌊t L²⌋` included. The limit is continuous on `K`, so it is evaluated at the projected states. -/
theorem uniform_of_semigroupLimit {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}
    (hq : Body.IsHeatKernel S.body C q) (hP : Contract.SemigroupLimit S q)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Strong f u) {a b : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Set.Icc a b,
      nsq F k (fun z => (F.P k ^ F.clock k t).mulVec (f k) z -
        Body.heatOp S.body q t u (S.pos k z)) < ε := by
  intro ε hε
  have hμ := Compact.measureLimit S
  have hi := (Columns.polytope S).2
  have hcont := continuousOn_heatOp_of_memLp S.isCompact_body hi hq hf.1
  obtain ⟨B, hB⟩ := Strong.exists_bound hμ hf
  have hB0 : 0 ≤ B := (nsq_nonneg F (f 0)).trans (hB 0)
  -- the modulus of continuity in time
  let r := min 1 (ε / (16 * (B + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hrB : r ^ 2 * B < ε / 8 := by
    have h1 : r ≤ 1 := min_le_left _ _
    have h2 : r * (16 * (B + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : r ^ 2 ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hB0]
  have huc := (isCompact_Icc.prod S.isCompact_body).uniformContinuousOn_of_continuous
    (hcont.mono (Set.prod_mono (fun s (hs : s ∈ Set.Icc a b) => ha.trans_le hs.1) subset_rfl))
  let ρ := min 1 (ε / 16)
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρε : ρ ^ 2 ≤ ε / 16 := by
    have h1 : ρ ≤ 1 := min_le_left _ _
    have h2 : ρ ≤ ε / 16 := min_le_right _ _
    nlinarith
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ρ hρ
  refine isCompact_Icc.induction_on (p := fun I : Set ℝ => ∀ᶠ k in atTop, ∀ t ∈ I,
    t ∈ Set.Icc a b → nsq F k (fun z => (F.P k ^ F.clock k t).mulVec (f k) z -
      Body.heatOp S.body q t u (S.pos k z)) < ε) (.of_forall fun _ _ h => h.elim)
    (fun I J hIJ h => h.mono fun k hk t ht => hk t (hIJ ht))
    (fun I J hI hJ => by
      filter_upwards [hI, hJ] with k h1 h2 t ht using ht.elim (h1 t) (h2 t))
    (fun s hs => ?_) |>.mono fun k hk t ht => hk t ht ht
  refine ⟨Metric.ball s (min δ (r / 2 * a)), mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
  have hsec : ContinuousOn (Body.heatOp S.body q s u) S.body :=
    hcont.comp (f := fun x => (s, x)) (by fun_prop) fun x hx => ⟨ha.trans_le hs.1, hx⟩
  have hlim := Strong.tendsto_nsq_sub (hP f u hf s (ha.trans_le hs.1)) hsec
  filter_upwards [eventually_nsq_clock_sub_le (F := F) (b := b) ha (half_pos hr),
    hlim.eventually_lt_const (show 0 < ε / 16 by positivity)] with k h1 h2 t ht hab
  have hts : dist t s < min δ (r / 2 * a) := ht
  have e1 := h1 t hab s hs (f k)
  have e2 : (r / 2 + |t - s| / a) ^ 2 * nsq F k (f k) ≤ r ^ 2 * B := by
    have h3 : |t - s| / a ≤ r / 2 :=
      (div_le_iff₀ ha).2 (hts.le.trans (min_le_right _ _))
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (hB k) (nsq_nonneg F _)
      (sq_nonneg _)
  have e3 : nsq F k (fun z => Body.heatOp S.body q s u (S.pos k z) -
      Body.heatOp S.body q t u (S.pos k z)) ≤ ρ ^ 2 := by
    refine nsq_le_of_abs_le F fun z => ?_
    have h4 := hδ' (s, S.pos k z) ⟨hs, S.pos_mem_body k z⟩ (t, S.pos k z)
      ⟨hab, S.pos_mem_body k z⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
        exact hts.trans_le (min_le_left _ _))
    exact h4.le
  have e4 := nsq_sub_le F ((F.P k ^ F.clock k t).mulVec (f k))
    ((F.P k ^ F.clock k s).mulVec (f k)) (fun z => Body.heatOp S.body q t u (S.pos k z))
  have e5 := nsq_sub_le F ((F.P k ^ F.clock k s).mulVec (f k))
    (fun z => Body.heatOp S.body q s u (S.pos k z)) (fun z => Body.heatOp S.body q t u (S.pos k z))
  linarith

/-- `uniform_of_semigroupLimit` for the effective matrix of Theorem A. -/
theorem semigroup_uniform (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Strong f u) {a b : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Set.Icc a b,
      nsq F k (fun z => (F.P k ^ F.clock k t).mulVec (f k) z -
        Body.heatOp S.body q t u (S.pos k z)) < ε :=
  uniform_of_semigroupLimit hq (semigroupLimit S Λ hC hq) hf ha

/-- Strong convergence along times `t k → t > 0`. -/
theorem semigroup_moving (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Strong f u) {s : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hs : Tendsto s atTop (𝓝 t)) :
    S.Strong (fun k => (F.P k ^ F.clock k (s k)).mulVec (f k)) (Body.heatOp S.body q t u) := by
  have hμ := Compact.measureLimit S
  have hP := semigroupLimit S Λ hC hq f u hf t ht
  obtain ⟨B, hB⟩ := Strong.exists_bound hμ hf
  have hB0 : 0 ≤ B := (nsq_nonneg F (f 0)).trans (hB 0)
  refine strong_of_approx hμ hP.1 fun δ hδ => ⟨_, _, hP, by simpa using hδ, ?_⟩
  let r := min 1 (δ / (B + 1))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hrB : r ^ 2 * B < δ := by
    have h1 : r ≤ 1 := min_le_left _ _
    have h2 : r * (B + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : r ^ 2 ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hB0]
  have ha : 0 < t / 2 := half_pos ht
  filter_upwards [eventually_nsq_clock_sub_le (F := F) (b := t + 1) ha (half_pos hr),
    hs.eventually (Icc_mem_nhds (half_lt_self ht) (lt_add_one t)),
    hs.eventually (Metric.ball_mem_nhds t (show 0 < r / 2 * (t / 2) by positivity))] with k h1 h2 h3
  refine (h1 t ⟨(half_lt_self ht).le, (lt_add_one t).le⟩ (s k) h2 (f k)).trans_lt
    (lt_of_le_of_lt ?_ hrB)
  have h4 : |t - s k| / (t / 2) ≤ r / 2 := by
    rw [div_le_iff₀ ha, abs_sub_comm]
    exact (show |s k - t| < r / 2 * (t / 2) from h3).le
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (hB k) (nsq_nonneg F _)
    (sq_nonneg _)

/-- Pairings of the discrete semigroup with continuous functions, for Kernel. -/
theorem semigroup_pairing (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q)
    {g h : S.V → ℝ} (hg : Continuous g) (hh : Continuous h) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => F.inner k (fun z => h (S.pos k z))
      ((F.P k ^ F.clock k t).mulVec fun w => g (S.pos k w))) atTop
      (𝓝 (∫ x, h x * Body.heatOp S.body q t g x ∂Body.vol S.body)) :=
  Strong.tendsto_inner (Compact.measureLimit S) (strong_restrict hh)
    (semigroupLimit S Λ hC hq _ g (strong_restrict hg) t ht)

end ReflectedFiber.Operators
