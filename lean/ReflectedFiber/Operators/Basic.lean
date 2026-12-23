module

public import ReflectedFiber.Compact
public import ReflectedFiber.Operators.Clock
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Independent estimates and convergence tools for the passage from forms to transition operators. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Polynomial

namespace ReflectedFiber.Operators

open Compact

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}

/-- Comparison with zero and the discrete Cauchy–Schwarz inequality control both energy
and squared norm of a resolvent minimizer. -/
theorem resolvent_bounds {k : ℕ} {α : ℝ} (hα : 0 < α) (g f : F.State k → ℝ)
    (h : F.energy k f + α * nsq F k f ≤ 2 * F.inner k g f) :
    F.energy k f + (α / 2) * nsq F k f ≤ (2 / α) * nsq F k g := by
  have hcs := inner_sq_le F g f
  have hyoung : 2 * F.inner k g f ≤ (α / 2) * nsq F k f + (2 / α) * nsq F k g := by
    have h2 : 0 ≤ (α / 2) * nsq F k f := mul_nonneg (by positivity) (nsq_nonneg F f)
    have h3 : 0 ≤ (2 / α) * nsq F k g := mul_nonneg (by positivity) (nsq_nonneg F g)
    have hm : ((α / 2) * nsq F k f) * ((2 / α) * nsq F k g) =
        nsq F k g * nsq F k f := by field_simp [hα.ne']
    exact (abs_le_of_sq_le_sq' (by
      nlinarith [sq_nonneg ((α / 2) * nsq F k f - (2 / α) * nsq F k g)])
      (add_nonneg h2 h3)).2
  linarith

/-- The discrete resolvent equation gives the bound directly by testing against its solution. -/
theorem resolvent_equation_bounds {k : ℕ} {α : ℝ} (hα : 0 < α) (g f : F.State k → ℝ)
    (h : α • f + (F.scale k : ℝ) ^ 2 • (f - (F.P k).mulVec f) = g) :
    F.energy k f + (α / 2) * nsq F k f ≤ (2 / α) * nsq F k g := by
  have htest : F.inner k g f = α * nsq F k f + F.energy k f := by
    rw [inner_comm F g f, ← h]
    simp only [FiberFamily.inner, FiberFamily.energy, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ α,
      mul_left_comm _ ((F.scale k : ℝ) ^ 2), ← Finset.mul_sum]
  have hpos := add_nonneg (energy_nonneg F f) (mul_nonneg hα.le (nsq_nonneg F f))
  exact resolvent_bounds hα g f (by linarith)

/-- Strongly convergent data give the global form-norm bound used for compact extraction. -/
theorem resolvent_bounded (hμ : Contract.MeasureLimit S) {α : ℝ} (hα : 0 < α)
    {g f : ∀ k, F.State k → ℝ} {v : S.V → ℝ} (hg : S.Strong g v)
    (hf : ∀ k, α • f k + (F.scale k : ℝ) ^ 2 • (f k - (F.P k).mulVec (f k)) = g k) :
    ∃ B, ∀ k, F.inner k (f k) (f k) + F.energy k (f k) ≤ B := by
  obtain ⟨B, hB⟩ := Strong.exists_bound hμ hg
  let c := min 1 (α / 2)
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine ⟨(2 / α) * B / c, fun k => (le_div_iff₀ hc).2 ?_⟩
  calc
    _ = c * nsq F k (f k) + c * F.energy k (f k) := by
      change (nsq F k (f k) + F.energy k (f k)) * c = _
      ring
    _ ≤ (α / 2) * nsq F k (f k) + F.energy k (f k) := by
      apply add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (nsq_nonneg F _))
      simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (α / 2)) (energy_nonneg F (f k))
    _ ≤ (2 / α) * nsq F k (g k) := by
      rw [add_comm]
      exact resolvent_equation_bounds hα _ _ (hf k)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB k) (by positivity)

/-- The original discrete clock, uniformly over the whole scaled spectral interval. -/
theorem fiber_discrete_clock {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 ((F.scale k : ℝ) ^ 2),
      |(1 - x / (F.scale k : ℝ) ^ 2) ^ F.clock k t - Real.exp (-t * x)| < ε := by
  have hs : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  exact discrete_clock (by simpa only [pow_two] using hs.atTop_mul_atTop₀ hs) ha hε

private theorem integral_sub_triangle {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {f g h : V → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ x, (f x - h x) ^ 2 ∂μ ≤
      2 * (∫ x, (f x - g x) ^ 2 ∂μ) + 2 * (∫ x, (g x - h x) ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => 2 * (f x - g x) ^ 2) μ :=
    (hf.sub hg).integrable_sq.const_mul 2
  have hgh : Integrable (fun x => 2 * (g x - h x) ^ 2) μ :=
    (hg.sub hh).integrable_sq.const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hfg hgh]
  exact integral_mono (hf.sub hh).integrable_sq (hfg.add hgh)
    (fun x => by dsimp; nlinarith [sq_nonneg (f x - g x - (g x - h x))])

/-- Strong convergence passes through uniform approximation in the two squared norms. -/
theorem strong_of_approx (hμ : Contract.MeasureLimit S)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body))
    (h : ∀ δ > 0, ∃ g v, S.Strong g v ∧
      (∫ x, (v x - u x) ^ 2 ∂Body.vol S.body) < δ ∧
      ∀ᶠ k in atTop, nsq F k (fun z => g k z - f k z) < δ) :
    S.Strong f u := by
  refine ⟨hu, fun δ hδ => ?_⟩
  obtain ⟨g, v, hgv, hvu, hgf⟩ := h (δ / 4) (by positivity)
  obtain ⟨w, hw, hwv, hwg⟩ := hgv.2 (δ / 4) (by positivity)
  refine ⟨w, hw, ?_, ?_⟩
  · linarith [integral_sub_triangle (memLp_of_continuous hμ hw) hgv.1 hu]
  · filter_upwards [hwg, hgf] with k hwk hgk
    have := nsq_sub_le F (fun z => w (S.pos k z)) (g k) (f k)
    change nsq F k (fun z => w (S.pos k z) - g k z) < δ / 4 at hwk
    change nsq F k (fun z => w (S.pos k z) - f k z) < δ
    linarith

private theorem strong_add (hμ : Contract.MeasureLimit S)
    {f g : ∀ k, F.State k → ℝ} {u v : S.V → ℝ}
    (hf : S.Strong f u) (hg : S.Strong g v) :
    S.Strong (fun k => f k + g k) (u + v) := by
  refine ⟨hf.1.add hg.1, fun δ hδ => ?_⟩
  obtain ⟨p, hp, hpu, hpf⟩ := hf.2 (δ / 4) (by positivity)
  obtain ⟨q, hq, hqv, hqg⟩ := hg.2 (δ / 4) (by positivity)
  refine ⟨p + q, hp.add hq, ?_, ?_⟩
  · have h := integral_sub_triangle
      ((memLp_of_continuous hμ hp).add (memLp_of_continuous hμ hq))
      (hf.1.add (memLp_of_continuous hμ hq)) (hf.1.add hg.1)
    simp only [Pi.add_apply, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] at h ⊢
    linarith
  · filter_upwards [hpf, hqg] with k hpk hqk
    have h := nsq_sub_le F (fun z => p (S.pos k z) + q (S.pos k z))
      (fun z => f k z + q (S.pos k z)) (fun z => f k z + g k z)
    simp only [Pi.add_apply, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] at h ⊢
    change nsq F k (fun z => p (S.pos k z) - f k z) < δ / 4 at hpk
    change nsq F k (fun z => q (S.pos k z) - g k z) < δ / 4 at hqk
    change nsq F k _ < δ
    linarith

private theorem strong_smul {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Strong f u) (c : ℝ) : S.Strong (fun k => c • f k) (c • u) := by
  refine ⟨hf.1.const_smul c, fun δ hδ => ?_⟩
  let η := δ / (c ^ 2 + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : c ^ 2 * η < δ := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨p, hp, hpu, hpf⟩ := hf.2 η hη
  refine ⟨c • p, hp.const_smul c, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hpu.le (sq_nonneg c)).trans_lt hsmall
  · filter_upwards [hpf] with k hk
    have hs : nsq F k (fun z => c * (p (S.pos k z) - f k z)) =
        c ^ 2 * nsq F k (fun z => p (S.pos k z) - f k z) := by
      simp only [FiberFamily.inner]
      rw [mul_left_comm (c ^ 2)]
      apply congrArg ((F.card k : ℝ)⁻¹ * ·)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change nsq F k (fun z => p (S.pos k z) - f k z) < η at hk
    change nsq F k (fun z => c * p (S.pos k z) - c * f k z) < δ
    simp only [← mul_sub, hs]
    exact (mul_le_mul_of_nonneg_left hk.le (sq_nonneg c)).trans_lt hsmall

/-- Strong convergence of the resolvent on strongly convergent inputs implies the same property
for every polynomial in the resolvent. The operator convergence is an explicit hypothesis. -/
theorem polynomial_limit (hμ : Contract.MeasureLimit S)
    (Rk : ∀ k, Module.End ℝ (F.State k → ℝ))
    (R : Module.End ℝ (Lp ℝ 2 (Body.vol S.body)))
    (hR : ∀ {f : ∀ k, F.State k → ℝ} {u : Lp ℝ 2 (Body.vol S.body)},
      S.Strong f u → S.Strong (fun k => Rk k (f k)) (R u))
    {f : ∀ k, F.State k → ℝ} {u : Lp ℝ 2 (Body.vol S.body)}
    (hf : S.Strong f u) (p : ℝ[X]) :
    S.Strong (fun k => Polynomial.aeval (Rk k) p (f k)) (Polynomial.aeval R p u) := by
  have hpow (j : ℕ) : S.Strong (fun k => (Rk k ^ j) (f k)) ((R ^ j) u) := by
    induction j with
    | zero => simpa using hf
    | succ j ih => simpa only [pow_succ', mul_apply_eq_comp] using hR ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    exact Strong.congr (strong_add hμ hp hq) (Lp.coeFn_add _ _).symm
  | monomial j c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply]
    exact Strong.congr (strong_smul (hpow j) c) (Lp.coeFn_smul _ _).symm

/-- The approximation step of functional calculus. Its two squared-norm error estimates are
inputs so that the discrete and continuum spectral representations can be supplied separately. -/
theorem functional_limit (hμ : Contract.MeasureLimit S)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body))
    (G : ℝ → ℝ) (hG : ContinuousOn G (Set.Icc 0 1))
    (fk : ℝ[X] → ∀ k, F.State k → ℝ) (v : ℝ[X] → S.V → ℝ)
    (hp : ∀ p, S.Strong (fk p) (v p))
    {M : ℝ} (hM : 0 ≤ M)
    (herror : ∀ (p : ℝ[X]) η, 0 < η → (∀ x ∈ Set.Icc 0 1, |p.eval x - G x| < η) →
      (∫ x, (v p x - u x) ^ 2 ∂Body.vol S.body) ≤ M * η ^ 2 ∧
      ∀ᶠ k in atTop, nsq F k (fun z => fk p k z - f k z) ≤ M * η ^ 2) :
    S.Strong f u := by
  refine strong_of_approx hμ hu fun δ hδ => ?_
  let η := min 1 (δ / (M + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hsmall : M * η ^ 2 < δ := by
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hηδ : η ≤ δ / (M + 1) := min_le_right _ _
    have hsq : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
    have hprod := (le_div_iff₀ (show 0 < M + 1 by positivity)).1 hηδ
    exact (mul_le_mul_of_nonneg_left hsq hM).trans_lt (by linarith)
  obtain ⟨p, hpG⟩ := exists_polynomial_near_of_continuousOn 0 1 G hG η hη
  obtain ⟨hv, hk⟩ := herror p η hη hpG
  exact ⟨fk p, v p, hp p, hv.trans_lt hsmall, hk.mono fun _ h => h.trans_lt hsmall⟩

private theorem tendsto_of_extractions {a : ℕ → ℝ} {y : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => a (φ (ψ k))) atTop (𝓝 y)) :
    Tendsto a atTop (𝓝 y) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ, _, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, _, hh⟩ := h (ns ∘ φ) hmono
  exact ⟨φ ∘ ψ, hh⟩

/-- If every subsequence admits a further subsequence with the same strong limit, then the
whole norm-bounded sequence converges strongly. -/
theorem strong_of_extractions (hμ : Contract.MeasureLimit S)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body))
    (hB : ∃ B, ∀ k, nsq F k (f k) ≤ B)
    (h : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (S.subseq (φ ∘ ψ) (hφ.comp hψ)).Strong (fun k => f (φ (ψ k))) u) :
    S.Strong f u := by
  refine Weak.strong hμ ⟨hu, hB, fun p hp => ?_⟩ ?_
  · apply tendsto_of_extractions
    intro φ hφ
    obtain ⟨ψ, hψ, hh⟩ := h φ hφ
    exact ⟨ψ, hψ, (Strong.weak (measureLimit_subseq hμ (hφ.comp hψ)) hh).2.2 p hp⟩
  · apply tendsto_of_extractions
    intro φ hφ
    obtain ⟨ψ, hψ, hh⟩ := h φ hφ
    exact ⟨ψ, hψ, Strong.tendsto_nsq (measureLimit_subseq hμ (hφ.comp hψ)) hh⟩

/-- A strong cluster limit of discrete minimizers minimizes the continuum objective.
The two energy inequalities and the discrete minimum property are explicit inputs. -/
theorem resolvent_minimum_of_strong
    {C : S.V →L[ℝ] S.V} (hμ : Contract.MeasureLimit S)
    (hlower : Contract.EnergyLower S C) (hupper : Contract.EnergyUpper S C)
    {α : ℝ} {g f : ∀ k, F.State k → ℝ} {v u : S.V → ℝ}
    (hg : S.Strong g v) (hf : S.Strong f u)
    (hgrad : ∀ {G G'}, Body.HasWeakGrad S.body u G → Body.HasWeakGrad S.body u G' →
      G =ᵐ[Body.vol S.body] G')
    (hmin : ∀ k w, F.energy k (f k) + α * nsq F k (f k) - 2 * F.inner k (g k) (f k) ≤
      F.energy k w + α * nsq F k w - 2 * F.inner k (g k) w) :
    ∃ G, Body.HasWeakGrad S.body u G ∧ ∀ w Gw, Body.HasWeakGrad S.body w Gw →
      Body.form S.body C G G + α * (∫ x, u x ^ 2 ∂Body.vol S.body) -
        2 * (∫ x, v x * u x ∂Body.vol S.body) ≤
      Body.form S.body C Gw Gw + α * (∫ x, w x ^ 2 ∂Body.vol S.body) -
        2 * (∫ x, v x * w x ∂Body.vol S.body) := by
  let mass (w : S.V → ℝ) := α * (∫ x, w x ^ 2 ∂Body.vol S.body) -
    2 * (∫ x, v x * w x ∂Body.vol S.body)
  let massk (w : ∀ k, F.State k → ℝ) (k : ℕ) :=
    α * nsq F k (w k) - 2 * F.inner k (g k) (w k)
  have hm {w : S.V → ℝ} {wk : ∀ k, F.State k → ℝ} (hw : S.Strong wk w) :
      Tendsto (massk wk) atTop (𝓝 (mass w)) :=
    ((Strong.tendsto_nsq hμ hw).const_mul α).sub ((Strong.tendsto_inner hμ hg hw).const_mul 2)
  have hbound : ∃ J, ∃ᶠ k in atTop, F.energy k (f k) ≤ J := by
    refine ⟨1 - mass u, ?_⟩
    apply Eventually.frequently
    have hm0 : ∀ᶠ k in atTop, mass u - 1 < massk f k :=
      Filter.Tendsto.eventually_const_lt (sub_lt_self (mass u) zero_lt_one) (hm hf)
    filter_upwards [hm0] with k hk
    have hz : F.energy k (0 : F.State k → ℝ) + α * nsq F k 0 -
        2 * F.inner k (g k) 0 = 0 := by
      simp [FiberFamily.energy, FiberFamily.inner]
    have hh := hmin k 0
    rw [hz] at hh
    unfold massk at hk
    linarith
  obtain ⟨J, hJ⟩ := hbound
  obtain ⟨G, hG, _⟩ := hlower f u (Strong.weak hμ hf) J hJ
  refine ⟨G, hG, fun w Gw hw => ?_⟩
  obtain ⟨wk, hwk, hwE⟩ := hupper w Gw hw
  have ht : Tendsto (fun k => F.energy k (wk k) + massk wk k - massk f k) atTop
      (𝓝 (Body.form S.body C Gw Gw + mass w - mass u)) :=
    (hwE.add (hm hwk)).sub (hm hf)
  have hc (δ : ℝ) (hδ : 0 < δ) :
      ∃ G', Body.HasWeakGrad S.body u G' ∧
        Body.form S.body C G' G' ≤ Body.form S.body C Gw Gw + mass w - mass u + δ := by
    apply hlower f u (Strong.weak hμ hf)
    apply Eventually.frequently
    filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hδ)] with k hk
    have hh := hmin k (wk k)
    unfold massk at hk
    linarith
  -- The value of the form is independent of the representative of the weak gradient.
  have hle : Body.form S.body C G G ≤ Body.form S.body C Gw Gw + mass w - mass u := by
    by_contra! hbad
    obtain ⟨G', hG', hE'⟩ := hc ((Body.form S.body C G G -
        (Body.form S.body C Gw Gw + mass w - mass u)) / 2) (by linarith)
    have heq : Body.form S.body C G G = Body.form S.body C G' G' := by
      apply integral_congr_ae
      filter_upwards [hgrad hG hG'] with x hx
      rw [hx]
    linarith
  unfold mass at hle
  linarith

end ReflectedFiber.Operators
