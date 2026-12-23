module

public import ReflectedFiber.Contracts
import ReflectedFiber.ColumnsContract
import ReflectedFiber.Energy
import ReflectedFiber.NeumannTheory
import ReflectedFiber.Profile

/-!
# Strong approximation at infinite energy

`paper/forms.tex`, end of the section "Approximation up to the boundary" (line 104): the case
`E(u) = ∞` of the upper Mosco inequality. `Contract.EnergyUpper` covers `u ∈ H¹(K)` only.

* `exists_strong`: every `u ∈ L²(ν)` is the strong limit of functions on the fibers. They are the
  restrictions of continuous functions `g k → u`, chosen by a diagonal argument. No energy, no matrix
  and no labels are involved.
* `tendsto_energy_atTop`: if `u ∉ H¹(K)`, the energies tend to infinity along *every* sequence with
  weak limit `u`. This uses the lower bound of Energy.
* `exists_strong_of_infinite`: the two together, for `u ∈ L²(ν)` outside `H¹(K)`.
* `extForm`: the form with values in `[0, ∞]`, equal to `∞` outside `H¹(K)` (`extForm_of_weakGrad`,
  `extForm_eq_top_iff`).
* `extForm_le_liminf`, `exists_recovery`: both Mosco inequalities on all of `L²(ν)`. The recovery
  sequence is that of Energy at finite energy and that of `exists_strong` at infinite energy.
* `exists_infinite`: the second case occurs for every scaling limit.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

namespace ReflectedFiber.StrongApprox

/-! ### The form with values in `[0, ∞]` -/

section Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {u : V → ℝ}

/-- The limiting energy on `L²(ν)`, extended by `∞` outside `H¹(K)`. Weak gradients are unique almost
everywhere, so the infimum has at most one value. -/
noncomputable def extForm (K : Set V) (C : V →L[ℝ] V) (u : V → ℝ) : ℝ≥0∞ :=
  ⨅ (G : V → V) (_ : Body.HasWeakGrad K u G), ENNReal.ofReal (Body.form K C G G)

/-- On `H¹(K)` it is the form of `Contracts`. -/
theorem extForm_of_weakGrad (hc : Convex ℝ K) (hm : MeasurableSet K) {G : V → V}
    (h : Body.HasWeakGrad K u G) : extForm K C u = ENNReal.ofReal (Body.form K C G G) := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' => le_of_eq ?_)
  have e : G =ᵐ[Body.vol K] G' := Neumann.weakGrad_unique hc hm h.memLp_grad h'.memLp_grad
    (fun φ hφ => h.integral_eq φ hφ.1 hφ.2 hφ.3) fun φ hφ => h'.integral_eq φ hφ.1 hφ.2 hφ.3
  rw [Neumann.form_congr_ae e e]

/-- It is infinite exactly outside `H¹(K)`. -/
theorem extForm_eq_top_iff : extForm K C u = ∞ ↔ ∀ G, ¬ Body.HasWeakGrad K u G := by
  simp only [extForm, iInf_eq_top, ENNReal.ofReal_ne_top, imp_false]

/-- **`H¹(K)` is a proper subset of `L²(ν)`.** The function is `∑ 2⁻ʲ e_j` for normalized
eigenfunctions `e_j` with eigenvalues at least `4ʲ`. -/
theorem exists_not_weakGrad [Nontrivial V] (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ u : V → ℝ, MemLp u 2 (Body.vol K) ∧ ∀ G, ¬ Body.HasWeakGrad K u G := by
  have hC : Body.IsPosDef (ContinuousLinearMap.id ℝ V) :=
    ⟨fun _ _ => rfl, fun v hv => real_inner_self_pos.2 hv⟩
  obtain ⟨β, e, hs⟩ := Neumann.exists_l2Spectrum (hC := hC) hK hc hi
    (NeumannKernel.sobolevCompact hK hc hi)
  obtain ⟨σ, hσ, hβ⟩ := extraction_forall_of_eventually' fun j : ℕ =>
    eventually_atTop.1 (hs.tendsto.eventually_ge_atTop ((4 : ℝ) ^ j))
  let w (j : ℕ) : Neumann.L2 K := (Neumann.bodyForm K hC).ι (e (σ j))
  have hw : Orthonormal ℝ w := hs.orthonormal.comp σ hσ.injective
  have hsum : Summable fun j : ℕ => ((1 / 2 : ℝ) ^ j) • w j := by
    refine Summable.of_norm ?_
    simp only [norm_smul, hw.1, mul_one, norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) (by norm_num)
  obtain ⟨f, hf⟩ := hsum
  have hcoef (j : ℕ) : ⟪f, w j⟫ = (1 / 2 : ℝ) ^ j := by
    have h1 := hf.mapL (innerSL ℝ (w j))
    have h2 := hasSum_single (f := fun i => innerSL ℝ (w j) (((1 / 2 : ℝ) ^ i) • w i)) j
      fun i hij => by
        simp only [innerSL_apply_apply, real_inner_smul_right, hw.2 hij.symm, mul_zero]
    have h3 := h1.unique h2
    simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hw.1] at h3
    rw [real_inner_comm, h3]
    ring
  refine ⟨f, Lp.memLp f, fun G hG => ?_⟩
  obtain ⟨v, hv, -⟩ := Neumann.exists_sobolev hG
  have hv' : (Neumann.bodyForm K hC).ι v = f := Lp.ext hv
  obtain ⟨N, hN⟩ := exists_nat_gt ((Neumann.bodyForm K hC).a v v)
  have h1 := hs.sum_le_energy v ((Finset.range N).image σ)
  rw [Finset.sum_image hσ.injective.injOn, hv'] at h1
  have h2 : (N : ℝ) ≤ ∑ j ∈ Finset.range N,
      β (σ j) * ⟪f, (Neumann.bodyForm K hC).ι (e (σ j))⟫ ^ 2 := by
    have h3 : ∑ _j ∈ Finset.range N, (1 : ℝ) = N := by simp
    rw [← h3]
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 : ⟪f, (Neumann.bodyForm K hC).ι (e (σ j))⟫ = (1 / 2 : ℝ) ^ j := hcoef j
    have h5 : (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; norm_num
    rw [h4]
    exact h5.symm.trans_le (mul_le_mul_of_nonneg_right (hβ j) (sq_nonneg _))
  linarith

end Body

/-! ### Strong approximation in `L²` -/

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- **Strong approximation on `L²(ν)`.** The approximants are restrictions of continuous functions
that converge to `u`. No weak derivative of `u` is assumed. -/
theorem exists_strong_restrict {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body)) :
    ∃ g : ℕ → S.V → ℝ, (∀ k, Continuous (g k)) ∧
      Tendsto (fun k => ∫ x, (g k x - u x) ^ 2 ∂Body.vol S.body) atTop (𝓝 0) ∧
      S.Strong (fun k z => g k (S.pos k z)) u := by
  have hμ := Columns.measureLimit S
  have hε (i : ℕ) : (0 : ℝ) < 1 / (i + 1) := Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg hgu using fun i : ℕ => Compact.exists_continuous_near hμ hu (hε i)
  have hgL (i) := Compact.memLp_of_continuous hμ (hg i)
  -- stage `i`: the grid distances to the earlier functions are close to the distances in `L²(ν)`
  have hP (i : ℕ) : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (i + 1),
      Compact.nsq F k (fun z => g j (S.pos k z) - g i (S.pos k z)) <
        ∫ x, (g j x - g i x) ^ 2 ∂Body.vol S.body + 1 / (i + 1) :=
    (eventually_all_finset _).2 fun j _ =>
      (Compact.tendsto_nsq_restrict hμ ((hg j).sub (hg i))).eventually_lt_const
        (lt_add_of_pos_right _ (hε i))
  obtain ⟨i, hi, hiP⟩ := Energy.exists_diagonal hP
  refine ⟨fun k => g (i k), fun k => hg _, squeeze_zero
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hgu (i k)).le) (hlim.comp hi),
    hu, fun δ hδ => ?_⟩
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const (show 0 < δ / 8 by positivity)).exists
  refine ⟨g j, hg j, (hgu j).trans (by linarith), ?_⟩
  filter_upwards [hiP, hi.eventually_ge_atTop j,
    (hlim.comp hi).eventually_lt_const (show 0 < δ / 8 by positivity)] with k h1 h2 h3
  simp only [Function.comp_apply] at h3
  have h4 := h1 j (Finset.mem_range.2 (Nat.lt_succ_of_le h2))
  have h5 : ∫ x, (g j x - g (i k) x) ^ 2 ∂Body.vol S.body ≤
      2 * ∫ x, (g j x - u x) ^ 2 ∂Body.vol S.body +
        2 * ∫ x, (g (i k) x - u x) ^ 2 ∂Body.vol S.body := by
    have i1 : Integrable (fun x => (g j x - u x) ^ 2) (Body.vol S.body) :=
      ((hgL j).sub hu).integrable_sq
    have i2 : Integrable (fun x => (g (i k) x - u x) ^ 2) (Body.vol S.body) :=
      ((hgL (i k)).sub hu).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
      (i2.const_mul 2)]
    refine integral_mono ((hgL j).sub (hgL (i k))).integrable_sq
      ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
    change _ ≤ 2 * (g j x - u x) ^ 2 + 2 * (g (i k) x - u x) ^ 2
    nlinarith [sq_nonneg (g j x - u x + (g (i k) x - u x))]
  have h6 := hgu j
  have h7 := hgu (i k)
  change Compact.nsq F k _ < δ
  linarith

/-- Every `u ∈ L²(ν)` is a strong limit. -/
theorem exists_strong {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body)) : ∃ f, S.Strong f u :=
  let ⟨_, _, _, h⟩ := exists_strong_restrict S hu
  ⟨_, h⟩

/-! ### The energies at infinite limit energy -/

variable (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
include Λ

/-- Outside `H¹(K)` the energies of every weakly convergent sequence tend to infinity. -/
theorem tendsto_energy_atTop (hC : IsEffective S Λ C) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Weak f u) (hu : ∀ G, ¬ Body.HasWeakGrad S.body u G) :
    Tendsto (fun k => F.energy k (f k)) atTop atTop := by
  refine tendsto_atTop.2 fun J => ?_
  by_contra h
  obtain ⟨G, hG, -⟩ := Energy.energyLower S Λ hC f u hf J
    ((not_eventually.1 h).mono fun k hk => (not_le.1 hk).le)
  exact hu G hG

/-- **The case `E(u) = ∞`.** A strongly convergent sequence exists, and its energies tend to the
value `∞` of the limiting form. -/
theorem exists_strong_of_infinite {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body))
    (h : ∀ G, ¬ Body.HasWeakGrad S.body u G) :
    ∃ f, S.Strong f u ∧ Tendsto (fun k => F.energy k (f k)) atTop atTop := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective S Λ
  obtain ⟨f, hf⟩ := exists_strong S hu
  exact ⟨f, hf, tendsto_energy_atTop S Λ hC (Compact.Strong.weak (Columns.measureLimit S) hf) h⟩

/-! ### Both Mosco inequalities on `L²` -/

/-- **Lower inequality**, with values in `[0, ∞]`. -/
theorem extForm_le_liminf (hC : IsEffective S Λ C) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Weak f u) :
    extForm S.body C u ≤ liminf (fun k => ENNReal.ofReal (F.energy k (f k))) atTop := by
  by_contra! h
  obtain ⟨a, h1, h2⟩ := exists_between h
  have ha : a ≠ ∞ := h2.ne_top
  obtain ⟨G, hG, hJ⟩ := Energy.energyLower S Λ hC f u hf a.toReal
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono fun k hk =>
      (ENNReal.ofReal_le_iff_le_toReal ha).1 hk.le)
  exact h2.not_ge ((iInf₂_le G hG).trans ((ENNReal.ofReal_le_iff_le_toReal ha).2 hJ))

/-- **Recovery sequences on all of `L²(ν)`**, with values in `[0, ∞]`. For `u ∈ H¹(K)` this is
`Energy.energyUpper`; otherwise it is `exists_strong_of_infinite`. -/
theorem exists_recovery (hC : IsEffective S Λ C) {u : S.V → ℝ}
    (hu : MemLp u 2 (Body.vol S.body)) :
    ∃ f, S.Strong f u ∧ Tendsto (fun k => ENNReal.ofReal (F.energy k (f k))) atTop
      (𝓝 (extForm S.body C u)) := by
  by_cases h : ∃ G, Body.HasWeakGrad S.body u G
  · obtain ⟨G, hG⟩ := h
    obtain ⟨f, hf, hE⟩ := Energy.energyUpper S Λ hC u G hG
    refine ⟨f, hf, ?_⟩
    rw [extForm_of_weakGrad (Profile.convex_body S) S.isCompact_body.measurableSet hG]
    exact ENNReal.tendsto_ofReal hE
  · have h' := not_exists.1 h
    obtain ⟨f, hf, hE⟩ := exists_strong_of_infinite S Λ hu h'
    refine ⟨f, hf, ?_⟩
    rw [extForm_eq_top_iff.2 h']
    exact ENNReal.tendsto_ofReal_atTop.comp hE

omit Λ in
/-- The case of infinite energy occurs for every scaling limit. -/
theorem exists_infinite (C : S.V →L[ℝ] S.V) :
    ∃ u : S.V → ℝ, MemLp u 2 (Body.vol S.body) ∧ extForm S.body C u = ∞ := by
  have := Profile.nontrivial_V S
  obtain ⟨u, hu, h⟩ := exists_not_weakGrad S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S)
  exact ⟨u, hu, extForm_eq_top_iff.2 h⟩

end ReflectedFiber.StrongApprox
