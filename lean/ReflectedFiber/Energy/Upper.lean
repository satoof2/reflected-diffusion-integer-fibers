module

public import ReflectedFiber.Energy.Lower
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import ReflectedFiber.ColumnsContract

/-!
# Recovery sequences

The second half of "The two energy inequalities" of `paper/forms.tex`.

* `recovery`: the function `g (ξ z) + L⁻¹ χ_a(∇g (ξ z))` with the corrector `χ` of finite width. It is
  linear in `g` (`recovery_add`, `recovery_smul`).
* `CellLimit.recovery_strong`, `CellLimit.recovery_energy`: strong convergence and convergence of the
  energies for smooth `g` with compact support in `V`. No boundary condition on `K` is imposed.
* `CellLimit.upper`: recovery sequences for all of `H¹(K)`, by a diagonal argument. The density of
  smooth functions is the explicit argument `Contract.SmoothDense`.
-/

@[expose] public section

open Filter Finset MeasureTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Cell
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.Energy

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F} (c : Chart S)
  {C : S.V →L[ℝ] S.V}

/-! ### The corrected restriction of a smooth function -/

/-- The corrector as a linear functional of the covector. -/
noncomputable def corrL (k : ℕ) (a : Fin c.e → ℤ) : S.V →ₗ[ℝ] ℝ where
  toFun v := corrector c k (incr v) a
  map_add' v w := by rw [Submodule.coe_add, incr_add, map_add]; rfl
  map_smul' r v := by rw [Submodule.coe_smul, incr_smul, map_smul]; rfl

theorem residL_eq (k : ℕ) (g a) (v : S.V) :
    residL c k g a v = ⟪v, dir S g⟫ + corrL c k (a + sigma c g) v - corrL c k a v := by
  rw [← inner_dir]; rfl

/-- The function `g + L⁻¹ χᵀ ∇g` on the fiber. -/
noncomputable def recovery (g : S.V → ℝ) (k : ℕ) (z : F.State k) : ℝ :=
  g (xi S k z) + (F.scale k : ℝ)⁻¹ * corrL c k (c.lab k z) (gradient g (xi S k z))

theorem recovery_add {g g' : S.V → ℝ} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ g')
    (k : ℕ) (z : F.State k) :
    recovery c (g + g') k z = recovery c g k z + recovery c g' k z := by
  have : gradient (g + g') (xi S k z) = gradient g (xi S k z) + gradient g' (xi S k z) := by
    simp only [gradient, fderiv_add (hg _) (hg' _), map_add]
  simp only [recovery, this, map_add, Pi.add_apply]
  ring

theorem recovery_smul {g : S.V → ℝ} (hg : Differentiable ℝ g) (r : ℝ) (k : ℕ) (z : F.State k) :
    recovery c (r • g) k z = r * recovery c g k z := by
  have : gradient (r • g) (xi S k z) = r • gradient g (xi S k z) := by
    simp only [gradient, fderiv_const_smul (hg _), map_smulₛₗ]; rfl
  simp only [recovery, this, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The squared norm of the corrector at a label. -/
noncomputable def corrSize (k : ℕ) (a : Fin c.e → ℤ) : ℝ := ∑ i, corrL c k a (onb S i) ^ 2

theorem corrSize_nonneg (k : ℕ) (a : Fin c.e → ℤ) : 0 ≤ corrSize c k a :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The correctors are `o(L)` in mean square. -/
theorem tendsto_corrSize : Tendsto (fun k => (F.scale k : ℝ)⁻¹ ^ 2 *
    ((F.card k : ℝ)⁻¹ * ∑ z : F.State k, corrSize c k (c.lab k z))) atTop (𝓝 0) := by
  obtain ⟨A, hA, h⟩ := eventually_corrector_variance c
  let R := ∑ i, ∑ g ∈ D.moves, incr (onb S i : E n) g ^ 2
  have h1 : Tendsto (fun k => 2 * (A * R) * (c.width k / F.scale k) ^ 2) atTop (𝓝 0) := by
    simpa using (c.tendsto_width.pow 2).const_mul (2 * (A * R))
  refine squeeze_zero' (.of_forall fun k => ?_) ?_ h1
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (Compact.inv_card_pos F).le
      (sum_nonneg fun _ _ => corrSize_nonneg c k _))
  filter_upwards [h, eventually_state_avg_le c] with k h2 h3
  have h4 := h3 (corrSize c k) (corrSize_nonneg c k)
  have h5 : (#(c.labels k) : ℝ)⁻¹ * ∑ a ∈ c.labels k, corrSize c k a ≤ A * c.width k ^ 2 * R := by
    simp only [corrSize, R]
    rw [sum_comm, mul_sum, mul_sum]
    exact sum_le_sum fun i _ => h2 (incr (onb S i : E n))
  calc _ ≤ (F.scale k : ℝ)⁻¹ ^ 2 * (2 * (A * c.width k ^ 2 * R)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem norm_gradient_sub (g : S.V → ℝ) (x y : S.V) :
    ‖gradient g y - gradient g x‖ = ‖fderiv ℝ g y - fderiv ℝ g x‖ := by
  have h : gradient g y - gradient g x =
      (InnerProductSpace.toDual ℝ S.V).symm (fderiv ℝ g y - fderiv ℝ g x) :=
    (LinearIsometryEquiv.map_sub _ _ _).symm
  rw [h, LinearIsometryEquiv.norm_map]

theorem norm_gradient (g : S.V → ℝ) (x : S.V) : ‖gradient g x‖ = ‖fderiv ℝ g x‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem inner_gradient (g : S.V → ℝ) (x h : S.V) : ⟪gradient g x, h⟫ = fderiv ℝ g x h :=
  InnerProductSpace.toDual_symm_apply

theorem continuous_gradient {g : S.V → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ S.V).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

theorem exists_gradient_bound {g : S.V → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖gradient g x‖ ≤ M := by
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  exact ⟨K, K.2, fun x => (norm_gradient g x).trans_le (norm_fderiv_le_of_lipschitz ℝ hK)⟩

/-- The corrected restriction converges strongly. -/
theorem recovery_strong {g : S.V → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Tendsto (fun k => F.inner k (fun z => g (S.pos k z) - recovery c g k z)
      fun z => g (S.pos k z) - recovery c g k z) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hG⟩ := exists_gradient_bound hg hc
  have h0 := (tendsto_corrSize c).const_mul (2 * M ^ 2)
  rw [mul_zero] at h0
  rw [tendsto_order]
  refine ⟨fun a ha => .of_forall fun k => ha.trans_le (Compact.nsq_nonneg F _), fun ε hε => ?_⟩
  have hδ : 0 < min 1 (ε / 4) := by positivity
  filter_upwards [eventually_abs_sub_pos S hg.continuous
    (fun δ hδ => eventually_dist_xi_pos S hδ) hδ, h0.eventually_lt_const (half_pos hε)] with k h1 h2
  have h3 := Compact.nsq_sub_le F (k := k) (fun z => g (S.pos k z)) (fun z => g (xi S k z))
    (recovery c g k)
  have h4 : Compact.nsq F k (fun z => g (S.pos k z) - g (xi S k z)) ≤ (min 1 (ε / 4)) ^ 2 :=
    Compact.nsq_le_of_abs_le F fun z => by rw [abs_sub_comm]; exact (h1 z).le
  have h5 : Compact.nsq F k (fun z => g (xi S k z) - recovery c g k z) ≤ M ^ 2 *
      ((F.scale k : ℝ)⁻¹ ^ 2 * ((F.card k : ℝ)⁻¹ * ∑ z : F.State k, corrSize c k (c.lab k z))) := by
    rw [Compact.nsq, FiberFamily.inner, mul_left_comm (M ^ 2), mul_left_comm (M ^ 2), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Compact.inv_card_pos F).le
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h6 := linear_sq_le (corrL c k (c.lab k z)) (gradient g (xi S k z))
    have h7 : ‖gradient g (xi S k z)‖ ^ 2 * corrSize c k (c.lab k z) ≤
        M ^ 2 * corrSize c k (c.lab k z) := by
      have := corrSize_nonneg c k (c.lab k z)
      gcongr
      exact hG _
    calc _ = (F.scale k : ℝ)⁻¹ ^ 2 * corrL c k (c.lab k z) (gradient g (xi S k z)) ^ 2 := by
          rw [recovery]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h6.trans h7) (sq_nonneg _)
  have h6 : min 1 (ε / 4) ^ 2 ≤ ε / 4 := by
    have h7 := min_le_left 1 (ε / 4)
    have h8 := min_le_right 1 (ε / 4)
    nlinarith
  change Compact.nsq F k _ < ε
  linarith

/-- A perturbation that is small in mean square does not change the limit of the averages. -/
theorem tendsto_edgeAvg_add_sq {x y : ∀ k, (Fin n → ℤ) × F.State k × F.State k → ℝ} {A : ℝ}
    (hx : Tendsto (fun k => edgeAvg F k fun e => x k e ^ 2) atTop (𝓝 A))
    (hy : Tendsto (fun k => edgeAvg F k fun e => y k e ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => edgeAvg F k fun e => (x k e + y k e) ^ 2) atTop (𝓝 A) := by
  have h1 : Tendsto (fun k => edgeAvg F k fun e => x k e * y k e) atTop (𝓝 0) := by
    have h2 := (hx.mul hy).sqrt
    rw [mul_zero, Real.sqrt_zero] at h2
    exact squeeze_zero_norm (fun k => by
      rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (edgeAvg_mul_sq_le _ _)) h2
  have h2 := (hx.add (h1.const_mul 2)).add hy
  simp only [mul_zero, add_zero] at h2
  refine h2.congr fun k => ?_
  rw [← edgeAvg_mul_left, ← edgeAvg_add, ← edgeAvg_add]
  exact edgeAvg_congr fun e _ => by ring

variable {c}

/-- **Energies of the corrected restrictions.** -/
theorem CellLimit.recovery_energy (h : CellLimit c C) {g : S.V → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : Tendsto (fun k => F.energy k (recovery c g k)) atTop
      (𝓝 (Body.form S.body C (gradient g) (gradient g))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hp := D.prob_pos
  have hG := moveNorm_nonneg S
  obtain ⟨K, hK0, hK⟩ := exists_taylor hg hc
  obtain ⟨K', hK0', hK'⟩ := exists_lipschitz (hg.fderiv_right (m := 1) (by norm_num))
    (hc.fderiv ℝ)
  have h1 := (h.tendsto_quad (continuous_gradient hg1) (continuous_gradient hg1)).const_mul D.prob⁻¹
  simp only [inv_mul_cancel_left₀ hp.ne', ← sq] at h1
  let q (k : ℕ) (e : (Fin n → ℤ) × F.State k × F.State k) : ℝ :=
    residL c k e.1 (c.lab k e.2.1) (gradient g (xi S k e.2.1))
  let r (k : ℕ) (e : (Fin n → ℤ) × F.State k × F.State k) : ℝ :=
    F.scale k * (recovery c g k e.2.2 - recovery c g k e.2.1) - q k e
  have hr : Tendsto (fun k => edgeAvg F k fun e => r k e ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => 2 * (D.s * (K * moveNorm S ^ 2) ^ 2) * (F.scale k : ℝ)⁻¹ ^ 2 +
        2 * (K' * moveNorm S) ^ 2 * D.s * ((F.scale k : ℝ)⁻¹ ^ 2 *
          ((F.card k : ℝ)⁻¹ * ∑ z : F.State k, corrSize c k (c.lab k z)))) atTop (𝓝 0) := by
      simpa using (((tendsto_inv_scale F).pow 2).const_mul
        (2 * (D.s * (K * moveNorm S ^ 2) ^ 2))).add
        ((tendsto_corrSize c).const_mul (2 * (K' * moveNorm S) ^ 2 * D.s))
    refine squeeze_zero (fun k => edgeAvg_nonneg fun _ _ => sq_nonneg _) (fun k => ?_) h2
    have hL := F.scale_cast_pos k
    have h3 : edgeAvg F k (fun e => r k e ^ 2) ≤ edgeAvg F k fun e =>
        2 * ((F.scale k : ℝ)⁻¹ * (K * moveNorm S ^ 2)) ^ 2 +
          2 * (K' * ((F.scale k : ℝ)⁻¹ * moveNorm S)) ^ 2 * corrSize c k (c.lab k e.2.2) := by
      refine edgeAvg_mono fun e he => ?_
      have hs := (mem_edges.1 he).2
      have hl := lab_add c (z := e.2.1) (w := e.2.2) (mem_edges.1 he).1
        (by rw [hs, add_sub_cancel_left])
      have e1 : r k e = (F.scale k * (g (xi S k e.2.2) - g (xi S k e.2.1)) -
          ⟪gradient g (xi S k e.2.1), dir S e.1⟫) + corrL c k (c.lab k e.2.2)
            (gradient g (xi S k e.2.2) - gradient g (xi S k e.2.1)) := by
        simp only [r, q, recovery, residL_eq, ← hl, map_sub]
        field_simp
        ring
      have h4 : |F.scale k * (g (xi S k e.2.2) - g (xi S k e.2.1)) -
          ⟪gradient g (xi S k e.2.1), dir S e.1⟫| ≤ (F.scale k : ℝ)⁻¹ * (K * moveNorm S ^ 2) := by
        have h6 := hK (xi S k e.2.1) ((F.scale k : ℝ)⁻¹ • dir S e.1)
        rw [← xi_step S hs, map_smul, ← inner_gradient] at h6
        have h7 : F.scale k * (g (xi S k e.2.2) - g (xi S k e.2.1)) -
            ⟪gradient g (xi S k e.2.1), dir S e.1⟫ = F.scale k * (g (xi S k e.2.2) -
              g (xi S k e.2.1) - (F.scale k : ℝ)⁻¹ • ⟪gradient g (xi S k e.2.1), dir S e.1⟫) := by
          rw [smul_eq_mul]; field_simp
        rw [h7, abs_mul, abs_of_pos hL, ← Real.norm_eq_abs]
        calc _ ≤ (F.scale k : ℝ) * (K * ‖(F.scale k : ℝ)⁻¹ • dir S e.1‖ ^ 2) := by gcongr
          _ ≤ (F.scale k : ℝ) * (K * ((F.scale k : ℝ)⁻¹ * moveNorm S) ^ 2) := by
              rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hL).le]
              gcongr
              exact norm_dir_le S (mem_edges.1 he).1
          _ = _ := by field_simp
      have h5 : corrL c k (c.lab k e.2.2)
          (gradient g (xi S k e.2.2) - gradient g (xi S k e.2.1)) ^ 2 ≤
          (K' * ((F.scale k : ℝ)⁻¹ * moveNorm S)) ^ 2 * corrSize c k (c.lab k e.2.2) := by
        refine (linear_sq_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (corrSize_nonneg c k _)
        rw [norm_gradient_sub]
        gcongr
        exact (hK' _ _).trans (mul_le_mul_of_nonneg_left (norm_xi_sub_le he) hK0')
      have h6 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
      rw [e1]
      nlinarith [sq_nonneg ((F.scale k * (g (xi S k e.2.2) - g (xi S k e.2.1)) -
          ⟪gradient g (xi S k e.2.1), dir S e.1⟫) - corrL c k (c.lab k e.2.2)
            (gradient g (xi S k e.2.2) - gradient g (xi S k e.2.1)))]
    refine h3.trans ?_
    rw [edgeAvg_add, edgeAvg_mul_left (2 * (K' * ((F.scale k : ℝ)⁻¹ * moveNorm S)) ^ 2)]
    have h4 := edgeAvg_start_le (F := F) (k := k)
      (ψ := fun _ => 2 * ((F.scale k : ℝ)⁻¹ * (K * moveNorm S ^ 2)) ^ 2) fun _ => by positivity
    have h5 := edgeAvg_end_le (F := F) (k := k) (ψ := fun w => corrSize c k (c.lab k w))
      fun _ => corrSize_nonneg c k _
    rw [sum_const, card_univ, nsmul_eq_mul,
      show ((Fintype.card (F.State k) : ℕ) : ℝ) = F.card k from rfl,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (F.card_pos k).ne')] at h4
    refine (add_le_add h4 (mul_le_mul_of_nonneg_left h5 (by positivity))).trans_eq ?_
    ring
  have h2 := (tendsto_edgeAvg_add_sq h1 hr).const_mul D.prob
  rw [mul_inv_cancel_left₀ hp.ne'] at h2
  refine h2.congr fun k => ?_
  rw [energy_eq_edgeAvg]
  congr 1
  exact edgeAvg_congr fun e _ => by simp only [r, q]; ring

/-! ### All of `H¹(K)` -/

/-- A diagonal sequence: finitely many conditions at each stage hold from some index on. -/
theorem exists_diagonal {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ k in atTop, P i k) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ ∀ᶠ k in atTop, P (i k) k := by
  classical
  choose N hN using fun i => eventually_atTop.1 (h i)
  let Q (k i : ℕ) : Prop := N i ≤ k
  refine ⟨fun k => Nat.findGreatest (Q k) k, tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max j (N j))] with k hk
    exact Nat.le_findGreatest ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  · filter_upwards [eventually_ge_atTop (N 0)] with k hk
    exact hN _ k (Nat.findGreatest_spec (P := Q k) (Nat.zero_le k) hk)

/-- A smooth function may be replaced by one with compact support that has the same values and
gradients on `K`. -/
theorem exists_compactSupport {g : S.V → ℝ} (hg : ContDiff ℝ ∞ g) : ∃ g' : S.V → ℝ,
    ContDiff ℝ ∞ g' ∧ HasCompactSupport g' ∧ ∀ x ∈ S.body, g' x = g x ∧
      gradient g' x = gradient g x := by
  obtain ⟨R, hR0, hR⟩ := S.isCompact_body.isBounded.subset_ball_lt 0 (0 : S.V)
  let b : ContDiffBump (0 : S.V) := ⟨R, R + 1, hR0, lt_add_one R⟩
  refine ⟨fun x => b x * g x, b.contDiff.mul hg, b.hasCompactSupport.mul_right, fun x hx => ?_⟩
  have h : (fun x => b x * g x) =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hR hx)] with y hy
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  exact ⟨h.eq_of_nhds, by rw [gradient, gradient, h.fderiv_eq]⟩

/-- The energy is continuous with respect to the gradients. -/
theorem tendsto_form (C : S.V →L[ℝ] S.V) {G : S.V → S.V} (hG : MemLp G 2 (Body.vol S.body))
    {H : ℕ → S.V → S.V} (hH : ∀ i, MemLp (H i) 2 (Body.vol S.body))
    (h : Tendsto (fun i => ∫ x, ‖H i x - G x‖ ^ 2 ∂Body.vol S.body) atTop (𝓝 0)) :
    Tendsto (fun i => Body.form S.body C (H i) (H i)) atTop (𝓝 (Body.form S.body C G G)) := by
  have hCL {H : S.V → S.V} (hH : MemLp H 2 (Body.vol S.body)) :
      Body.form S.body C H H = ⟪C.compLp (hH.toLp H), hH.toLp H⟫ := by
    rw [L2.inner_def, Body.form]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_compLp (hH.toLp H), hH.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h1 : Tendsto (fun i => (hH i).toLp (H i)) atTop (𝓝 (hG.toLp G)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := h.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun i => ?_
    rw [← MemLp.toLp_sub]
    have h3 : 0 ≤ ‖((hH i).sub hG).toLp (H i - G)‖ := norm_nonneg (((hH i).sub hG).toLp (H i - G))
    refine Eq.trans ?_ (Real.sqrt_sq h3)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [((hH i).sub hG).coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]; rfl
  simp only [hCL hG, hCL (hH _)]
  exact Tendsto.inner (𝕜 := ℝ)
    (((ContinuousLinearMap.compLpL 2 (Body.vol S.body) C).continuous.tendsto _).comp h1) h1

/-- **Recovery sequences on the whole domain.** -/
theorem CellLimit.upper (h : CellLimit c C) (hd : Contract.SmoothDense S.body) :
    Contract.EnergyUpper S C := by
  intro u G hu
  have hε (i : ℕ) : (0 : ℝ) < 1 / (i + 1) := Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (i : ℕ) : ∃ g : S.V → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∫ x, (g x - u x) ^ 2 ∂Body.vol S.body < 1 / (i + 1) ∧
      ∫ x, ‖gradient g x - G x‖ ^ 2 ∂Body.vol S.body < 1 / (i + 1) := by
    obtain ⟨g, hg, hgu⟩ := hd u G hu _ (hε i)
    obtain ⟨g', h1, h2, h3⟩ := exists_compactSupport hg
    have h4 : ∫ x, (g' x - u x) ^ 2 ∂Body.vol S.body = ∫ x, (g x - u x) ^ 2 ∂Body.vol S.body :=
      integral_congr_ae ((Body.ae_mem_vol S.isCompact_body).mono fun x hx => by
        simp only [(h3 x hx).1])
    have h5 : ∫ x, ‖gradient g' x - G x‖ ^ 2 ∂Body.vol S.body =
        ∫ x, ‖gradient g x - G x‖ ^ 2 ∂Body.vol S.body :=
      integral_congr_ae ((Body.ae_mem_vol S.isCompact_body).mono fun x hx => by
        simp only [(h3 x hx).2])
    have h6 : 0 ≤ ∫ x, (g x - u x) ^ 2 ∂Body.vol S.body := integral_nonneg fun _ => sq_nonneg _
    have h7 : 0 ≤ ∫ x, ‖gradient g x - G x‖ ^ 2 ∂Body.vol S.body :=
      integral_nonneg fun _ => sq_nonneg _
    exact ⟨g', h1, h2, by rw [h4]; linarith, by rw [h5]; linarith⟩
  choose g hg hgc hgu hgG using hex
  have hgL (i) : MemLp (g i) 2 (Body.vol S.body) := Body.memLp_of_continuousOn S.isCompact_body
    (interior_nonempty S) (hg i).continuous.continuousOn 2
  have hG' (i) : MemLp (gradient (g i)) 2 (Body.vol S.body) := by
    have hcont := continuous_gradient ((hg i).of_le (by simp) : ContDiff ℝ 1 (g i))
    exact (memLp_norm_iff hcont.aestronglyMeasurable).1 (Body.memLp_of_continuousOn
      S.isCompact_body (interior_nonempty S) hcont.norm.continuousOn 2)
  have hE := tendsto_form C hu.memLp_grad hG' (squeeze_zero
    (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => (hgG i).le) hlim)
  -- the conditions at stage `i`
  let nsq (k : ℕ) (f : F.State k → ℝ) : ℝ := F.inner k f f
  let P (i k : ℕ) : Prop :=
    nsq k (fun z => g i (S.pos k z) - recovery c (g i) k z) < 1 / (i + 1) ∧
    |F.energy k (recovery c (g i) k) - Body.form S.body C (gradient (g i)) (gradient (g i))| <
      1 / (i + 1) ∧
    ∀ j ≤ i, nsq k (fun z => g j (S.pos k z) - g i (S.pos k z)) <
      ∫ x, (g j x - g i x) ^ 2 ∂Body.vol S.body + 1 / (i + 1)
  have hP (i) : ∀ᶠ k in atTop, P i k := by
    refine (((recovery_strong c ((hg i).of_le (by simp)) (hgc i)).eventually_lt_const (hε i)).and
      (((h.recovery_energy ((hg i).of_le (by simp)) (hgc i)).eventually
        (Metric.ball_mem_nhds _ (hε i))).mono fun k hk => ?_)).and ?_ |>.mono
      fun k hk => ⟨hk.1.1, hk.1.2, hk.2⟩
    · exact hk
    · have h1 : ∀ᶠ k in atTop, ∀ j ∈ range (i + 1),
          nsq k (fun z => g j (S.pos k z) - g i (S.pos k z)) <
            ∫ x, (g j x - g i x) ^ 2 ∂Body.vol S.body + 1 / (i + 1) :=
        (eventually_all_finset _).2 fun j _ =>
          (Compact.tendsto_nsq_restrict (measureLimit S)
            ((hg j).continuous.sub (hg i).continuous)).eventually_lt_const
              (lt_add_of_pos_right _ (hε i))
      exact h1.mono fun k hk j hj => hk j (mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨i, hi, hiP⟩ := exists_diagonal hP
  refine ⟨fun k => recovery c (g (i k)) k, ⟨hu.memLp, fun δ hδ => ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := (hlim.eventually_lt_const (show 0 < δ / 16 by positivity)).exists
    refine ⟨g j, (hg j).continuous, (hgu j).trans (by linarith), ?_⟩
    filter_upwards [hiP, hi.eventually_ge_atTop j,
      (hlim.comp hi).eventually_lt_const (show 0 < δ / 16 by positivity)] with k h1 h2 h3
    simp only [Function.comp_apply] at h3
    have h4 := Compact.nsq_sub_le F (k := k) (fun z => g j (S.pos k z))
      (fun z => g (i k) (S.pos k z)) (recovery c (g (i k)) k)
    have h5 : ∫ x, (g j x - g (i k) x) ^ 2 ∂Body.vol S.body ≤
        2 * ∫ x, (g j x - u x) ^ 2 ∂Body.vol S.body +
          2 * ∫ x, (g (i k) x - u x) ^ 2 ∂Body.vol S.body := by
      have i1 : Integrable (fun x => (g j x - u x) ^ 2) (Body.vol S.body) :=
        ((hgL j).sub hu.memLp).integrable_sq
      have i2 : Integrable (fun x => (g (i k) x - u x) ^ 2) (Body.vol S.body) :=
        ((hgL (i k)).sub hu.memLp).integrable_sq
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
        (i2.const_mul 2)]
      refine integral_mono ((hgL j).sub (hgL (i k))).integrable_sq
        ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
      change _ ≤ 2 * (g j x - u x) ^ 2 + 2 * (g (i k) x - u x) ^ 2
      nlinarith [sq_nonneg (g j x - u x + (g (i k) x - u x))]
    have h6 := h1.2.2 j h2
    have h7 := h1.1
    have h8 := hgu j
    have h9 := hgu (i k)
    simp only [nsq] at h6 h7
    change Compact.nsq F k _ < δ
    linarith
  · have h1 := hE.comp hi
    refine h1.congr_dist ?_
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (hlim.comp hi)
    filter_upwards [hiP] with k hk
    rw [dist_comm, Real.dist_eq]
    exact hk.2.1.le

end ReflectedFiber.Energy
