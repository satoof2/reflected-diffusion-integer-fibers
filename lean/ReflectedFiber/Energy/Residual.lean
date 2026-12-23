module

public import ReflectedFiber.Energy.Edges
public import ReflectedFiber.Cell.Finite
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Averages of the corrected increments

Let `q_e(v)` be the corrected increment `Cell.resid` of the covector `v` along the edge `e`.

* `tendsto_quad`: `p` times the average of `q_e(η) q_e(η')` tends to `∫ ⟪C η, η'⟫ dν` for continuous
  fields `η`, `η'`.
* `tendsto_mixed`: `p` times the average of `u q_e(Φ g)` tends to `∫ u tr (C Φ) dν`.
* `eventually_shift`: summation by parts. The corrected increments are conserved at every label, so
  for a field supported in the interior the weighted sums over initial and final points agree.

The only input about the matrix `C` is `CellLimit`, the convergence of the finite matrices.
-/

@[expose] public section

open Filter Finset MeasureTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Cell
open scoped RealInnerProductSpace

namespace ReflectedFiber.Energy

/-! ### Second order estimates for functions of compact support -/

section Taylor

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem exists_lipschitz {f : V → W} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖f y - f x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  exact ⟨K, K.2, fun x y => by simpa [dist_eq_norm] using hK.dist_le_mul y x⟩

theorem exists_taylor {f : V → W} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x h, ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ K * ‖h‖ ^ 2 := by
  obtain ⟨K, h0, hK⟩ := exists_lipschitz (hf.fderiv_right (m := 1) (by norm_num)) (hc.fderiv ℝ)
  refine ⟨K, h0, fun x h => ?_⟩
  have h1 := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
    (φ := fderiv ℝ f x) (C := K * ‖h‖) (x := x) (y := x + h)
    (fun y _ => (hf.differentiable (by norm_num)) y)
    (fun y hy => (hK x y).trans (by
      gcongr; rwa [Metric.mem_closedBall, dist_eq_norm] at hy))
    (Metric.mem_closedBall_self (norm_nonneg h)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  rw [add_sub_cancel_left] at h1
  linarith

end Taylor

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}

/-- An orthonormal basis of `V`. -/
noncomputable abbrev onb (S : ScalingLimit F) :
    OrthonormalBasis (Fin (Module.finrank ℝ S.V)) ℝ S.V := stdOrthonormalBasis ℝ S.V

/-- The trace of `C Φ`. For `Φ = ∇η` this is `div (C η)`. -/
noncomputable def traceC (C Φ : S.V →L[ℝ] S.V) : ℝ := ∑ i, ⟪C (Φ (onb S i)), onb S i⟫

theorem integrable_of_continuous {φ : S.V → ℝ} (hφ : Continuous φ) :
    Integrable φ (Body.vol S.body) :=
  memLp_one_iff_integrable.1
    (Body.memLp_of_continuousOn S.isCompact_body (interior_nonempty S) hφ.continuousOn 1)

/-- The sum of the norms of the projected moves bounds each of them. -/
noncomputable def moveNorm (S : ScalingLimit F) : ℝ := ∑ g ∈ D.moves, ‖dir S g‖

theorem moveNorm_nonneg (S : ScalingLimit F) : 0 ≤ moveNorm S := sum_nonneg fun _ _ => norm_nonneg _

theorem norm_dir_le (S : ScalingLimit F) {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    ‖dir S g‖ ≤ moveNorm S := single_le_sum (f := fun g => ‖dir S g‖) (fun _ _ => norm_nonneg _) hg

variable (c : Chart S)

/-! ### Corrected increments -/

/-- The corrected increment as a linear functional of the covector. -/
noncomputable def residL (k : ℕ) (g : Fin n → ℤ) (a : Fin c.e → ℤ) : S.V →ₗ[ℝ] ℝ where
  toFun v := resid c k v g a
  map_add' v w := by rw [Submodule.coe_add, resid_add]
  map_smul' r v := by rw [Submodule.coe_smul, resid_smul]; rfl

/-- The squared norm of the functional `residL`. -/
noncomputable def size (k : ℕ) (g : Fin n → ℤ) (a : Fin c.e → ℤ) : ℝ :=
  ∑ i, residL c k g a (onb S i) ^ 2

theorem size_nonneg (k : ℕ) (g : Fin n → ℤ) (a : Fin c.e → ℤ) : 0 ≤ size c k g a :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem linear_eq_sum (f : S.V →ₗ[ℝ] ℝ) (v : S.V) : f v = ∑ i, f (onb S i) * ⟪onb S i, v⟫ := by
  conv_lhs => rw [← (onb S).sum_repr v, map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul, smul_eq_mul, (onb S).repr_apply_apply, mul_comm]

theorem inner_expand (A : S.V →L[ℝ] S.V) (v w : S.V) :
    ⟪w, A v⟫ = ∑ i, ⟪w, A (onb S i)⟫ * ⟪onb S i, v⟫ :=
  linear_eq_sum ((innerSL ℝ w).toLinearMap ∘ₗ A.toLinearMap) v

theorem inner_expand_id (v w : S.V) : ⟪w, v⟫ = ∑ i, ⟪w, onb S i⟫ * ⟪onb S i, v⟫ :=
  inner_expand (.id ℝ S.V) v w

theorem linear_sq_le (f : S.V →ₗ[ℝ] ℝ) (v : S.V) :
    f v ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, f (onb S i) ^ 2 := by
  rw [linear_eq_sum, ← (onb S).sum_sq_inner_right v, mul_comm]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem residL_sq_le (k : ℕ) (g a) (v : S.V) : residL c k g a v ^ 2 ≤ ‖v‖ ^ 2 * size c k g a :=
  linear_sq_le _ v

theorem abs_residL_le (k : ℕ) (g a) {v : S.V} {r : ℝ} (hv : ‖v‖ ≤ r) :
    |residL c k g a v| ≤ r * (1 + size c k g a) := by
  have h0 := size_nonneg c k g a
  have hr := (norm_nonneg v).trans hv
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ ‖v‖ ^ 2 * size c k g a := residL_sq_le c k g a v
    _ ≤ r ^ 2 * (1 + size c k g a) ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

theorem prob_mul_labelAvg (k : ℕ) (v w : S.V) :
    D.prob * labelAvg c k (fun g a => residL c k g a v * residL c k g a w) =
      cellMatrix c k v w := by
  rw [cellMatrix, labelAvg, div_eq_inv_mul]; rfl

/-- One corrected increment may be replaced by the increment itself. -/
theorem prob_mul_labelAvg_dir (k : ℕ) (v w : S.V) :
    D.prob * labelAvg c k (fun g a => residL c k g a v * ⟪w, dir S g⟫) = cellMatrix c k v w := by
  have h := (isCorrector c k).sum_mul_residual (incr v) (incr w)
  rw [cellMatrix, labelAvg, div_eq_inv_mul]
  simp only [← inner_dir]
  exact congrArg (fun x => D.prob * ((#(c.labels k) : ℝ)⁻¹ * x)) h.symm

/-- The finite matrices converge to `C`. -/
def CellLimit (C : S.V →L[ℝ] S.V) : Prop :=
  ∀ v w : S.V, Tendsto (fun k => cellMatrix c k v w) atTop (𝓝 ⟪C v, w⟫)

/-- Convergence of the quadratic forms is sufficient. -/
theorem cellLimit_of_widthForm {C : S.V →L[ℝ] S.V} (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    (h : ∀ v, Tendsto (fun k => S.widthForm k v) atTop (𝓝 ⟪C v, v⟫)) : CellLimit c C := by
  intro v w
  have h1 := (((h (v + w)).sub (h v)).sub (h w)).div_const 2
  convert h1 using 2 with k
  · rw [← cellMatrix_self c, ← cellMatrix_self c, ← cellMatrix_self c, Submodule.coe_add,
      cellMatrix_add_left, cellMatrix_add_right, cellMatrix_add_right, cellMatrix_comm c k w v]
    ring
  · have h2 : ⟪C w, v⟫ = ⟪C v, w⟫ := (hs w v).trans (real_inner_comm _ _)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h2]
    ring

variable {c} {C : S.V →L[ℝ] S.V}

theorem CellLimit.exists_size_le (h : CellLimit c C) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ k in atTop, labelAvg c k (size c k) ≤ B := by
  have hp := D.prob_pos
  have h1 : Tendsto (fun k => labelAvg c k (size c k)) atTop
      (𝓝 (D.prob⁻¹ * ∑ i, ⟪C (onb S i), onb S i⟫)) := by
    refine ((tendsto_finsetSum univ fun i _ => h (onb S i) (onb S i)).const_mul _).congr fun k => ?_
    simp only [← prob_mul_labelAvg, ← mul_sum]
    rw [inv_mul_cancel_left₀ hp.ne']
    simp only [labelAvg, size, sq, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
  refine ⟨|D.prob⁻¹ * ∑ i, ⟪C (onb S i), onb S i⟫| + 1, by positivity, ?_⟩
  filter_upwards [h1.eventually_lt_const (lt_add_one _)] with k hk
  exact hk.le.trans (add_le_add (le_abs_self _) le_rfl)

theorem labelAvg_const_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    labelAvg c k (fun _ _ => r) ≤ D.s * r := by
  have hh : (0 : ℝ) < #(c.labels k) := Nat.cast_pos.2 (card_pos.2 (c.labels_nonempty k))
  rw [labelAvg, inv_mul_le_iff₀ hh]
  refine (sum_le_sum fun g _ => (?_ : _ ≤ (#(c.labels k) : ℝ) * r)).trans_eq ?_
  · rw [sum_const, nsmul_eq_mul]
    gcongr
    exact filter_subset _ _
  · rw [sum_const, nsmul_eq_mul, MoveData.s]; ring

theorem residL_mul_le (k : ℕ) (g a) (i j) :
    |residL c k g a (onb S i) * residL c k g a (onb S j)| ≤ size c k g a := by
  have h (i) : residL c k g a (onb S i) ^ 2 ≤ size c k g a :=
    single_le_sum (f := fun i => residL c k g a (onb S i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    nlinarith [h i, h j, sq_nonneg (residL c k g a (onb S i) + residL c k g a (onb S j)),
      sq_nonneg (residL c k g a (onb S i) - residL c k g a (onb S j))]

/-! ### Limits of the averages -/

theorem CellLimit.tendsto_quad (h : CellLimit c C) {η η' : S.V → S.V} (hη : Continuous η)
    (hη' : Continuous η') :
    Tendsto (fun k => D.prob * edgeAvg F k fun e => residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.1)) *
      residL c k e.1 (c.lab k e.2.1) (η' (xi S k e.2.1))) atTop
      (𝓝 (∫ x, ⟪C (η x), η' x⟫ ∂Body.vol S.body)) := by
  obtain ⟨B, -, hB⟩ := h.exists_size_le
  have hp := D.prob_pos
  let φ (i j) (x : S.V) : ℝ := ⟪onb S i, η x⟫ * ⟪onb S j, η' x⟫
  have hφ (i j) : Continuous (φ i j) := by fun_prop
  have h1 (i j) := tendsto_edgeAvg c (hφ i j)
    (t := fun k g a => residL c k g a (onb S i) * residL c k g a (onb S j)) (B := B)
    (τ := D.prob⁻¹ * ⟪C (onb S i), onb S j⟫)
    (hB.mono fun k hk => (labelAvg_mono c fun g _ a => residL_mul_le k g a i j).trans hk)
    (((h (onb S i) (onb S j)).const_mul D.prob⁻¹).congr fun k => by
      rw [← prob_mul_labelAvg, inv_mul_cancel_left₀ hp.ne'])
  have h2 := (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => h1 i j).const_mul
    D.prob
  refine (h2.congr fun k => ?_).trans_eq ?_
  · congr 1
    simp only [← edgeAvg_sum]
    refine edgeAvg_congr fun e _ => ?_
    rw [linear_eq_sum _ (η _), linear_eq_sum _ (η' _), sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [φ]; ring
  · congr 1
    have h3 (x : S.V) : ⟪C (η x), η' x⟫ = ∑ i, ∑ j, ⟪C (onb S i), onb S j⟫ * φ i j x := by
      rw [real_inner_comm, inner_expand]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_comm, inner_expand_id, sum_mul]
      exact sum_congr rfl fun j _ => by simp only [φ]; ring
    simp only [h3]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_of_continuous (hφ i j)).const_mul _, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_of_continuous (hφ i j)).const_mul _, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, mul_assoc, mul_inv_cancel_left₀ hp.ne']

theorem CellLimit.tendsto_mixed (h : CellLimit c C) {u : S.V → ℝ} (hu : Continuous u)
    {Φ : S.V → S.V →L[ℝ] S.V} (hΦ : Continuous Φ) :
    Tendsto (fun k => D.prob * edgeAvg F k fun e => u (xi S k e.2.1) *
      residL c k e.1 (c.lab k e.2.1) (Φ (xi S k e.2.1) (dir S e.1))) atTop
      (𝓝 (∫ x, u x * traceC C (Φ x) ∂Body.vol S.body)) := by
  obtain ⟨B, -, hB⟩ := h.exists_size_le
  have hp := D.prob_pos
  let φ (i l) (x : S.V) : ℝ := u x * ⟪onb S i, Φ x (onb S l)⟫
  have hφ (i l) : Continuous (φ i l) := by fun_prop
  have h0 (k g) (hg : g ∈ D.moves) (a) (i l) :
      |residL c k g a (onb S i) * ⟪onb S l, dir S g⟫| ≤ size c k g a + moveNorm S ^ 2 := by
    have h1 : |⟪onb S l, dir S g⟫| ≤ moveNorm S := (abs_real_inner_le_norm _ _).trans (by
      rw [(onb S).orthonormal.1 l, one_mul]; exact norm_dir_le S hg)
    have h2 := residL_mul_le (c := c) k g a i i
    rw [abs_mul]
    rw [abs_mul] at h2
    nlinarith [abs_nonneg ⟪onb S l, dir S g⟫, abs_nonneg (residL c k g a (onb S i)),
      sq_nonneg (|residL c k g a (onb S i)| - |⟪onb S l, dir S g⟫|), moveNorm_nonneg S]
  have h1 (i l) := tendsto_edgeAvg c (hφ i l)
    (t := fun k g a => residL c k g a (onb S i) * ⟪onb S l, dir S g⟫)
    (B := B + D.s * moveNorm S ^ 2) (τ := D.prob⁻¹ * ⟪C (onb S i), onb S l⟫)
    (hB.mono fun k hk => by
      refine (labelAvg_mono c (t' := fun g a => size c k g a + moveNorm S ^ 2)
        fun g hg a => h0 k g hg a i l).trans ?_
      rw [labelAvg_add]
      exact add_le_add hk (labelAvg_const_le k (sq_nonneg _)))
    (((h (onb S i) (onb S l)).const_mul D.prob⁻¹).congr fun k => by
      rw [← prob_mul_labelAvg_dir, inv_mul_cancel_left₀ hp.ne'])
  have h2 := (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun l _ => h1 i l).const_mul
    D.prob
  refine (h2.congr fun k => ?_).trans_eq ?_
  · congr 1
    simp only [← edgeAvg_sum]
    refine edgeAvg_congr fun e _ => ?_
    rw [linear_eq_sum _ (Φ _ _), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h3 : ⟪onb S i, Φ (xi S k e.2.1) (dir S e.1)⟫ =
        ∑ l, ⟪onb S l, dir S e.1⟫ * ⟪onb S i, Φ (xi S k e.2.1) (onb S l)⟫ := by
      rw [inner_expand]
      exact sum_congr rfl fun l _ => mul_comm _ _
    rw [h3, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ => by simp only [φ]; ring
  · congr 1
    have h3 (x : S.V) : u x * traceC C (Φ x) =
        ∑ i, ∑ l, ⟪C (onb S i), onb S l⟫ * φ i l x := by
      rw [traceC, sum_comm, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [real_inner_comm, inner_expand, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (C (onb S i))]
      simp only [φ]; ring
    simp only [h3]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      (integrable_of_continuous (hφ i l)).const_mul _, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun l _ => (integrable_of_continuous (hφ i l)).const_mul _, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, mul_assoc, mul_inv_cancel_left₀ hp.ne']

/-- Corrected increments of small covectors are small on average. -/
theorem CellLimit.exists_avg_le (h : CellLimit c C) : ∃ B, 0 ≤ B ∧ ∀ᶠ k in atTop,
    edgeAvg F k (fun e => 1 + size c k e.1 (c.lab k e.2.1)) ≤ B := by
  obtain ⟨B, hB0, hB⟩ := h.exists_size_le
  refine ⟨D.s + 2 * B, by positivity, ?_⟩
  filter_upwards [hB, eventually_edgeAvg_le c] with k h1 h2
  rw [edgeAvg_add]
  have h3 := edgeAvg_start_le (F := F) (k := k) (ψ := fun _ => 1) fun _ => zero_le_one
  have h4 : (F.card k : ℝ)⁻¹ * ∑ _z : F.State k, (1 : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (F.card_pos k).ne')
  rw [h4, mul_one] at h3
  have h5 := h2 (size c k) (size_nonneg c k)
  linarith

/-! ### Summation by parts -/

variable (c)

theorem sum_edges_end {k : ℕ} (Q : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ) (ψ : F.State k → ℝ)
    (h : ∀ w, ψ w ≠ 0 → ∀ g ∈ D.moves,
      c.lab k w - sigma c g ∈ c.labels k → w.1 - g ∈ D.fiber (F.rhs k)) :
    ∑ e ∈ edges F k, Q e.1 (c.lab k e.2.1) * ψ e.2.2 =
      ∑ g ∈ D.moves, ∑ a ∈ c.labels k with a + sigma c g ∈ c.labels k,
        Q g a * ∑ w : F.State k with c.lab k w = a + sigma c g, ψ w := by
  classical
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij_ne_zero (fun e _ _ => ⟨⟨e.1, c.lab k e.2.1⟩, e.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨g, z, w⟩ he _
    obtain ⟨hg, hw⟩ := mem_edges.1 he
    have hl := lab_add c (z := z) (w := w) hg (by rw [hw, add_sub_cancel_left])
    exact mem_sigma.2 ⟨mem_sigma.2 ⟨hg, mem_filter.2 ⟨lab_mem c k z, hl ▸ lab_mem c k w⟩⟩,
      mem_filter.2 ⟨mem_univ _, hl⟩⟩
  · rintro ⟨g, z, w⟩ he _ ⟨g', z', w'⟩ he' _ heq
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨⟨rfl, -⟩, rfl⟩ := heq
    have : z = z' := Subtype.ext
      (add_right_cancel ((mem_edges.1 he).2.symm.trans (mem_edges.1 he').2))
    rw [this]
  · rintro ⟨⟨g, a⟩, w⟩ hp hne
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨hg, ha, -⟩, hw⟩ := hp
    have h1 := h w (right_ne_zero_of_mul hne) g hg (by rw [hw, add_sub_cancel_right]; exact ha)
    have h2 := lab_add c (z := ⟨_, h1⟩) (w := w) hg (sub_sub_cancel _ _)
    rw [hw] at h2
    have h3 : c.lab k ⟨_, h1⟩ = a := (add_right_cancel h2).symm
    exact ⟨(g, ⟨_, h1⟩, w), mem_edges.2 ⟨hg, (sub_add_cancel _ _).symm⟩, by rwa [h3], by rw [h3]⟩
  · rintro ⟨g, z, w⟩ _ _
    rfl

theorem sum_edges_start {k : ℕ} (Q : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ) (ψ : F.State k → ℝ)
    (h : ∀ w, ψ w ≠ 0 → ∀ g ∈ D.moves,
      c.lab k w + sigma c g ∈ c.labels k → w.1 + g ∈ D.fiber (F.rhs k)) :
    ∑ e ∈ edges F k, Q e.1 (c.lab k e.2.1) * ψ e.2.1 =
      ∑ g ∈ D.moves, ∑ a ∈ c.labels k with a + sigma c g ∈ c.labels k,
        Q g a * ∑ w : F.State k with c.lab k w = a, ψ w := by
  classical
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij_ne_zero (fun e _ _ => ⟨⟨e.1, c.lab k e.2.1⟩, e.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨g, z, w⟩ he _
    obtain ⟨hg, hw⟩ := mem_edges.1 he
    have hl := lab_add c (z := z) (w := w) hg (by rw [hw, add_sub_cancel_left])
    exact mem_sigma.2 ⟨mem_sigma.2 ⟨hg, mem_filter.2 ⟨lab_mem c k z, hl ▸ lab_mem c k w⟩⟩,
      mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · rintro ⟨g, z, w⟩ he _ ⟨g', z', w'⟩ he' _ heq
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨⟨rfl, -⟩, rfl⟩ := heq
    have : w = w' := Subtype.ext ((mem_edges.1 he).2.trans (mem_edges.1 he').2.symm)
    rw [this]
  · rintro ⟨⟨g, a⟩, z⟩ hp hne
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨hg, -, ha⟩, rfl⟩ := hp
    have h1 := h z (right_ne_zero_of_mul hne) g hg ha
    exact ⟨(g, z, ⟨_, h1⟩), mem_edges.2 ⟨hg, rfl⟩, hne, rfl⟩
  · rintro ⟨g, z, w⟩ _ _
    rfl

/-- **Summation by parts.** For a field supported in the interior, the terms without a difference
of the field cancel, for every function on the fiber. -/
theorem eventually_shift {η : S.V → S.V} (hc : HasCompactSupport η)
    (hK : tsupport η ⊆ interior S.body) : ∀ᶠ k in atTop, ∀ f : F.State k → ℝ,
    edgeAvg F k (fun e => f e.2.2 * residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.2))) =
      edgeAvg F k fun e => f e.2.1 * residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.1)) := by
  classical
  filter_upwards [eventually_complete c hc hK] with k hk f
  have key (i) : ∑ e ∈ edges F k, residL c k e.1 (c.lab k e.2.1) (onb S i) *
        (f e.2.2 * ⟪onb S i, η (xi S k e.2.2)⟫) =
      ∑ e ∈ edges F k, residL c k e.1 (c.lab k e.2.1) (onb S i) *
        (f e.2.1 * ⟪onb S i, η (xi S k e.2.1)⟫) := by
    let ψ (z : F.State k) : ℝ := f z * ⟪onb S i, η (xi S k z)⟫
    have hψ (z) (hz : ψ z ≠ 0) : xi S k z ∈ tsupport η := by
      refine subset_tsupport _ fun h0 => hz ?_
      simp only [ψ, h0, inner_zero_right, mul_zero]
    have h1 := sum_edges_end c (fun g a => residL c k g a (onb S i)) ψ
      fun w hw g hg => (hk w (hψ w hw) g hg).2
    have h2 := sum_edges_start c (fun g a => residL c k g a (onb S i)) ψ
      fun w hw g hg => (hk w (hψ w hw) g hg).1
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [← sub_eq_zero, ← (isCorrector c k).conserved (incr (onb S i))
      fun a => ∑ w : F.State k with c.lab k w = a, ψ w]
    simp only [← sum_sub_distrib, ← mul_sub]
    rfl
  simp only [edgeAvg]
  congr 1
  have e (x : S.V) (r : ℝ) (g a) : r * residL c k g a (η x) =
      ∑ i, residL c k g a (onb S i) * (r * ⟪onb S i, η x⟫) := by
    rw [linear_eq_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [sum_comm, sum_comm (s := edges F k)]
  exact sum_congr rfl fun i _ => key i

end ReflectedFiber.Energy
