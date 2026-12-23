import ReflectedFiber.Applications.TransferModels.Mixing
import ReflectedFiber.Applications.TransferModels.Sites
import ReflectedFiber.Applications.NetworkWidth.CycleWalk

/-!
# A nonorthogonal chart

Chapter 48 (`paper/special.tex`, "A nonorthogonal chart"). Three parallel routes with flows
`(x₁, x₂, x₃)` of fixed total and the three pairwise transfers, in the coordinates `(x₁, x₂)`.

For a linear chart `e : V ≃ W` the coefficient, the metric and the conormal transform as follows.

* `chartOp e C = e C eᵀ` is the coefficient in the chart. This is the metric condition used by
  `mixTime_chart` and `Neumann.isHeatKernel_comp_chart`.
* `chartOp_smul_iff`: `C = c I` in `V` if and only if `T G w = c w`, where `G` is the Gram matrix of
  the chart, `⟪G w, w'⟫ = ⟪e⁻¹ w, e⁻¹ w'⟫`.
* `chart_conormal`: if `ν` is the covector of a face in the chart, the push `C eᵀ ν` in `V` is
  represented by `T ν`. The Euclidean normal `ν` of the drawn body is not the direction of the push
  unless `T ν` is parallel to `ν`.

For the three routes `T = (1/12) (2 -1; -1 2)`, `G = (2 1; 1 2)` and `T G = I / 4`.
-/

set_option linter.unusedSimpArgs false

noncomputable section

open Finset Filter Set Topology Matrix
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels.Chart

section General

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The coefficient `T = e C eᵀ` in the chart `e`. -/
def chartOp (e : V ≃L[ℝ] W) (C : V →L[ℝ] V) : W →L[ℝ] W :=
  (e : V →L[ℝ] W).comp (C.comp (e : V →L[ℝ] W).adjoint)

/-- The Gram operator of the chart, `G = (e⁻¹)ᵀ e⁻¹`. -/
def gram (e : V ≃L[ℝ] W) : W →L[ℝ] W :=
  ((e.symm : W →L[ℝ] V).adjoint).comp (e.symm : W →L[ℝ] V)

theorem chartOp_apply (e : V ≃L[ℝ] W) (C : V →L[ℝ] V) (w : W) :
    chartOp e C w = e (C ((e : V →L[ℝ] W).adjoint w)) := rfl

theorem inner_gram (e : V ≃L[ℝ] W) (w w' : W) : ⟪gram e w, w'⟫ = ⟪e.symm w, e.symm w'⟫ :=
  ContinuousLinearMap.adjoint_inner_left (e.symm : W →L[ℝ] V) w' (e.symm w)

theorem adjoint_adjoint_symm (e : V ≃L[ℝ] W) (v : V) :
    (e : V →L[ℝ] W).adjoint ((e.symm : W →L[ℝ] V).adjoint v) = v := by
  refine ext_inner_right ℝ fun v' => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp

/-- `T G = e C e⁻¹`. -/
theorem chartOp_gram (e : V ≃L[ℝ] W) (C : V →L[ℝ] V) (w : W) :
    chartOp e C (gram e w) = e (C (e.symm w)) := by
  rw [chartOp_apply]
  exact congrArg (fun v => e (C v)) (adjoint_adjoint_symm e (e.symm w))

/-- **The metric condition.** The coefficient is `c I` for the intrinsic metric exactly when
`T G = c I`. -/
theorem chartOp_smul_iff (e : V ≃L[ℝ] W) (C : V →L[ℝ] V) (c : ℝ) :
    (∀ w, chartOp e C (gram e w) = c • w) ↔ ∀ v, C v = c • v := by
  constructor
  · intro h v
    have := h (e v)
    rw [chartOp_gram, e.symm_apply_apply, ← map_smul] at this
    exact e.injective this
  · intro h w
    rw [chartOp_gram, h, map_smul, e.apply_symm_apply]

/-- **The push in the chart.** The functional `w ↦ ⟪ν, w⟫` of the chart is `v ↦ ⟪eᵀ ν, v⟫` in `V`,
and the chart maps its conormal `C eᵀ ν` to `T ν`. -/
theorem chart_conormal (e : V ≃L[ℝ] W) (C : V →L[ℝ] V) (ν : W) :
    (∀ v, ⟪ν, e v⟫ = ⟪(e : V →L[ℝ] W).adjoint ν, v⟫) ∧
      e (C ((e : V →L[ℝ] W).adjoint ν)) = chartOp e C ν :=
  ⟨fun v => (ContinuousLinearMap.adjoint_inner_left (e : V →L[ℝ] W) v ν).symm, rfl⟩

end General

/-! ### Three parallel routes -/

open FiberMix FiberMix.Network NetworkWidth Sites

/-- Three arcs from the source `0` to the sink `1`. -/
def threeNet : Network (Fin 2) (Fin 3) where
  tail _ := 0
  head _ := 1
  tail_ne_head _ := by decide

/-- The cycles of three parallel routes are the pairwise transfers. -/
theorem threeNet_cycles (g : Fin 3 → ℤ) :
    g ∈ threeNet.cycleVecs ↔ ∃ i j, i ≠ j ∧ g = transfer i j := by
  constructor
  · intro hg
    have h0 := congrFun (threeNet.cycleVecs_div hg) 0
    have h1 := threeNet.cycleVecs_ne_zero hg
    obtain ⟨c, rfl⟩ := threeNet.mem_cycleVecs.1 hg
    replace h0 : c.vec (0 : Fin 3) + c.vec (1 : Fin 3) + c.vec (2 : Fin 3) = 0 := by
      simpa [Network.div, inc, threeNet, Fin.sum_univ_three] using h0
    have hext : ∀ i j : Fin 3, (∀ k, c.vec k = transfer i j k) → c.vec = transfer i j :=
      fun i j h => funext h
    have key : c.vec 0 ≠ 0 ∨ c.vec 1 ≠ 0 ∨ c.vec 2 ≠ 0 := by
      by_contra! h
      exact h1 (funext fun k => by fin_cases k <;> simp [h])
    have v0 : c.vec (0 : Fin 3) = 0 ∨ c.vec (0 : Fin 3) = 1 ∨ c.vec (0 : Fin 3) = -1 := c.vec_mem 0
    have v1 : c.vec (1 : Fin 3) = 0 ∨ c.vec (1 : Fin 3) = 1 ∨ c.vec (1 : Fin 3) = -1 := c.vec_mem 1
    have v2 : c.vec (2 : Fin 3) = 0 ∨ c.vec (2 : Fin 3) = 1 ∨ c.vec (2 : Fin 3) = -1 := c.vec_mem 2
    rcases v0 with a | a | a <;> rcases v1 with b | b | b <;> rcases v2 with d | d | d <;>
      first
        | (exfalso; rw [a, b, d] at h0; revert h0; decide)
        | (exfalso; rw [a, b, d] at key; revert key; decide)
        | (refine ⟨0, 1, by decide, hext _ _ fun k => ?_⟩; fin_cases k <;> simp [a, b, d, transfer_apply]; done)
        | (refine ⟨1, 0, by decide, hext _ _ fun k => ?_⟩; fin_cases k <;> simp [a, b, d, transfer_apply]; done)
        | (refine ⟨0, 2, by decide, hext _ _ fun k => ?_⟩; fin_cases k <;> simp [a, b, d, transfer_apply]; done)
        | (refine ⟨2, 0, by decide, hext _ _ fun k => ?_⟩; fin_cases k <;> simp [a, b, d, transfer_apply]; done)
        | (refine ⟨1, 2, by decide, hext _ _ fun k => ?_⟩; fin_cases k <;> simp [a, b, d, transfer_apply]; done)
        | (refine ⟨2, 1, by decide, hext _ _ fun k => ?_⟩; fin_cases k <;> simp [a, b, d, transfer_apply])
  · rintro ⟨i, j, hij, rfl⟩
    exact parallel_mem_cycleVecs threeNet hij rfl rfl

/-- The complete graph on three sites. -/
theorem three_connected : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top

/-- The transfer walk between three routes. -/
abbrev threeFamily : FiberFamily (siteData ⊤ three_connected (by norm_num : 2 ≤ 3)) :=
  family ⊤ three_connected (by norm_num)

section Three

variable {S : ScalingLimit threeFamily} {C : S.V →L[ℝ] S.V}
  (h : IsLimit ⊤ three_connected (by norm_num : 2 ≤ 3) S C)

/-- The coefficient `(1/12) (2 -1; -1 2)` of the paper. -/
def matT : Matrix (Fin 2) (Fin 2) ℝ := (1 / 12 : ℝ) • !![2, -1; -1, 2]

/-- The Gram matrix `(2 1; 1 2)` of the paper. -/
def matG : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- The coordinates `(x₁, x₂)`. -/
def coords : S.V ≃L[ℝ] E 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 ![(v : E 3) 0, (v : E 3) 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp
      invFun := fun w => ⟨WithLp.toLp 2 ![w 0, w 1, -(w 0 + w 1)], (h.mem_V _).2 (by
        simp [Fin.sum_univ_three])⟩
      left_inv := fun v => Subtype.ext (PiLp.ext fun i => by
        have := (h.mem_V _).1 v.2
        rw [Fin.sum_univ_three] at this
        fin_cases i
        · simp
        · simp
        · simp; linarith)
      right_inv := fun w => by ext i; fin_cases i <;> simp }

theorem coords_apply (v : S.V) : coords h v = WithLp.toLp 2 ![(v : E 3) 0, (v : E 3) 1] := rfl

theorem coords_symm (w : E 2) :
    ((coords h).symm w : E 3) = WithLp.toLp 2 ![w 0, w 1, -(w 0 + w 1)] := rfl

include h in
/-- The coefficient of the complete three-site model is `1 / 4`. -/
theorem three_scalar (v : S.V) : C v = (1 / 4 : ℝ) • v := by
  rw [complete_apply three_connected (by norm_num) h v]
  norm_num

/-- **The Gram matrix** of the coordinates is `(2 1; 1 2)`. -/
theorem gram_three (w : E 2) :
    (gram (coords h) w).ofLp = matG *ᵥ w.ofLp := by
  have key (i : Fin 2) : (gram (coords h) w).ofLp i =
      ⟪gram (coords h) w, EuclideanSpace.single i (1 : ℝ)⟫ := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  funext i
  rw [key, inner_gram, Submodule.coe_inner, coords_symm, coords_symm, PiLp.inner_apply,
    Fin.sum_univ_three]
  fin_cases i <;> simp [matT, matG, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **The coefficient in the chart** is `(1/12) (2 -1; -1 2)`. -/
theorem chartOp_three (w : E 2) :
    (chartOp (coords h) C w).ofLp = matT *ᵥ w.ofLp := by
  -- `w = G w'` with `w' = G⁻¹ w`
  let w' : E 2 := WithLp.toLp 2 ![(2 * w 0 - w 1) / 3, (2 * w 1 - w 0) / 3]
  have hw : gram (coords h) w' = w := by
    refine PiLp.ext fun i => ?_
    rw [gram_three]
    fin_cases i <;> simp [w', matT, matG, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h1 := (chartOp_smul_iff (coords h) C (1 / 4)).2 (three_scalar h) w'
  rw [hw] at h1
  rw [h1]
  funext i
  fin_cases i <;> simp [w', matT, matG, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- "Multiplying `T` by this Gram matrix gives `I / 4`." -/
theorem coefficient_mul_gram :
    matT * matG = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matT, matG, Matrix.mul_apply, Fin.sum_univ_two]

/-- `T` is the sum of the outer products of `(1,0)`, `(0,1)`, `(1,-1)` with weight `p = 1 / 12`. -/
theorem coefficient_eq_sum : matT =
    (1 / 12 : ℝ) • (vecMulVec ![1, 0] ![1, 0] + vecMulVec ![0, 1] ![0, 1] +
      vecMulVec ![1, -1] ![1, -1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matT, vecMulVec_apply]

/-- **The push at the face `x₁ = 0`** changes the second coordinate in ratio `-1/2` to the first.
The Euclidean normal of the drawn triangle is `(1, 0)`, which would give the ratio `0`. -/
theorem push_three :
    0 < chartOp (coords h) C (EuclideanSpace.single 0 1) 0 ∧
      chartOp (coords h) C (EuclideanSpace.single 0 1) 1 =
        -(1 / 2) * chartOp (coords h) C (EuclideanSpace.single 0 1) 0 := by
  rw [chartOp_three]
  constructor <;> simp [matT, Matrix.mulVec, dotProduct]; norm_num

/-- The coefficient in the chart is not a multiple of the identity: a Euclidean normal reflection in
the drawn triangle solves a different problem. -/
theorem chartOp_three_not_scalar : ¬∃ c : ℝ, ∀ w, chartOp (coords h) C w = c • w := by
  rintro ⟨c, hc⟩
  have h1 := (push_three h)
  rw [hc] at h1
  simp at h1
  linarith

/-- The body in the coordinates `(x₁, x₂)`, translated by the barycenter. -/
def drawnTriangle : Set (E 2) :=
  {w | 0 ≤ 1 / 3 + w 0 ∧ 0 ≤ 1 / 3 + w 1 ∧ (1 / 3 + w 0) + (1 / 3 + w 1) ≤ 1}

theorem coords_body (v : S.V) : v ∈ S.body ↔ coords h v ∈ drawnTriangle := by
  have hs := (h.mem_V _).1 v.2
  change (v : E 3) ∈ S.K ↔ _
  rw [h.body]
  simp only [Set.mem_ofPred_eq, drawnTriangle, coords_apply, Fin.forall_fin_succ, hs, and_true]
  rw [Fin.sum_univ_three] at hs
  simp
  intro _ _
  constructor <;> intro _ <;> linarith

/-- **Heat flow in the drawn triangle.** The limiting heat kernel of the three-route walk, written in
the coordinates `(x₁, x₂)`, is the heat kernel of `div (T ∇)` on the drawn triangle with conormal
reflection for `T`. -/
theorem heatKernel_three {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q) :
    Body.IsHeatKernel drawnTriangle (chartOp (coords h) C)
      (fun t x y => q t ((coords h).symm x) ((coords h).symm y)) := by
  have h1 := Neumann.isHeatKernel_comp_chart (K := S.body) (C := C) (C' := chartOp (coords h) C)
    (coords h).symm 0 (fun v => by
      have := adjoint_adjoint_symm (coords h) v
      rw [chartOp_apply]
      change C v = (coords h).symm (coords h (C (((coords h : S.V →L[ℝ] E 2).adjoint
        (((coords h).symm : E 2 →L[ℝ] S.V).adjoint v)))))
      rw [this, ContinuousLinearEquiv.symm_apply_apply]) hq
  have h2 : Neumann.chart (coords h).symm 0 ⁻¹' S.body = drawnTriangle := by
    ext w
    rw [Set.mem_preimage, Neumann.chart_apply, zero_add, coords_body h,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [h2] at h1
  simpa using h1

end Three

end ReflectedFiber.TransferModels.Chart
