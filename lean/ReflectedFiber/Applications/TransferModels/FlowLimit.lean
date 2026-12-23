import ReflectedFiber.Applications.NetworkWidth
import ReflectedFiber.Applications.TransferModels.Flows

/-!
# The operator of a network flow

Chapter 48 (`paper/special.tex`, "Network constraints").

* `cycleOp N`: the operator `p ∑_c c cᵀ` on the circulation space, in the arc coordinates. The sum
  is over the simple cycles up to orientation and `p` is the probability of one signed cycle.
* `exists_limit`: under `StrictLimit` the lifted walk satisfies Theorems A and B, and its matrix `C`
  satisfies `C = Φ T Φᵀ` with `T = cycleOp N` and `Φ z = (z, -z)`. Equivalently `T` is the image of
  `C` under the projection of the lift to the arc coordinates (`Limit.projection`).
* `tendsto_mixTime`: `T_L(ε) / L²` converges to the mixing time of `div (T ∇)` on the body of real
  flows.
* `arcVariance_eq_zero_iff`, `bridge_variance`: the variance of an arc vanishes if and only if the arc
  lies on no cycle. This is the case for a bridge, whatever its capacity.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels.Flows

open FiberMix FiberMix.Network NetworkWidth ReflectedFiber.Columns ReflectedFiber.Consequences

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### The sum of the cycle outer products -/

/-- **The operator `p ∑_c c cᵀ`**, with `p = 1 / (2 |cycleVecs|)`. The set `cycleVecs` contains both
orientations of every cycle, hence the additional factor `1 / 2`. -/
def cycleOp (N : Network V E) : circ N →L[ℝ] circ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ⟨(1 / (4 * (N.cycleVecs.card : ℝ))) •
        ∑ g ∈ N.cycleVecs, ⟪(z : EuclideanSpace ℝ E), vec g⟫ • vec g,
        (circ N).smul_mem _ ((circ N).sum_mem fun _ hg => (circ N).smul_mem _ (cycle_mem_circ hg))⟩
      map_add' := fun z w => Subtype.ext (by
        simp [inner_add_left, add_smul, sum_add_distrib])
      map_smul' := fun a z => Subtype.ext (by
        simp only [Submodule.coe_smul, real_inner_smul_left, mul_smul, ← smul_sum, RingHom.id_apply]
        rw [smul_comm]) }

variable {N : Network V E}

theorem cycleOp_apply (z : circ N) : (cycleOp N z : EuclideanSpace ℝ E) =
    (1 / (4 * (N.cycleVecs.card : ℝ))) •
      ∑ g ∈ N.cycleVecs, ⟪(z : EuclideanSpace ℝ E), vec g⟫ • vec g := rfl

theorem inner_cycleOp (z w : circ N) : ⟪cycleOp N z, w⟫ = 1 / (4 * (N.cycleVecs.card : ℝ)) *
    ∑ g ∈ N.cycleVecs, ⟪(z : EuclideanSpace ℝ E), vec g⟫ * ⟪(w : EuclideanSpace ℝ E), vec g⟫ := by
  rw [Submodule.coe_inner, cycleOp_apply, real_inner_smul_left, sum_inner]
  refine congrArg _ (sum_congr rfl fun g _ => ?_)
  rw [real_inner_smul_left, real_inner_comm (vec g) (w : EuclideanSpace ℝ E)]

/-- A circulation orthogonal to every cycle vanishes. -/
theorem eq_zero_of_orthogonal {z : circ N}
    (h : ∀ g ∈ N.cycleVecs, ⟪(z : EuclideanSpace ℝ E), vec g⟫ = 0) : z = 0 := by
  have h1 : ∀ y ∈ Submodule.span ℝ (vec '' (N.cycleVecs : Set (E → ℤ))),
      ⟪(z : EuclideanSpace ℝ E), y⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      exact h g hg
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact Subtype.ext (inner_self_eq_zero.1 (h1 _ (circ_le_span z.2)))

theorem isPosDef_cycleOp (hne : N.cycleVecs.Nonempty) : Body.IsPosDef (cycleOp N) where
  symm z w := by
    rw [real_inner_comm (cycleOp N w), inner_cycleOp, inner_cycleOp]
    exact congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)
  pos z hz := by
    have hc : (0 : ℝ) < N.cycleVecs.card := by exact_mod_cast hne.card_pos
    rw [inner_cycleOp]
    refine mul_pos (by positivity) (lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) ?_)
    intro h0
    refine hz (eq_zero_of_orthogonal fun g hg => ?_)
    exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h0.symm g hg)

/-! ### Bridges -/

/-- The coefficient of the arc `e`: `p ∑_c c_e²`. Half the variance per unit time of the flow through
`e`, away from the boundary. -/
def arcVariance (N : Network V E) (e : E) : ℝ :=
  1 / (4 * (N.cycleVecs.card : ℝ)) * ∑ g ∈ N.cycleVecs, (g e : ℝ) ^ 2

theorem arcVariance_eq_zero_iff (hne : N.cycleVecs.Nonempty) (e : E) :
    arcVariance N e = 0 ↔ ¬OnCycle N e := by
  have hc : (0 : ℝ) < N.cycleVecs.card := by exact_mod_cast hne.card_pos
  rw [arcVariance, mul_eq_zero, or_iff_right (by positivity),
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, OnCycle]
  push Not
  exact forall₂_congr fun g _ => by rw [sq_eq_zero_iff, Int.cast_eq_zero]

/-- An arc which is the only one crossing some cut lies on no cycle. -/
theorem not_onCycle_bridge {S : Finset V} {e : E} (h : N.outArcs S ∪ N.inArcs S = {e}) :
    ¬OnCycle N e := fun ⟨_, hg, h1⟩ => h1 (cycle_bridge N h hg)

/-- **A bridge contributes no variance.** The coefficient of the bridge is zero, the operator has no
component along it, and the real flow through it is constant on the body. -/
theorem bridge_variance (hne : N.cycleVecs.Nonempty) {S : Finset V} {e : E}
    (h : N.outArcs S ∪ N.inArcs S = {e}) :
    arcVariance N e = 0 ∧ (∀ z : circ N, (cycleOp N z : EuclideanSpace ℝ E) e = 0) ∧
      ∀ z : circ N, (z : EuclideanSpace ℝ E) e = 0 :=
  have he := not_onCycle_bridge h
  ⟨(arcVariance_eq_zero_iff hne e).2 he, fun z => circulation_eq_zero he (cycleOp N z).2,
    fun z => circulation_eq_zero he z.2⟩

/-! ### The chart -/

/-- The body of real flows, translated by the point `x`. -/
def flowBody (N : Network V E) (l u x : E → ℝ) : Set (circ N) :=
  {z | ∀ e, l e ≤ x e + (z : EuclideanSpace ℝ E) e ∧ x e + (z : EuclideanSpace ℝ E) e ≤ u e}

theorem pair_injective {y s y' s' : E → ℝ} (h : pair y s = pair y' s') : y = y' ∧ s = s' :=
  ⟨funext fun e => by simpa using congrArg (fun v => v.ofLp (low e)) h,
    funext fun e => by simpa using congrArg (fun v => v.ofLp (high e)) h⟩

theorem inner_pair (y s y' s' : E → ℝ) :
    ⟪pair y s, pair y' s'⟫ = ∑ e, y e * y' e + ∑ e, s e * s' e := by
  rw [PiLp.inner_apply, ← (Fintype.equivFin (E ⊕ E)).sum_comp, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  · exact sum_congr rfl fun e _ => by
      change pair y' s' (low e) * pair y s (low e) = _
      rw [pair_low, pair_low, mul_comm]
  · exact sum_congr rfl fun e _ => by
      change pair y' s' (high e) * pair y s (high e) = _
      rw [pair_high, pair_high, mul_comm]

theorem toE_liftVec (g : E → ℤ) :
    toE (renumber (liftVec g)) = pair (fun e => (g e : ℝ)) (fun e => -(g e : ℝ)) := by
  ext j
  change (((liftVec g) ((Fintype.equivFin _).symm j) : ℤ) : ℝ) = _
  rcases h : (Fintype.equivFin (E ⊕ E)).symm j with e | e <;> simp [pair, h, liftVec]

variable (hne : N.cycleVecs.Nonempty)

/-- A sum over the listed moves of an even function is half the sum over the signed cycles. -/
theorem sum_moves {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : (Fin (Fintype.card (E ⊕ E)) → ℤ) → M) (hf : ∀ g, f (-g) = f g) :
    (2 : ℝ) • ∑ g ∈ (data (N.flowMoves hne)).moves, f g =
      ∑ g ∈ N.cycleVecs, f (renumber (liftVec g)) := by
  classical
  let B := N.flowMoves hne
  have h1 : ∑ g ∈ (data B).moves, f g = ∑ v ∈ B.val, f (renumber v) :=
    sum_image fun _ _ _ _ e => renumber_injective e
  have hneg (v : E ⊕ E → ℤ) : f (renumber (-v)) = f (renumber v) := hf (renumber v)
  have hd : Disjoint B.val (B.val.image Neg.neg) := by
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    exact (B.property.2 w hw).2.2 hv
  have h2 : ∑ v ∈ signed B, f (renumber v) = (2 : ℝ) • ∑ v ∈ B.val, f (renumber v) := by
    rw [signed, sum_union hd, sum_image fun _ _ _ _ e => neg_injective e, two_smul]
    simp only [hneg]
  rw [h1, ← h2, signed_flowMoves, sum_image fun _ _ _ _ e => liftVec_injective e]

theorem prob_eq : (data (N.flowMoves hne)).prob = 1 / (2 * (N.cycleVecs.card : ℝ)) := by
  rw [MoveData.prob, card_data_moves, card_cycleVecs N hne]
  push_cast
  ring

section Limit

variable {𝓕 : Family N} {β : V → ℝ} {l u x : E → ℝ}

/-- The chart `z ↦ (z, -z)` from circulations to the space of the lift. -/
def chartMap {W : Submodule ℝ (ReflectedFiber.E (Fintype.card (E ⊕ E)))}
    (hW : ∀ v, v ∈ W ↔ ∀ r, rowSum (data (N.flowMoves hne)) v r = 0) : circ N ≃L[ℝ] W :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨pair (z : EuclideanSpace ℝ E).ofLp (-(z : EuclideanSpace ℝ E).ofLp),
        (hW _).2 (rdiv_neg_zero hne z.2)⟩
      map_add' := fun z w => Subtype.ext (PiLp.ext (forall_index.2
        ⟨fun e => by simp, fun e => by simp; ring⟩))
      map_smul' := fun a z => Subtype.ext (PiLp.ext (forall_index.2
        ⟨fun e => by simp, fun e => by simp⟩))
      invFun := fun v => ⟨WithLp.toLp 2 fun e =>
          (v : ReflectedFiber.E (Fintype.card (E ⊕ E))) (low e),
        mem_circ.2 ((kernel_iff hne _).1 ((hW _).1 v.2)).1⟩
      left_inv := fun z => Subtype.ext (PiLp.ext fun e => by simp)
      right_inv := fun v => Subtype.ext (PiLp.ext (forall_index.2 ⟨fun e => by simp, fun e => by
        simpa using (((kernel_iff hne _).1 ((hW _).1 v.2)).2 e).symm⟩)) }

variable {W : Submodule ℝ (ReflectedFiber.E (Fintype.card (E ⊕ E)))}
  (hW : ∀ v, v ∈ W ↔ ∀ r, rowSum (data (N.flowMoves hne)) v r = 0)

theorem chartMap_coe (z : circ N) : (chartMap hne hW z : ReflectedFiber.E _) =
    pair (z : EuclideanSpace ℝ E).ofLp (-(z : EuclideanSpace ℝ E).ofLp) := rfl

/-- `⟨Φᵀ v, g⟩ = ⟨v, (g, -g)⟩` for every cycle `g`. -/
theorem inner_adjoint (v : W) {g : E → ℤ} (hg : g ∈ N.cycleVecs) :
    ⟪(((chartMap hne hW : circ N →L[ℝ] W).adjoint v : circ N) : EuclideanSpace ℝ E), vec g⟫ =
      ⟪(v : ReflectedFiber.E _), toE (renumber (liftVec g))⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_left (chartMap hne hW : circ N →L[ℝ] W)
    ⟨vec g, cycle_mem_circ hg⟩ v
  rw [Submodule.coe_inner, Submodule.coe_inner] at h
  rw [toE_liftVec]
  exact h

/-- **The coefficient in arc coordinates.** `p ∑ ⟪v, g⟫ g` over the lifted moves is `Φ T Φᵀ v`. -/
theorem chart_coefficient (v : W) :
    (data (N.flowMoves hne)).prob • ∑ g ∈ (data (N.flowMoves hne)).moves,
      ⟪(v : ReflectedFiber.E _), toE g⟫ • toE g =
    (chartMap hne hW (cycleOp N ((chartMap hne hW : circ N →L[ℝ] W).adjoint v)) :
      ReflectedFiber.E _) := by
  have h1 := sum_moves hne (fun g => ⟪(v : ReflectedFiber.E _), toE g⟫ • toE g) fun g => by
    have : toE (-g) = -toE g := by ext; simp
    rw [this, inner_neg_right, neg_smul_neg]
  have h2 : ∑ g ∈ (data (N.flowMoves hne)).moves, ⟪(v : ReflectedFiber.E _), toE g⟫ • toE g =
      (1 / 2 : ℝ) • ∑ g ∈ N.cycleVecs, ⟪(v : ReflectedFiber.E _), toE (renumber (liftVec g))⟫ •
        toE (renumber (liftVec g)) := by
    rw [← h1, smul_smul]; norm_num
  rw [h2, prob_eq, smul_smul]
  have h3 : ∀ e, ((chartMap hne hW (cycleOp N ((chartMap hne hW : circ N →L[ℝ] W).adjoint v)) :
      W) : ReflectedFiber.E _) (low e) = 1 / (4 * (N.cycleVecs.card : ℝ)) *
        ∑ g ∈ N.cycleVecs, ⟪(v : ReflectedFiber.E _), toE (renumber (liftVec g))⟫ * (g e : ℝ) := by
    intro e
    rw [chartMap_coe, pair_low, cycleOp_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply]
    refine congrArg _ (sum_congr rfl fun g hg => ?_)
    rw [PiLp.smul_apply, smul_eq_mul, inner_adjoint hne hW v hg, vec_apply]
  have h4 : ∀ (z : circ N) (e : E),
      (chartMap hne hW z : ReflectedFiber.E (Fintype.card (E ⊕ E))) (high e) =
        -(chartMap hne hW z : ReflectedFiber.E (Fintype.card (E ⊕ E))) (low e) := fun z e => by
    rw [chartMap_coe, pair_high, pair_low]; rfl
  refine PiLp.ext (forall_index.2 ⟨fun e => ?_, fun e => ?_⟩)
  · rw [h3, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    · ring
    · exact sum_congr rfl fun g _ => by rw [PiLp.smul_apply, smul_eq_mul, toE_liftVec, pair_low]
  · rw [h4, h3, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ← mul_neg,
      ← sum_neg_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun g _ => by
        rw [PiLp.smul_apply, smul_eq_mul, toE_liftVec, pair_high]; ring

/-- The limiting problem of the cycle walk. `Φ` is the chart `z ↦ (z, -z)`. -/
structure Limit (𝓕 : Family N) (l u x : E → ℝ) (S : ScalingLimit (𝓕.fibers hne))
    (C : S.V →L[ℝ] S.V) (Φ : circ N ≃L[ℝ] S.V) : Prop where
  chart_low : ∀ z e, (Φ z : ReflectedFiber.E _) (low e) = (z : EuclideanSpace ℝ E) e
  chart_high : ∀ z e, (Φ z : ReflectedFiber.E _) (high e) = -(z : EuclideanSpace ℝ E) e
  /-- The body consists of all real flows within the limiting bounds. -/
  body : ∀ z, Φ z ∈ S.body ↔ z ∈ flowBody N l u x
  isPosDef : Body.IsPosDef C
  /-- **The metric condition**: `C = Φ T Φᵀ` with `T = p ∑_c c cᵀ`. -/
  coefficient : ∀ v, C v = Φ (cycleOp N ((Φ : circ N →L[ℝ] S.V).adjoint v))
  effective : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Λ : BoundedLabels ((𝓕.fibers hne).subseq φ hφ)), IsEffective (S.subseq φ hφ) Λ C

/-- **The operator on a strict flow body.** -/
theorem exists_limit (h : StrictLimit 𝓕 β l u x) :
    ∃ (S : ScalingLimit (𝓕.fibers hne)) (C : S.V →L[ℝ] S.V) (Φ : circ N ≃L[ℝ] S.V),
      Limit hne 𝓕 l u x S C Φ := by
  obtain ⟨p, ha⟩ := h.approx hne
  obtain ⟨S, hK, -⟩ := ha.exists_scalingLimit
  obtain ⟨C, hpos, hC, heff⟩ := ha.exists_operator hK
  have hV : ∀ v, v ∈ S.V ↔ ∀ r, rowSum (data (N.flowMoves hne)) v r = 0 := ha.mem_V_iff hK
  refine ⟨S, C, chartMap hne hV, fun z e => ?_, fun z e => ?_, fun z => ?_, hpos, fun v => ?_, heff⟩
  · rw [chartMap_coe, pair_low]
  · rw [chartMap_coe, pair_high]; rfl
  · refine (Approx.mem_K_iff hK _).trans ?_
    have hr : ∀ r, rowSum (data (N.flowMoves hne)) (pair (x - l) (u - x) +
        (chartMap hne hV z : ReflectedFiber.E _)) r =
          rowSum (data (N.flowMoves hne)) (pair (x - l) (u - x)) r := fun r => by
      rw [rowSum_add, (hV _).1 (chartMap hne hV z).2 r, add_zero]
    refine (and_iff_left hr).trans ?_
    rw [forall_index, ← forall_and]
    refine forall_congr' fun e => ?_
    rw [PiLp.add_apply, PiLp.add_apply, chartMap_coe, pair_low, pair_low, pair_high, pair_high]
    simp only [Pi.sub_apply, Pi.neg_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · exact Subtype.ext ((hC v).trans (chart_coefficient hne hV v))

variable {hne} {S : ScalingLimit (𝓕.fibers hne)} {C : S.V →L[ℝ] S.V} {Φ : circ N ≃L[ℝ] S.V}

theorem Limit.preimage (h : Limit hne 𝓕 l u x S C Φ) :
    Neumann.chart Φ 0 ⁻¹' S.body = flowBody N l u x := by
  ext z
  rw [← h.body z, Set.mem_preimage, Neumann.chart_apply, zero_add]

/-- **The projection of the covariance.** `T` is the image `Π C Πᵀ` of the matrix of the lift under
`Π = Φ⁻¹`, which reads off the arc coordinates. -/
theorem Limit.projection (h : Limit hne 𝓕 l u x S C Φ) (z : circ N) :
    cycleOp N z = Φ.symm (C ((Φ.symm : S.V →L[ℝ] circ N).adjoint z)) := by
  rw [h.coefficient, ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp

theorem flowBody_regular (h : Limit hne 𝓕 l u x S C Φ) : IsCompact (flowBody N l u x) ∧
    Convex ℝ (flowBody N l u x) ∧ (interior (flowBody N l u x)).Nonempty := by
  rw [← h.preimage]
  refine ⟨(Neumann.chart Φ 0).isCompact_preimage.2 S.isCompact_body, ?_, ?_⟩
  · have : (Neumann.chart Φ 0 : circ N → S.V) = (Φ : circ N →ₗ[ℝ] S.V) := by
      funext z; simp
    rw [this]
    exact (Profile.convex_body S).linear_preimage _
  · rw [← (Neumann.chart Φ 0).preimage_interior]
    obtain ⟨y, hy⟩ := Columns.interior_nonempty S
    refine ⟨(Neumann.chart Φ 0).symm y, ?_⟩
    rw [Set.mem_preimage, Homeomorph.apply_symm_apply]
    exact hy

/-- **Mixing times.** The heat kernel of `div (T ∇)` with conormal reflection on the body of real
flows exists, and `T_L(ε) / L²` converges to its mixing time. -/
theorem tendsto_mixTime (hne : N.cycleVecs.Nonempty) (h : StrictLimit 𝓕 β l u x) :
    (∃ q, Body.IsHeatKernel (flowBody N l u x) (cycleOp N) q) ∧
    ∀ q, Body.IsHeatKernel (flowBody N l u x) (cycleOp N) q → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun k => ((𝓕.fibers hne).mixTime k ε : ℝ) / (𝓕.scale k : ℝ) ^ 2) atTop
        (𝓝 (Body.mixTime (flowBody N l u x) q ε)) := by
  obtain ⟨S, C, Φ, hL⟩ := exists_limit hne h
  obtain ⟨h1, h2, h3⟩ := flowBody_regular hL
  obtain ⟨q₀, hq₀, -⟩ := NeumannKernel.exists_heatKernel h1 h2 h3 (isPosDef_cycleOp hne)
  refine ⟨⟨q₀, hq₀⟩, fun q hq ε h0 h1' => ?_⟩
  obtain ⟨q', hq', -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hL.isPosDef
  have h4 := mixTime_chart Φ 0 S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) (isPosDef_cycleOp hne) hL.coefficient hq'
    (q' := q) (by rw [hL.preimage]; exact hq) ε
  rw [hL.preimage] at h4
  rw [← h4]
  exact TransferModels.tendsto_mixTime hL.effective hq' h0 h1'

/-- The mixing times of the family are those of the cycle walk on the flows: uniform signed simple
cycles, rejection at the bounds, holding probability `1 / 2`. -/
theorem hit_flow (hne : N.cycleVecs.Nonempty) (𝓕 : Family N) (k : ℕ)
    (hnt : Nontrivial (N.Flow (𝓕.supply k) (𝓕.lower k) (𝓕.upper k))) {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    haveI := hnt.to_nonempty
    Hit (N.flowKernelP hne (𝓕.supply k) (𝓕.lower k) (𝓕.upper k)) ε t ↔
      (𝓕.fibers hne).mixTime k ε = t :=
  NetworkWidth.hit_flow N hne hnt hε

end Limit

end ReflectedFiber.TransferModels.Flows
