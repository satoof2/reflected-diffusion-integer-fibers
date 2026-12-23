module

public import ReflectedFiber.Consequences.Formulas
public import ReflectedFiber.Test.Cell
import all ReflectedFiber.Test.Cell
import all ReflectedFiber.Test.Core
import Mathlib.Tactic.FinCases

/-!
# Tests for `ReflectedFiber.Consequences.Formulas`

The formulas applied to families satisfying all hypotheses of Chapter 4.

* The segment `x + y = L`: no coordinate is bounded, so `J` is empty and `V = ker A`. The scaled
  fiber contains `(1/2, 1/2)`. The nondegenerate formula and the face formula with `J = ∅` agree.
* `faceFamily`: the face `J = {2, 3}` of `x + y = L`, `u + v = 0` with the moves `(1, -1, 0, 0)` and
  `(1, -1, 1, -1)`. The second move leaves the face and does not enter the sum, although its pairing
  with `V` is not zero. The factor is `1 / 8`, because both moves count in the denominator `4 s`.
-/

public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Test

/-- `x + y = L`, `u + v = 0`, with the moves `(1, -1, 0, 0)` and `(1, -1, 1, -1)`. -/
def faceData : MoveData 2 4 where
  A := !![1, 1, 0, 0; 0, 0, 1, 1]
  moves := {![1, -1, 0, 0], ![1, -1, 1, -1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- The right-hand side `(L, 0)`. -/
def faceRhs (L : ℕ) : Fin 2 → ℤ := ![L, 0]

theorem mem_face {L : ℕ} {z : Fin 4 → ℤ} : z ∈ faceData.fiber (faceRhs L) ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3) ∧ z 0 + z 1 = L ∧ z 2 + z 3 = 0 := by
  simp [MoveData.mem_fiber, faceData, faceRhs, funext_iff, dotProduct,
    Fin.sum_univ_four, Fin.forall_fin_succ]

/-- The state `(i, L - i, 0, 0)`. -/
def faceState (L i : ℕ) (h : i ≤ L) : faceData.fiber (faceRhs L) :=
  ⟨![i, L - i, 0, 0], mem_face.2 (by simp; omega)⟩

theorem exists_faceState {L : ℕ} (z : faceData.fiber (faceRhs L)) :
    ∃ i, ∃ h : i ≤ L, z = faceState L i h := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := mem_face.1 hz
  refine ⟨(z 0).toNat, by omega, Subtype.ext (funext fun j => ?_)⟩
  fin_cases j <;> simp [faceState] <;> omega

theorem face_reachable (L i : ℕ) (h : i ≤ L) :
    (faceData.fiberGraph (faceRhs L)).Reachable (faceState L 0 L.zero_le) (faceState L i h) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ?_))
    refine Finset.mem_insert.2 (Or.inl ?_)
    funext j
    fin_cases j <;> simp [faceState]

/-- The family indexed by every `L ≥ 1`. -/
noncomputable def faceFamily : FiberFamily faceData :=
  .ofAllScales faceRhs
    (fun L _ => by
      refine (Set.finite_range fun i : Fin (L + 1) => (faceState L i (by omega)).1).subset ?_
      intro z hz
      obtain ⟨i, h, hi⟩ := exists_faceState ⟨z, hz⟩
      exact ⟨⟨i, by omega⟩, (congrArg Subtype.val hi).symm⟩)
    (fun L _ => ⟨_, (faceState L 0 L.zero_le).2⟩)
    (fun L _ z w => by
      obtain ⟨i, hi, rfl⟩ := exists_faceState z
      obtain ⟨j, hj, rfl⟩ := exists_faceState w
      exact (face_reachable L i hi).symm.trans (face_reachable L j hj))

/-- The point `(t, -t, 0, 0)`. -/
def facePoint (t : ℝ) : E 4 := WithLp.toLp 2 ![t, -t, 0, 0]

theorem dist_facePoint (t u : ℝ) : dist (facePoint t) (facePoint u) ≤ 2 * |t - u| := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [facePoint, Fin.sum_univ_four, Real.dist_eq]
  nlinarith [sq_abs (t - u), sq_nonneg (t - u)]

theorem continuous_facePoint : Continuous facePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The scaling limit with base point `(0, L, 0, 0)`. -/
noncomputable def faceLimit : ScalingLimit faceFamily where
  base k := faceState (k + 1) 0 (Nat.zero_le _)
  K := facePoint '' Icc 0 1
  isCompact := isCompact_Icc.image continuous_facePoint
  nontrivial := by
    refine ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), _,
      mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), fun h => ?_⟩
    simpa [facePoint] using congrArg (fun x : E 4 => x 0) h
  tendsto_hausdorffEDist := by
    have key (k i : ℕ) (h : i ≤ k + 1) :
        ((k + 1 : ℕ) : ℝ)⁻¹ • (toE (faceState (k + 1) i h).1 -
          toE (faceState (k + 1) 0 (Nat.zero_le _)).1) = facePoint ((i : ℝ) / (k + 1 : ℕ)) := by
      ext j
      fin_cases j <;> simp [faceState, facePoint] <;> field_simp
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun k => ?_
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, hi, rfl⟩ := exists_faceState z
      refine ⟨_, mem_image_of_mem facePoint (x := (i : ℝ) / (k + 1 : ℕ)) ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hk]
        exact_mod_cast hi
      · exact (edist_eq_zero.2 (key k i hi)).trans_le bot_le
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hle : ⌊t * (k + 1 : ℕ)⌋₊ ≤ k + 1 :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hk.le ht1)
      refine ⟨_, ⟨faceState (k + 1) _ hle, rfl⟩, ?_⟩
      refine (congrArg (edist _) (key k _ hle)).trans_le ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((dist_facePoint _ _).trans ?_)
      have h1 := Nat.floor_le (mul_nonneg ht0 hk.le)
      have h2 := Nat.lt_floor_add_one (t * (k + 1 : ℕ))
      have h3 : t - (⌊t * (k + 1 : ℕ)⌋₊ : ℝ) / (k + 1 : ℕ) =
          (t * (k + 1 : ℕ) - ⌊t * (k + 1 : ℕ)⌋₊) / (k + 1 : ℕ) := by field_simp
      rw [h3, abs_of_nonneg (div_nonneg (by linarith) hk.le)]
      push_cast at *
      gcongr
      linarith

/-- The last two coordinates vanish on every fiber. -/
theorem face_zero (i : Fin 4) (hi : i ∈ ({2, 3} : Finset (Fin 4))) (k : ℕ)
    (z : faceFamily.State k) : z.1 i = 0 := by
  obtain ⟨⟨-, -, h2, h3⟩, -, h5⟩ := mem_face.1 z.2
  fin_cases hi <;> omega

/-- The other two have diverging maximum. -/
theorem face_diverging (i : Fin 4) (hi : i ∉ ({2, 3} : Finset (Fin 4))) :
    Tendsto (fun k => faceFamily.coordMax k i) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  have h (z : faceFamily.State k) : z.1 i ≤ faceFamily.coordMax k i :=
    Finset.le_sup' (fun z : faceFamily.State k => z.1 i) (Finset.mem_univ z)
  have h0 := h (faceState (k + 1) 0 (Nat.zero_le _))
  have h1 := h (faceState (k + 1) (k + 1) le_rfl)
  fin_cases i
  · refine le_trans ?_ h1
    simp [faceState]
  · refine le_trans ?_ h0
    simp [faceState]
  · simp at hi
  · simp at hi

theorem face_mem_V (v : E 4) : v ∈ faceLimit.V ↔
    (∀ i, ∑ j, (faceData.A i j : ℝ) * v j = 0) ∧ ∀ i ∈ ({2, 3} : Finset (Fin 4)), v i = 0 := by
  constructor
  · intro hv
    rw [Columns.V_eq_W, Columns.mem_W] at hv
    refine ⟨hv.1, fun i hi => hv.2 i ((Columns.mem_tight _).2 ?_)⟩
    rintro _ ⟨t, -, rfl⟩
    fin_cases hi <;> simp [facePoint]
  · rintro ⟨h, h'⟩
    have h0 := h 0
    simp [faceData, Fin.sum_univ_four] at h0
    have h2 := h' 2 (by simp)
    have h3 := h' 3 (by simp)
    have e : v = v 0 • facePoint 1 := by
      ext j
      fin_cases j <;> simp [facePoint, h2, h3]
      linarith
    rw [e]
    exact faceLimit.V.smul_mem _ (Submodule.subset_span ⟨1, by simp, rfl⟩)

/-- The labels of the face: `H = {2, 3}` and `Y = {0}`. -/
def faceLabels : BoundedLabels faceFamily where
  H := {2, 3}
  bounded i hi := ⟨0, fun k => Finset.sup'_le _ _ fun z _ => (face_zero i hi k z).le⟩
  diverging := face_diverging
  Y := {0}
  shift := 0
  image_eq k := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    have h (z : faceFamily.State k) : restr {2, 3} z.1 = 0 :=
      funext fun i => face_zero i i.2 k z
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨0, rfl, by rw [h z]; simp⟩
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨faceState (k + 1) 0 (Nat.zero_le _),
        (h (faceState (k + 1) 0 (Nat.zero_le _))).trans (by simp)⟩

/-- Only the first move enters, with the factor `1 / (4 · 2)`. -/
theorem face_formula {C : faceLimit.V →L[ℝ] faceLimit.V} (hC : IsEffective faceLimit faceLabels C)
    (v w : faceLimit.V) : ⟪C v, w⟫ =
      1 / 8 * (⟪(v : E 4), toE ![1, -1, 0, 0]⟫ * ⟪(w : E 4), toE ![1, -1, 0, 0]⟫) := by
  have hp : faceData.prob = 1 / 8 := by
    rw [MoveData.prob, MoveData.s, show faceData.moves.card = 2 from by decide]
    norm_num
  have hm : (faceData.moves.filter fun g => ∀ i ∈ ({2, 3} : Finset (Fin 4)), g i = 0) =
      {![1, -1, 0, 0]} := by decide
  rw [Consequences.faceFormula faceLimit faceLabels {2, 3} face_zero face_diverging face_mem_V C hC,
    hp, hm, Finset.sum_singleton]

/-- The excluded move pairs nontrivially with `V`, so the full sum would be a different matrix. -/
example : ∃ v ∈ faceLimit.V, ⟪v, toE ![1, -1, 1, -1]⟫ ≠ 0 := by
  refine ⟨facePoint 1, Submodule.subset_span ⟨1, by simp, rfl⟩, ?_⟩
  simp [facePoint, PiLp.inner_apply, Fin.sum_univ_four]

/-! ### The segment -/

theorem seg_positive : Consequences.PositivePoint segFamily := by
  refine ⟨1 / 2, by norm_num, Frequently.of_forall fun k => ⟨WithLp.toLp 2 fun _ => 1 / 2,
    fun _ => le_rfl, fun r => ?_⟩⟩
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  fin_cases r
  simp [segData, segFamily, FiberFamily.ofAllScales, segRhs, Fin.sum_univ_two, hk]
  norm_num

theorem seg_formula {C : segLimit.V →L[ℝ] segLimit.V} (hC : IsEffective segLimit segLabels C)
    (v w : segLimit.V) : ⟪C v, w⟫ =
      1 / 4 * (⟪(v : E 2), toE ![1, -1]⟫ * ⟪(w : E 2), toE ![1, -1]⟫) := by
  have hp : segData.prob = 1 / 4 := by simp [MoveData.prob, MoveData.s, segData]
  rw [Consequences.nondegenerateFormula_of_positive segLimit segLabels seg_positive hC, hp,
    show segData.moves = {![1, -1]} from rfl, Finset.sum_singleton]

/-- The empty face gives the same formula. -/
example {C : segLimit.V →L[ℝ] segLimit.V} (hC : IsEffective segLimit segLabels C)
    (v w : segLimit.V) : ⟪C v, w⟫ =
      segData.prob * ∑ g ∈ segData.moves, ⟪(v : E 2), toE g⟫ * ⟪(w : E 2), toE g⟫ :=
  Consequences.faceFormula_empty segLimit segLabels (fun i => segLabels.diverging i (by
    exact Finset.notMem_empty i)) (Consequences.mem_V_iff_of_positive segLimit seg_positive) hC v w

end ReflectedFiber.Test
