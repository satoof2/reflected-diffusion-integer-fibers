module

public import ReflectedFiber.Core
import Mathlib.Tactic.FinCases

/-!
# Tests for `ReflectedFiber.Core`

The fibers `{(x, y) ∈ ℤ_{≥0}² : x + y = L}` with the single move `(1, -1)` satisfy all hypotheses of
Chapter 4. The limit body is the segment from `(0, 0)` to `(1, -1)`. This shows that the structures
in `Core` are inhabited, for the literal family indexed by every `L ≥ 1`.
-/

public section

open Filter Metric Set Topology

namespace ReflectedFiber.Test

/-- `A = (1 1)` and `𝓑 = {(1, -1)}`. -/
def segData : MoveData 1 2 where
  A := !![1, 1]
  moves := {![1, -1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- The right-hand side `b_L = L`. -/
def segRhs (L : ℕ) : Fin 1 → ℤ := fun _ => L

theorem mem_seg {L : ℕ} {z : Fin 2 → ℤ} :
    z ∈ segData.fiber (segRhs L) ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 = L := by
  simp [MoveData.mem_fiber, segData, segRhs, funext_iff, dotProduct,
    Fin.sum_univ_two, Fin.forall_fin_two, and_assoc]

/-- The state `(i, L - i)`. -/
def segState (L i : ℕ) (h : i ≤ L) : segData.fiber (segRhs L) :=
  ⟨![i, L - i], mem_seg.2 ⟨by simp, by simpa using h, by simp⟩⟩

theorem exists_segState {L : ℕ} (z : segData.fiber (segRhs L)) :
    ∃ i, ∃ h : i ≤ L, z = segState L i h := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨h0, h1, h2⟩ := mem_seg.1 hz
  refine ⟨(z 0).toNat, by omega, Subtype.ext (funext fun j => ?_)⟩
  fin_cases j <;> simp [segState] <;> omega

theorem seg_reachable (L i : ℕ) (h : i ≤ L) :
    (segData.fiberGraph (segRhs L)).Reachable (segState L 0 L.zero_le) (segState L i h) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ?_))
    simp only [segState, segData, Finset.mem_singleton]
    funext j
    fin_cases j <;> simp

/-- The family indexed by every `L ≥ 1`. -/
noncomputable def segFamily : FiberFamily segData :=
  .ofAllScales segRhs
    (fun L _ => by
      refine (Set.finite_range fun i : Fin (L + 1) => (segState L i (by omega)).1).subset ?_
      intro z hz
      obtain ⟨i, h, hi⟩ := exists_segState ⟨z, hz⟩
      exact ⟨⟨i, by omega⟩, (congrArg Subtype.val hi).symm⟩)
    (fun L _ => ⟨_, (segState L 0 L.zero_le).2⟩)
    (fun L _ z w => by
      obtain ⟨i, hi, rfl⟩ := exists_segState z
      obtain ⟨j, hj, rfl⟩ := exists_segState w
      exact (seg_reachable L i hi).symm.trans (seg_reachable L j hj))

/-- The point `(t, -t)`. -/
def segPoint (t : ℝ) : E 2 := WithLp.toLp 2 ![t, -t]

theorem dist_segPoint (t u : ℝ) : dist (segPoint t) (segPoint u) ≤ 2 * |t - u| := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp only [segPoint, Fin.sum_univ_two, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    sq_abs]
  nlinarith [sq_abs (t - u), sq_nonneg (t - u)]

theorem continuous_segPoint : Continuous segPoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The scaling limit with base point `(0, L)`. -/
noncomputable def segLimit : ScalingLimit segFamily where
  base k := segState (k + 1) 0 (Nat.zero_le _)
  K := segPoint '' Icc 0 1
  isCompact := isCompact_Icc.image continuous_segPoint
  nontrivial := by
    refine ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), _,
      mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), fun h => ?_⟩
    simpa [segPoint] using congrArg (fun x : E 2 => x 0) h
  tendsto_hausdorffEDist := by
    have key (k i : ℕ) (h : i ≤ k + 1) :
        ((k + 1 : ℕ) : ℝ)⁻¹ • (toE (segState (k + 1) i h).1 -
          toE (segState (k + 1) 0 (Nat.zero_le _)).1) = segPoint ((i : ℝ) / (k + 1 : ℕ)) := by
      ext j
      fin_cases j <;> simp [segState, segPoint] <;> field_simp
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun k => ?_
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, hi, rfl⟩ := exists_segState z
      refine ⟨_, mem_image_of_mem segPoint (x := (i : ℝ) / (k + 1 : ℕ)) ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hk]
        exact_mod_cast hi
      · exact (edist_eq_zero.2 (key k i hi)).trans_le bot_le
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hle : ⌊t * (k + 1 : ℕ)⌋₊ ≤ k + 1 :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hk.le ht1)
      refine ⟨_, ⟨segState (k + 1) _ hle, rfl⟩, ?_⟩
      refine (congrArg (edist _) (key k _ hle)).trans_le ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((dist_segPoint _ _).trans ?_)
      have h1 := Nat.floor_le (mul_nonneg ht0 hk.le)
      have h2 := Nat.lt_floor_add_one (t * (k + 1 : ℕ))
      have h3 : t - (⌊t * (k + 1 : ℕ)⌋₊ : ℝ) / (k + 1 : ℕ) =
          (t * (k + 1 : ℕ) - ⌊t * (k + 1 : ℕ)⌋₊) / (k + 1 : ℕ) := by field_simp
      rw [h3, abs_of_nonneg (div_nonneg (by linarith) hk.le)]
      push_cast at *
      gcongr
      linarith

/-- The scale at index `k` is `k + 1`, so all `L ≥ 1` occur. -/
example (k : ℕ) : segFamily.scale k = k + 1 := rfl

/-- The nondegeneracy condition excludes collapse to a point. -/
example {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F) (x : E n) :
    S.K ≠ {x} := fun h => not_nontrivial_singleton (h ▸ S.nontrivial)

/-- The empty move list and lists containing both signs are excluded. -/
example {m n : ℕ} (D : MoveData m n) : D.moves ≠ ∅ := D.moves_nonempty.ne_empty

example {m n : ℕ} (D : MoveData m n) (g : Fin n → ℤ) : ¬ (g ∈ D.moves ∧ -g ∈ D.moves) :=
  fun h => D.neg_notMem g h.1 h.2

end ReflectedFiber.Test
