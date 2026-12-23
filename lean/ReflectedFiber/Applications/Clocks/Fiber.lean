module

public import ReflectedFiber.Applications.Clocks.Kernel
public import ReflectedFiber.Geometry
import ReflectedFiber.Gaussian

/-!
# One finite, nonempty, connected fiber

Chapters 7 and 8 (`paper/scale.tex`) concern a single right hand side, whereas `FiberFamily` is a
sequence of fibers with scales tending to infinity. `SingleFiber D` is one fiber. The collection
`𝒞(A, B)` of the paper consists of the single fibers with `1 < S.card`.

* `card`, `width`, `diam` are the numbers `M`, `D`, `R`. `isGreatest_width` is the formula
  `D = max (u i - l i)`.
* `tv`, `worstTV`, `mixTime` are defined for an arbitrary kernel on the fiber, so that they apply to
  `P`, to `K` and to walks with other weights.
* `FiberFamily.single`, `SingleFiber.toFamily`: passage from and to families.
* One-point fibers: `width_eq_zero_iff`, `mixTime_of_subsingleton`.
-/

@[expose] public section

open Finset Matrix
open ReflectedFiber.Geometry (supAbs supAbs_le_iff abs_le_supAbs)

namespace ReflectedFiber

variable {m n : ℕ}

/-- A finite, nonempty fiber connected by the listed moves. -/
structure SingleFiber (D : MoveData m n) where
  /-- The right hand side `b`. -/
  rhs : Fin m → ℤ
  finite : (D.fiber rhs).Finite
  nonempty : (D.fiber rhs).Nonempty
  preconnected : (D.fiberGraph rhs).Preconnected

namespace SingleFiber

variable {D : MoveData m n} (S : SingleFiber D)

/-- The state space `F_b`. -/
abbrev State : Type := D.fiber S.rhs

/-- The move graph `G_b`. -/
abbrev graph : SimpleGraph S.State := D.fiberGraph S.rhs

instance : Finite S.State := S.finite.to_subtype

noncomputable instance : Fintype S.State := Fintype.ofFinite _

instance : Nonempty S.State := S.nonempty.to_subtype

theorem connected : S.graph.Connected := ⟨S.preconnected⟩

/-- The half-lazy kernel. -/
noncomputable abbrev P : Matrix S.State S.State ℝ := D.P S.rhs

/-- The rejection kernel. -/
noncomputable abbrev K : Matrix S.State S.State ℝ := D.K S.rhs

/-! ### Sizes -/

/-- The number of states `M`. -/
noncomputable def card : ℕ := Fintype.card S.State

theorem card_pos : 0 < S.card := Fintype.card_pos

theorem one_lt_card_iff : 1 < S.card ↔ Nontrivial S.State := Fintype.one_lt_card_iff_nontrivial

theorem card_eq_one [Subsingleton S.State] : S.card = 1 :=
  le_antisymm (Fintype.card_le_one_iff_subsingleton.2 inferInstance) S.card_pos

/-- The largest distance `D` of two states in the maximum norm. -/
noncomputable def width : ℕ :=
  univ.sup fun x : S.State => univ.sup fun y : S.State => supAbs (x.1 - y.1)

/-- The graph diameter `R`. -/
noncomputable def diam : ℕ := univ.sup fun x : S.State => univ.sup fun y => S.graph.dist x y

/-- The largest value `u i` of a coordinate. -/
noncomputable def coordMax (i : Fin n) : ℤ := univ.sup' univ_nonempty fun z : S.State => z.1 i

/-- The smallest value `l i` of a coordinate. -/
noncomputable def coordMin (i : Fin n) : ℤ := univ.inf' univ_nonempty fun z : S.State => z.1 i

variable {S} in
theorem supAbs_le_width (x y : S.State) : supAbs (x.1 - y.1) ≤ S.width :=
  (le_sup (f := fun y : S.State => supAbs (x.1 - y.1)) (mem_univ y)).trans
    (le_sup (f := fun x : S.State => univ.sup fun y : S.State => supAbs (x.1 - y.1)) (mem_univ x))

variable {S} in
theorem dist_le_diam (x y : S.State) : S.graph.dist x y ≤ S.diam :=
  (le_sup (f := fun y => S.graph.dist x y) (mem_univ y)).trans
    (le_sup (f := fun x => univ.sup fun y => S.graph.dist x y) (mem_univ x))

theorem exists_width_eq : ∃ x y : S.State, S.width = supAbs (x.1 - y.1) := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty
    fun x : S.State => univ.sup fun y : S.State => supAbs (x.1 - y.1)
  obtain ⟨y, -, hy⟩ := exists_mem_eq_sup univ univ_nonempty
    fun y : S.State => supAbs (x.1 - y.1)
  exact ⟨x, y, hx.trans hy⟩

theorem exists_diam_eq : ∃ x y : S.State, S.diam = S.graph.dist x y := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty
    fun x : S.State => univ.sup fun y => S.graph.dist x y
  obtain ⟨y, -, hy⟩ := exists_mem_eq_sup univ univ_nonempty fun y => S.graph.dist x y
  exact ⟨x, y, hx.trans hy⟩

theorem width_eq_zero_iff : S.width = 0 ↔ Subsingleton S.State := by
  refine ⟨fun h => ⟨fun x y => ?_⟩, fun h => ?_⟩
  · by_contra hne
    have h1 := Geometry.supAbs_pos (sub_ne_zero.2 fun e => hne (Subtype.ext e))
    exact absurd ((supAbs_le_width x y).trans_eq h) (not_le.2 h1)
  · obtain ⟨x, y, e⟩ := S.exists_width_eq
    rw [e, Subsingleton.elim x y, sub_self]
    simp [supAbs]

theorem width_pos_iff : 0 < S.width ↔ 1 < S.card := by
  rw [Nat.pos_iff_ne_zero, ne_eq, width_eq_zero_iff, not_subsingleton_iff_nontrivial,
    one_lt_card_iff]

theorem diam_eq_zero_iff : S.diam = 0 ↔ Subsingleton S.State := by
  refine ⟨fun h => ⟨fun x y => ?_⟩, fun h => ?_⟩
  · exact (S.connected x y).dist_eq_zero_iff.1 (Nat.le_zero.1 ((dist_le_diam x y).trans_eq h))
  · obtain ⟨x, y, e⟩ := S.exists_diam_eq
    rw [e, Subsingleton.elim x y, SimpleGraph.dist_self]

/-- `D = max (u i - l i)`. The two extrema of a coordinate may be attained at unrelated states. -/
theorem isGreatest_width :
    IsGreatest (Set.range fun i => S.coordMax i - S.coordMin i) (S.width : ℤ) := by
  have hub : ∀ i, S.coordMax i - S.coordMin i ≤ S.width := fun i => by
    obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' univ_nonempty fun z : S.State => z.1 i
    obtain ⟨y, -, hy⟩ := exists_mem_eq_inf' univ_nonempty fun z : S.State => z.1 i
    have h1 := (le_abs_self _).trans (abs_le_supAbs (x.1 - y.1) i)
    have h2 := supAbs_le_width x y
    rw [coordMax, coordMin, hx, hy]
    rw [Pi.sub_apply] at h1
    omega
  refine ⟨?_, Set.forall_mem_range.2 hub⟩
  obtain ⟨g, hg⟩ := D.moves_nonempty
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.ne_zero g hg)
  obtain ⟨x, y, e⟩ := S.exists_width_eq
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ ⟨i₀, mem_univ _⟩ fun i => ((x.1 - y.1) i).natAbs
  have hi' : (S.width : ℤ) = |x.1 i - y.1 i| := by
    rw [e, supAbs, hi, Int.abs_eq_natAbs, Pi.sub_apply]
  have hx1 : x.1 i ≤ S.coordMax i := le_sup' (fun z : S.State => z.1 i) (mem_univ x)
  have hx2 : S.coordMin i ≤ x.1 i := inf'_le (fun z : S.State => z.1 i) (mem_univ x)
  have hy1 : y.1 i ≤ S.coordMax i := le_sup' (fun z : S.State => z.1 i) (mem_univ y)
  have hy2 : S.coordMin i ≤ y.1 i := inf'_le (fun z : S.State => z.1 i) (mem_univ y)
  refine ⟨i, le_antisymm (hub i) (hi'.trans_le (abs_le.2 ⟨?_, ?_⟩))⟩ <;> dsimp only <;> omega

/-! ### Equilibrium -/

variable {S} in
/-- The uniform law is stationary for `P`. -/
theorem uniform_vecMul_P :
    (fun _ => (S.card : ℝ)⁻¹) ᵥ* S.P = fun _ => (S.card : ℝ)⁻¹ := by
  rw [P, Gaussian.P_eq_transition]
  exact Walk.uniform_stationary

variable {S} in
/-- A row vector is invariant under `P` if and only if it is invariant under `K`. -/
theorem vecMul_P_eq_iff {μ : S.State → ℝ} : μ ᵥ* S.P = μ ↔ μ ᵥ* S.K = μ := by
  have h (w : S.State) : (μ ᵥ* S.P) w = 1 / 2 * (μ w + (μ ᵥ* S.K) w) := by
    simp only [vecMul, dotProduct, MoveData.P_apply_eq_half, mul_add, mul_sum, sum_add_distrib]
    congr 1
    · simp [mul_comm]
    · exact sum_congr rfl fun z _ => by ring
  constructor <;> intro e <;> ext w <;> have h1 := h w <;> have h2 := congrFun e w <;> linarith

/-- The uniform law is stationary for `K`. -/
theorem uniform_vecMul_K :
    (fun _ => (S.card : ℝ)⁻¹) ᵥ* S.K = fun _ => (S.card : ℝ)⁻¹ :=
  vecMul_P_eq_iff.1 uniform_vecMul_P

variable {S} in
/-- Connectivity makes the stationary law of `P` unique. -/
theorem eq_uniform_of_vecMul_P {μ : S.State → ℝ} (h : μ ᵥ* S.P = μ) (h1 : ∑ z, μ z = 1) :
    μ = fun _ => (S.card : ℝ)⁻¹ := by
  have hP : Walk.transition D S.rhs *ᵥ μ = μ := by
    rw [← vecMul_transpose, Walk.transition_isSymm.eq, ← Gaussian.P_eq_transition]
    exact h
  have hc := Walk.eq_of_transition_mulVec_eq S.preconnected hP
  ext z
  have h2 : (S.card : ℝ) * μ z = 1 := by
    rw [← h1, sum_congr rfl fun w _ => hc w z, sum_const, card_univ, nsmul_eq_mul]
    rfl
  exact eq_inv_of_mul_eq_one_right h2

variable {S} in
/-- Connectivity makes the stationary law of `K` unique. -/
theorem eq_uniform_of_vecMul_K {μ : S.State → ℝ} (h : μ ᵥ* S.K = μ) (h1 : ∑ z, μ z = 1) :
    μ = fun _ => (S.card : ℝ)⁻¹ := eq_uniform_of_vecMul_P (vecMul_P_eq_iff.2 h) h1

/-- Some state rejects a proposal of `K`, for every listed move: a state where the linear function
`⟨g, z⟩` is largest. -/
theorem exists_step_eq_self {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    ∃ z : S.State, D.step z g = z := by
  obtain ⟨z, hz⟩ := Finite.exists_max fun z : S.State => ∑ i, g i * z.1 i
  refine ⟨z, (MoveData.step_eq_self_iff (Walk.mem_signedMoves.2 (.inl hg))).2 fun h => ?_⟩
  have h1 := hz ⟨z.1 + g, h⟩
  simp only [Pi.add_apply, mul_add, sum_add_distrib] at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.ne_zero g hg)
  have h2 : 0 < ∑ i, g i * g i :=
    sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, mem_univ _, mul_self_pos.2 hi⟩
  linarith

theorem exists_K_self_pos : ∃ z : S.State, 0 < S.K z z := by
  classical
  obtain ⟨g, hg⟩ := D.moves_nonempty
  obtain ⟨z, hz⟩ := S.exists_step_eq_self hg
  refine ⟨z, ?_⟩
  have h : 0 < MoveData.rejected z :=
    Finset.card_pos.2 ⟨g, mem_filter.2 ⟨Walk.mem_signedMoves.2 (.inl hg), hz⟩⟩
  have := Walk.s_cast_pos D
  rw [K, MoveData.K_self]
  positivity

/-! ### Total variation and thresholds -/

section Threshold

variable (Q : Matrix S.State S.State ℝ)

/-- The distance `‖Q ^ t (z, ·) - π‖` in total variation. -/
noncomputable def tv (t : ℕ) (z : S.State) : ℝ :=
  1 / 2 * ∑ w, |(Q ^ t) z w - (S.card : ℝ)⁻¹|

/-- The worst distance `d(t)` over the starting states. -/
noncomputable def worstTV (t : ℕ) : ℝ := ⨆ z, S.tv Q t z

/-- `mix ε = min {t : d(t) ≤ ε}`, in proposals. -/
noncomputable def mixTime (ε : ℝ) : ℕ := sInf {t | S.worstTV Q t ≤ ε}

variable {S Q}

theorem tv_le_worstTV (t : ℕ) (z : S.State) : S.tv Q t z ≤ S.worstTV Q t :=
  le_ciSup (Set.finite_range _).bddAbove z

theorem worstTV_le_iff {t : ℕ} {ε : ℝ} : S.worstTV Q t ≤ ε ↔ ∀ z, S.tv Q t z ≤ ε :=
  ciSup_le_iff (Set.finite_range _).bddAbove

/-- A stochastic kernel on a one-point fiber is the identity. -/
theorem eq_one_of_subsingleton [Subsingleton S.State] (hQ : ∀ z, ∑ w, Q z w = 1) : Q = 1 := by
  ext z w
  obtain rfl := Subsingleton.elim z w
  rw [one_apply_eq, ← hQ z, Fintype.sum_subsingleton _ z]

theorem worstTV_of_subsingleton [Subsingleton S.State] (hQ : ∀ z, ∑ w, Q z w = 1) (t : ℕ) :
    S.worstTV Q t = 0 := by
  have h (z : S.State) : S.tv Q t z = 0 := by
    rw [tv, eq_one_of_subsingleton hQ, one_pow, Fintype.sum_subsingleton _ z, one_apply_eq,
      card_eq_one]
    norm_num
  simp only [worstTV, h, ciSup_const]

/-- **One-point fibers** have mixing time zero for every threshold. -/
theorem mixTime_of_subsingleton [Subsingleton S.State] (hQ : ∀ z, ∑ w, Q z w = 1) {ε : ℝ}
    (hε : 0 ≤ ε) : S.mixTime Q ε = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ((worstTV_of_subsingleton hQ 0).trans_le hε))

end Threshold

variable (D) in
/-- The collection `𝒞(A, B)` of Chapter 7. -/
def collection : Set (Fin m → ℤ) :=
  {b | (D.fiber b).Finite ∧ 1 < (D.fiber b).ncard ∧ (D.fiberGraph b).Connected}

theorem mem_collection_iff {b : Fin m → ℤ} :
    b ∈ collection D ↔ ∃ S : SingleFiber D, S.rhs = b ∧ 1 < S.card := by
  have hc (S : SingleFiber D) : S.card = (D.fiber S.rhs).ncard := by
    rw [card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    let S : SingleFiber D := ⟨b, h1, Set.nonempty_coe_sort.1 h3.nonempty, h3.preconnected⟩
    exact ⟨S, rfl, (hc S).symm ▸ h2⟩
  · rintro ⟨S, rfl, h⟩
    exact ⟨S.finite, hc S ▸ h, S.connected⟩

/-- The constant family at one fiber. Bounds for families which are uniform over all families and
all indices therefore hold for single fibers. -/
def toFamily : FiberFamily D where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := Filter.tendsto_add_atTop_nat 1
  rhs _ := S.rhs
  finite _ := S.finite
  nonempty _ := S.nonempty
  preconnected _ := S.preconnected

end SingleFiber

/-! ### Families -/

namespace FiberFamily

variable {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

/-- The fiber of a family at the index `k`, without its scale. -/
def single : SingleFiber D := ⟨F.rhs k, F.finite k, F.nonempty k, F.preconnected k⟩

theorem _root_.ReflectedFiber.SingleFiber.single_toFamily (S : SingleFiber D) :
    S.toFamily.single k = S := rfl

theorem P_single : (F.single k).P = F.P k := rfl

theorem card_single : (F.single k).card = F.card k := rfl

theorem coordMax_single (i : Fin n) : (F.single k).coordMax i = F.coordMax k i := rfl

theorem tv_single (t : ℕ) (z : F.State k) : (F.single k).tv (F.P k) t z = F.tv k t z := rfl

theorem worstTV_single (t : ℕ) : (F.single k).worstTV (F.P k) t = F.worstTV k t := rfl

/-- The mixing time of a family counts proposals of `P` and does not involve the scale. -/
theorem mixTime_single (ε : ℝ) : (F.single k).mixTime (F.P k) ε = F.mixTime k ε := rfl

theorem graphBall_single (x : F.State k) (r : ℝ) :
    Geometry.graphBall (b := (F.single k).rhs) x r = Contract.ball D x r := rfl

end FiberFamily

end ReflectedFiber
