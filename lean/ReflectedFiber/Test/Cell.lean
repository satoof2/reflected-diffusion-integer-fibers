module

public import ReflectedFiber.Cell
public import ReflectedFiber.Test.Contracts
public import ReflectedFiber.Test.Core
import all ReflectedFiber.Test.Contracts
import all ReflectedFiber.Test.Core
import Mathlib.Tactic.FinCases

/-!
# Tests for `ReflectedFiber.Cell`

Theorem A applied to families satisfying all hypotheses of Chapter 4.

* `seg_speed`: the segment `x + y = L`. Both coordinates diverge, so the projection is empty, `Y` is
  a singleton and the only move has zero displacement on it. It still contributes `p = 1 / 4`.
* `even_limit`, `odd_limit`: the two subsequences of Figure 1.1. The finite cell minima of the walk
  converge to `5 / 48` and `1 / 12` times the square of the longitudinal increment.
-/

public section

open Filter Finset Metric Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Test

theorem le_coordMax {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) {k : ℕ} (z : F.State k)
    (i : Fin n) : z.1 i ≤ F.coordMax k i :=
  le_sup' (fun z : F.State k => z.1 i) (mem_univ z)

/-! ### Empty projection -/

theorem seg_le_coordMax (k : ℕ) (i : Fin 2) : (k : ℤ) ≤ segFamily.coordMax k i := by
  have h0 := le_coordMax segFamily (k := k) (segState (k + 1) 0 (Nat.zero_le _)) i
  have h1 := le_coordMax segFamily (k := k) (segState (k + 1) (k + 1) le_rfl) i
  fin_cases i
  · refine le_trans ?_ h1
    simp [segState]
  · refine le_trans ?_ h0
    simp [segState]

/-- No coordinate is bounded. -/
def segLabels : BoundedLabels segFamily where
  H := ∅
  bounded := by simp
  diverging i _ := tendsto_atTop_mono (fun k => seg_le_coordMax k i) tendsto_natCast_atTop_atTop
  Y := {0}
  shift := 0
  image_eq k := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ => ⟨0, rfl, Subsingleton.elim _ _⟩,
      fun _ => ⟨segState (k + 1) 0 (Nat.zero_le _), Subsingleton.elim _ _⟩⟩

/-- The move has zero displacement on the empty projection and contributes with weight `p = 1/4`. -/
theorem seg_speed (v : segLimit.V) : Tendsto (fun k => segLimit.widthForm k v) atTop
    (𝓝 (1 / 4 * ⟪(v : E 2), toE ![1, -1]⟫ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := Cell.theoremA segLimit segLabels
  convert h v using 2
  refine IsLeast.unique ?_ (hC.formula v)
  have hp : segData.prob = 1 / 4 := by simp [MoveData.prob, MoveData.s, segData]
  have hv : toE ![1, -1] ∈ segLimit.V := by
    refine Submodule.subset_span ⟨1, by simp, ?_⟩
    ext i
    fin_cases i <;> simp [segPoint]
  have : IsEmpty segLabels.H := inferInstanceAs (IsEmpty (∅ : Finset (Fin 2)))
  have cost (l : E 2) (f) : segData.cellCost segLabels.H segLabels.Y l f =
      ⟪l, toE ![1, -1]⟫ ^ 2 := by
    have e (y : segLabels.H → ℤ) : y ∈ segLabels.Y := mem_singleton.2 (Subsingleton.elim _ _)
    rw [MoveData.cellCost, show segData.moves = {![1, -1]} from rfl, sum_singleton,
      filter_true_of_mem fun y _ => e _, show segLabels.Y = {0} from rfl, sum_singleton]
    congr 1
    have : (0 : segLabels.H → ℤ) + restr segLabels.H ![1, -1] = 0 := Subsingleton.elim _ _
    rw [this, add_sub_cancel_right]
  have hcard : #segLabels.Y = 1 := rfl
  constructor
  · exact ⟨v, 0, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, by
      rw [cost, hp, hcard]; norm_num⟩
  · rintro _ ⟨l, f, hl, rfl⟩
    rw [cost, hp, hcard, ← hl]
    have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (K := segLimit.V) ⟨_, hv⟩ l
    have e : ⟪((segLimit.V.orthogonalProjectionOnto l : segLimit.V) : E 2), toE ![1, -1]⟫ =
        ⟪l, toE ![1, -1]⟫ := this
    rw [e]
    norm_num

/-! ### Figure 1.1

`L = 2 (k + 1) + r` with `r = 0` or `r = 1`. The state `(j, i)` is
`(j, L - j, k + 1 - i, r + 2 i, 2 - r - 2 i)`. -/

/-- The scale. -/
def twoL (r k : ℕ) : ℕ := 2 * (k + 1) + r

/-- The right-hand side. -/
def twoRhs (r k : ℕ) : Fin 3 → ℤ := ![twoL r k, twoL r k, 2]

theorem mem_two {r k : ℕ} {z : Fin 5 → ℤ} : z ∈ twoData.fiber (twoRhs r k) ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ 0 ≤ z 4) ∧
      z 0 + z 1 = twoL r k ∧ 2 * z 2 + z 3 = twoL r k ∧ z 3 + z 4 = 2 := by
  simp [MoveData.mem_fiber, twoData, twoRhs, funext_iff, dotProduct,
    Fin.sum_univ_five, Fin.forall_fin_succ]

/-- The state with column `j` in the layer `i`. -/
def twoState (r k j i : ℕ) (hj : j ≤ twoL r k) (hi : r + 2 * i ≤ 2) :
    twoData.fiber (twoRhs r k) :=
  ⟨![j, twoL r k - j, k + 1 - i, r + 2 * i, 2 - r - 2 * i], mem_two.2 (by
    simp [twoL] at hj ⊢; omega)⟩

theorem exists_twoState {r k : ℕ} (hr : r ≤ 1) (z : twoData.fiber (twoRhs r k)) :
    ∃ j i, ∃ (hj : j ≤ twoL r k) (hi : r + 2 * i ≤ 2), z = twoState r k j i hj hi := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5, h6, h7⟩ := mem_two.1 hz
  have h8 : (z 3).toNat = r + 2 * ((z 3).toNat / 2) := by simp only [twoL] at h6; omega
  refine ⟨(z 0).toNat, (z 3).toNat / 2, by omega, by omega, Subtype.ext (funext fun t => ?_)⟩
  fin_cases t <;> simp [twoState] <;> simp only [twoL] at * <;> push_cast at * <;> omega

theorem two_reach_col {r k i : ℕ} (hi : r + 2 * i ≤ 2) (j : ℕ) (hj : j ≤ twoL r k) :
    (twoData.fiberGraph (twoRhs r k)).Reachable (twoState r k 0 i (Nat.zero_le _) hi)
      (twoState r k j i hj hi) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ?_))
    have : (twoState r k (j + 1) i hj hi).1 - (twoState r k j i (by omega) hi).1 = twoHor := by
      funext t
      fin_cases t <;> simp [twoState, twoHor]
    rw [this]
    simp [twoData]

theorem two_reach (r k j i : ℕ) (hj : j ≤ twoL r k) (hi : r + 2 * i ≤ 2) :
    (twoData.fiberGraph (twoRhs r k)).Reachable
      (twoState r k 0 0 (Nat.zero_le _) (by omega)) (twoState r k j i hj hi) := by
  refine SimpleGraph.Reachable.trans ?_ (two_reach_col hi j hj)
  obtain rfl | ⟨rfl, rfl⟩ : i = 0 ∨ i = 1 ∧ r = 0 := by omega
  · exact .refl _
  · refine SimpleGraph.Adj.reachable (Or.inl ?_)
    have : (twoState 0 k 0 1 (Nat.zero_le _) hi).1 -
        (twoState 0 k 0 0 (Nat.zero_le _) (by omega)).1 = twoVert := by
      funext t
      fin_cases t <;> simp [twoState, twoVert]
    rw [this]
    simp [twoData]

/-- The even (`r = 0`) and the odd (`r = 1`) subsequence. -/
def twoFamily (r : ℕ) (hr : r ≤ 1) : FiberFamily twoData where
  scale := twoL r
  scale_pos k := by simp only [twoL]; omega
  tendsto_scale := tendsto_atTop_mono (fun k => by simp only [twoL, id]; omega) tendsto_id
  rhs := twoRhs r
  finite k := by
    refine (Set.finite_range fun p : Fin (twoL r k + 1) × {i : Fin 2 // r + 2 * i.1 ≤ 2} =>
      (twoState r k p.1 p.2.1 (by omega) p.2.2).1).subset ?_
    intro z hz
    obtain ⟨j, i, hj, hi, h⟩ := exists_twoState hr ⟨z, hz⟩
    exact ⟨(⟨j, by omega⟩, ⟨⟨i, by omega⟩, hi⟩), (congrArg Subtype.val h).symm⟩
  nonempty k := ⟨_, (twoState r k 0 0 (Nat.zero_le _) (by omega)).2⟩
  preconnected k z w := by
    obtain ⟨j, i, hj, hi, rfl⟩ := exists_twoState hr z
    obtain ⟨j', i', hj', hi', rfl⟩ := exists_twoState hr w
    exact (two_reach r k j i hj hi).symm.trans (two_reach r k j' i' hj' hi')

theorem dist_smul_twoHor (t u : ℝ) : dist (t • toE twoHor) (u • toE twoHor) ≤ 2 * |t - u| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  gcongr
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le]
  norm_num [Fin.sum_univ_five, twoHor]

/-- The limit interval. -/
noncomputable def twoLimit (r : ℕ) (hr : r ≤ 1) : ScalingLimit (twoFamily r hr) where
  base k := twoState r k 0 0 (Nat.zero_le _) (by omega)
  K := (fun t : ℝ => t • toE twoHor) '' Set.Icc 0 1
  isCompact := isCompact_Icc.image (by fun_prop)
  nontrivial := by
    refine ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.2 zero_le_one), _,
      Set.mem_image_of_mem _ (Set.right_mem_Icc.2 zero_le_one), fun h => ?_⟩
    simpa [twoHor] using congrArg (fun x : E 5 => x 0) h
  tendsto_hausdorffEDist := by
    have key (k j i : ℕ) (hj : j ≤ twoL r k) (hi : r + 2 * i ≤ 2) :
        dist ((twoL r k : ℝ)⁻¹ • (toE (twoState r k j i hj hi).1 -
          toE (twoState r k 0 0 (Nat.zero_le _) (by omega)).1))
          (((j : ℝ) / twoL r k) • toE twoHor) ≤ 3 / twoL r k := by
      have e : (twoL r k : ℝ)⁻¹ • (toE (twoState r k j i hj hi).1 -
          toE (twoState r k 0 0 (Nat.zero_le _) (by omega)).1) -
          ((j : ℝ) / twoL r k) • toE twoHor = ((i : ℝ) / twoL r k) • toE twoVert := by
        ext t
        fin_cases t <;> simp [twoState, twoHor, twoVert] <;> ring
      have hn : ‖toE twoVert‖ ≤ 3 := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
        norm_num [Fin.sum_univ_five, twoVert]
      have hi1 : (i : ℝ) ≤ 1 := by exact_mod_cast (by omega : i ≤ 1)
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_eq_mul_div]
      gcongr
      nlinarith [norm_nonneg (toE twoVert)]
    have hscale : Tendsto (fun k => (twoL r k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (twoFamily r hr).tendsto_scale
    have hlim : Tendsto (fun k => ENNReal.ofReal (5 / twoL r k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hscale.const_div_atTop 5)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun k => ?_
    have hk : (0 : ℝ) < twoL r k := (twoFamily r hr).scale_cast_pos k
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨j, i, hj, hi, rfl⟩ := exists_twoState hr z
      refine ⟨_, Set.mem_image_of_mem _ (x := (j : ℝ) / twoL r k) ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hk]
        exact_mod_cast hj
      · rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ((key k j i hj hi).trans ?_)
        gcongr
        norm_num
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hle : ⌊t * twoL r k⌋₊ ≤ twoL r k :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hk.le ht1)
      refine ⟨_, ⟨twoState r k _ 0 hle (by omega), rfl⟩, ?_⟩
      rw [edist_dist, dist_comm]
      refine ENNReal.ofReal_le_ofReal ((dist_triangle _ _ _).trans
        ((add_le_add (key k _ 0 hle _) (dist_smul_twoHor _ t)).trans ?_))
      have h1 := Nat.floor_le (mul_nonneg ht0 hk.le)
      have h2 := Nat.lt_floor_add_one (t * twoL r k)
      have h3 : |(⌊t * twoL r k⌋₊ : ℝ) / twoL r k - t| ≤ 1 / twoL r k := by
        rw [abs_sub_comm, abs_of_nonneg, sub_le_iff_le_add, ← add_div, le_div_iff₀ hk]
        · linarith
        · rw [sub_nonneg, div_le_iff₀ hk]
          exact h1
      calc 3 / (twoL r k : ℝ) + 2 * |(⌊t * twoL r k⌋₊ : ℝ) / twoL r k - t|
          ≤ 3 / twoL r k + 2 * (1 / twoL r k) := by gcongr
        _ = 5 / twoL r k := by ring

theorem twoLimit_V (r : ℕ) (hr : r ≤ 1) : (twoLimit r hr).V = twoSpan := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact twoSpan.smul_mem t twoHor_mem
  · rintro _ rfl
    exact Submodule.subset_span ⟨1, by simp, one_smul _ _⟩

/-- The bounded coordinates are `y` and `z`. -/
def twoLabels (r : ℕ) (hr : r ≤ 1) (Y : Finset (twoH → ℤ))
    (hY : ∀ y, y ∈ Y ↔ ∃ i, r + 2 * i ≤ 2 ∧ y = twoPt (r + 2 * i) (2 - r - 2 * i)) :
    BoundedLabels (twoFamily r hr) where
  H := twoH
  bounded t ht := ⟨2, fun k => sup'_le _ _ fun z _ => by
    obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5, h6, h7⟩ := mem_two.1 z.2
    simp only [twoH, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> omega⟩
  diverging t ht := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have h0 := le_coordMax (twoFamily r hr) (k := k)
      (twoState r k 0 0 (Nat.zero_le _) (by omega)) t
    have h1 := le_coordMax (twoFamily r hr) (k := k)
      (twoState r k (twoL r k) 0 le_rfl (by omega)) t
    fin_cases t
    · refine le_trans ?_ h1
      simp [twoState, twoL]; omega
    · refine le_trans ?_ h0
      simp [twoState, twoL]; omega
    · refine le_trans ?_ h0
      simp [twoState]
    · simp [twoH] at ht
    · simp [twoH] at ht
  Y := Y
  shift := 0
  image_eq k := by
    have hrestr (j i hj hi) : restr twoH (twoState r k j i hj hi).1 =
        twoPt (r + 2 * i) (2 - r - 2 * i) := by
      funext ⟨t, ht⟩
      simp only [twoH, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [restr, twoState, twoPt]
    ext y
    simp only [mem_image, mem_univ, true_and, Pi.zero_apply, add_zero, exists_eq_right, hY]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨j, i, hj, hi, rfl⟩ := exists_twoState hr z
      exact ⟨i, hi, hrestr j i hj hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨twoState r k 0 i (Nat.zero_le _) hi, hrestr _ _ _ _⟩

/-- Theorem A for a family of Figure 1.1 whose formula has been evaluated. -/
theorem two_limit (r : ℕ) (hr : r ≤ 1) (Λ : BoundedLabels (twoFamily r hr))
    {s : ℝ} (h : ∀ v : twoSpan, IsLeast (twoData.cellValues twoSpan Λ.H Λ.Y v)
      (s * ⟪(v : E 5), toE twoHor⟫ ^ 2)) (v : (twoLimit r hr).V) :
    Tendsto (fun k => (twoLimit r hr).widthForm k v) atTop
      (𝓝 (s * ⟪(v : E 5), toE twoHor⟫ ^ 2)) := by
  obtain ⟨C, hC, hlim⟩ := Cell.theoremA (twoLimit r hr) Λ
  convert hlim v using 2
  refine IsLeast.unique ?_ (hC.formula v)
  have key : ∀ (V : Submodule ℝ (E 5)) (_ : V = twoSpan) (v : V),
      IsLeast (twoData.cellValues V Λ.H Λ.Y v) (s * ⟪(v : E 5), toE twoHor⟫ ^ 2) := by
    rintro _ rfl v
    exact h v
  exact key _ (twoLimit_V r hr) v

/-- Even `L`: the finite cell minima converge to the speed `5 / 48`. -/
theorem even_limit (v : (twoLimit 0 (Nat.zero_le _)).V) :
    Tendsto (fun k => (twoLimit 0 (Nat.zero_le _)).widthForm k v) atTop
      (𝓝 (5 / 48 * ⟪(v : E 5), toE twoHor⟫ ^ 2)) :=
  two_limit 0 (Nat.zero_le _) (twoLabels 0 (Nat.zero_le _) {twoPt 0 2, twoPt 2 0} fun y => by
    rw [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
    · rintro ⟨i, hi, rfl⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · left; norm_num
      · right; norm_num) even_speed v

/-- Odd `L`: the finite cell minima converge to the speed `1 / 12`. -/
theorem odd_limit (v : (twoLimit 1 le_rfl).V) :
    Tendsto (fun k => (twoLimit 1 le_rfl).widthForm k v) atTop
      (𝓝 (1 / 12 * ⟪(v : E 5), toE twoHor⟫ ^ 2)) :=
  two_limit 1 le_rfl (twoLabels 1 le_rfl {twoPt 1 1} fun y => by
    rw [mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, by norm_num, by norm_num⟩
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = 0 := by omega
      norm_num) odd_speed v

end ReflectedFiber.Test
