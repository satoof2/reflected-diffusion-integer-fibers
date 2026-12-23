module

public import ReflectedFiber.Core
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Distances and local paths in a fiber

Uniform estimates of `paper/geometry.tex` for the types of `ReflectedFiber.Core`:

* `local_replacement`: `le:replace`.
* `exists_conformal_list`, `conformal_rounding`: `le:conf` and the rounding of a segment.
* `common_clock`: `le:tube`.
* `family_dist`, `family_dist_scaled`: the distance comparison of `th:geo`, in the maximum norm and
  in the Euclidean norm of the scaled fiber.
* `eventually_nontrivial`: for large `k` the fiber has two points.

* `coord_doubling`, `graph_doubling`: volume doubling in the maximum norm and in the graph distance.
* `volume_growth`, `exists_net`: polynomial growth and coverings with bounded overlap, `le:pack`.
* `sum_pairs_le`: the count of traversals of paths with a common clock.
* `local_poincare_edgeSum`: the local Poincaré inequality with the ball of twice the radius.

Every constant is quantified before the right-hand side, the family and `k`, so it depends on
`D = (A, 𝓑)` only.

The Poincaré inequality is first proved for pairs at distance at most `3 a`, where `a = r / K`. The
paths of such pairs stay in the ball of radius `2 r`. Averages over balls of radius `a` are then
compared along a shortest path to the center. This replaces the finite net of centers in the paper.

## Relation to FiberMix

Everything here is proved from `Core` and mathlib. FiberMix is not imported: its files are not
modules, and a `module` cannot import them. A separate file without the `module` header can import
both. There `fiberGraph_eq_of_adj` identifies the two graphs, `supAbs` and `moveBound` have the
defining formulas of `FiberMix.maxAbs` and `FiberMix.L`, and `eventually_nontrivial` supplies the
hypothesis `Nontrivial` of `FiberMix.Slice`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace ReflectedFiber.Geometry

variable {m n : ℕ}

/-! ### The maximum norm -/

/-- The maximum norm of an integer vector as a natural number. -/
def supAbs (z : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (z i).natAbs

theorem supAbs_le_iff {z : Fin n → ℤ} {r : ℕ} : supAbs z ≤ r ↔ ∀ i, |z i| ≤ r := by
  simp only [supAbs, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff]
  exact forall_congr' fun i => by rw [Int.abs_eq_natAbs]; omega

theorem abs_le_supAbs (z : Fin n → ℤ) (i : Fin n) : |z i| ≤ supAbs z := supAbs_le_iff.1 le_rfl i

theorem supAbs_neg (z : Fin n → ℤ) : supAbs (-z) = supAbs z := by simp [supAbs]

theorem supAbs_sub_comm (x y : Fin n → ℤ) : supAbs (x - y) = supAbs (y - x) := by
  rw [← supAbs_neg, neg_sub]

theorem supAbs_add_le (x y : Fin n → ℤ) : supAbs (x + y) ≤ supAbs x + supAbs y :=
  supAbs_le_iff.2 fun i => by
    have := abs_add_le (x i) (y i)
    have := abs_le_supAbs x i
    have := abs_le_supAbs y i
    push_cast
    simp only [Pi.add_apply]
    omega

theorem supAbs_pos {z : Fin n → ℤ} (hz : z ≠ 0) : 0 < supAbs z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have := abs_le_supAbs z i
  have := abs_pos.2 hi
  omega

/-- `supAbs` is the norm of `Fin n → ℤ` in mathlib. -/
theorem norm_eq_supAbs (z : Fin n → ℤ) : ‖z‖ = supAbs z := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_) ?_
  · rw [Int.norm_eq_abs]
    exact_mod_cast abs_le_supAbs z i
  · have h : supAbs z ≤ ⌊‖z‖⌋₊ := supAbs_le_iff.2 fun i => by
      have h := norm_le_pi_norm z i
      rw [Int.norm_eq_abs] at h
      have : (z i).natAbs ≤ ⌊‖z‖⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h)
      rw [Int.abs_eq_natAbs]
      omega
    exact (Nat.cast_le.2 h).trans (Nat.floor_le (norm_nonneg z))

theorem supAbs_le_norm_toE (z : Fin n → ℤ) : (supAbs z : ℝ) ≤ ‖toE z‖ := by
  rw [← norm_eq_supAbs, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h := PiLp.norm_apply_le (toE z) i
  rwa [toE_apply, Real.norm_eq_abs, ← Int.norm_eq_abs] at h

theorem norm_toE_le (z : Fin n → ℤ) : ‖toE z‖ ≤ √n * supAbs z := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (Nat.cast_nonneg (supAbs z)),
    ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ ((supAbs z : ℝ) ^ 2) fun i _ => ?_).trans
    (by simp))
  rw [toE_apply, Real.norm_eq_abs]
  gcongr
  exact_mod_cast abs_le_supAbs z i

theorem toE_sub (x y : Fin n → ℤ) : toE (x - y) = toE x - toE y := by
  ext i; simp

/-- The largest maximum norm of a move, called `L` in `paper/geometry.tex`. -/
def moveBound (D : MoveData m n) : ℕ := D.moves.sup supAbs

variable {D : MoveData m n} {b : Fin m → ℤ}

/-! ### Comparison with another presentation of the graph -/

/-- A graph on the fiber whose edges are the signed moves is `D.fiberGraph b`. -/
theorem fiberGraph_eq_of_adj {G : SimpleGraph (D.fiber b)}
    (h : ∀ x y, G.Adj x y ↔ y.1 - x.1 ∈ D.moves ∨ -(y.1 - x.1) ∈ D.moves) :
    D.fiberGraph b = G := by
  ext x y
  rw [h, D.fiberGraph_adj, neg_sub]

/-! ### Walks move slowly -/

theorem supAbs_sub_le_of_adj {x y : D.fiber b} (h : (D.fiberGraph b).Adj x y) :
    supAbs (x.1 - y.1) ≤ moveBound D := by
  rcases h with h | h
  · rw [supAbs_sub_comm]
    exact Finset.le_sup (f := supAbs) h
  · exact Finset.le_sup (f := supAbs) h

theorem supAbs_sub_le_length {x y : D.fiber b} (w : (D.fiberGraph b).Walk x y) :
    supAbs (x.1 - y.1) ≤ moveBound D * w.length := by
  induction w with
  | nil => simp [supAbs]
  | @cons x y z h w ih =>
    have e : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by abel
    rw [e, SimpleGraph.Walk.length_cons, mul_add_one]
    have := supAbs_add_le (x.1 - y.1) (y.1 - z.1)
    have := supAbs_sub_le_of_adj h
    omega

theorem supAbs_sub_le_of_mem_support {x y z : D.fiber b} (w : (D.fiberGraph b).Walk x y)
    (hz : z ∈ w.support) : supAbs (x.1 - z.1) ≤ moveBound D * w.length := by
  classical
  exact (supAbs_sub_le_length (w.takeUntil z hz)).trans
    (Nat.mul_le_mul_left _ (w.length_takeUntil_le_length hz))

/-- The lower half of the distance comparison. -/
theorem supAbs_sub_le_dist {x y : D.fiber b} (h : (D.fiberGraph b).Reachable x y) :
    supAbs (x.1 - y.1) ≤ moveBound D * (D.fiberGraph b).dist x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  exact hw ▸ supAbs_sub_le_length w

/-! ### Local replacement -/

/-- Translation by a nonnegative vector, from one fiber to another. -/
def shift (D : MoveData m n) {b c : Fin m → ℤ} (v : Fin n → ℤ) (hv : 0 ≤ v)
    (hc : c = b + D.A.mulVec v) : D.fiberGraph b →g D.fiberGraph c where
  toFun x := ⟨x.1 + v, add_nonneg x.2.1 hv, by rw [Matrix.mulVec_add, x.2.2, hc]⟩
  map_rel' {x y} h := by
    simpa only [D.fiberGraph_adj, add_sub_add_right_eq_sub] using h

theorem isPWO_nonneg : {u : Fin n → ℤ | 0 ≤ u}.IsPWO := by
  have h : (univ : Set (Fin n → ℕ)).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
  refine (h.image_of_monotone (f := fun u i => (u i : ℤ)) fun u v huv i => ?_).mono fun u hu => ?_
  · exact Int.ofNat_le.2 (huv i)
  · exact ⟨fun i => (u i).toNat, mem_univ _, funext fun i => Int.toNat_of_nonneg (hu i)⟩

/-- One displacement: finitely many minimal starts bound the distance at every start. -/
theorem exists_dist_le_of_sub_eq (D : MoveData m n) (h : Fin n → ℤ) :
    ∃ T : ℕ, ∀ (b : Fin m → ℤ) (x y : D.fiber b), y.1 - x.1 = h →
      (D.fiberGraph b).Reachable x y → (D.fiberGraph b).dist x y ≤ T := by
  classical
  let S : Set (Fin n → ℤ) := {u | ∃ (b : Fin m → ℤ) (x y : D.fiber b), x.1 = u ∧ y.1 - x.1 = h ∧
    (D.fiberGraph b).Reachable x y}
  have hS : S.IsPWO := isPWO_nonneg.mono fun u ⟨_, x, _, hx, _⟩ => hx ▸ x.2.1
  have hfin : {u | Minimal (· ∈ S) u}.Finite :=
    (setOfPred_minimal_antichain (· ∈ S)).finite_of_partiallyWellOrderedOn
      (hS.mono fun u hu => hu.prop)
  have key : ∀ u ∈ S, ∃ N : ℕ, ∀ (b : Fin m → ℤ) (x y : D.fiber b), u ≤ x.1 → y.1 - x.1 = h →
      (D.fiberGraph b).dist x y ≤ N := by
    rintro u ⟨b, x, y, rfl, hxy, hr⟩
    refine ⟨(D.fiberGraph b).dist x y, fun c x' y' hx hxy' => ?_⟩
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    let φ := shift D (b := b) (c := c) (x'.1 - x.1) (sub_nonneg.2 hx) (by
      rw [Matrix.mulVec_sub, x.2.2, x'.2.2]; abel)
    have e1 : φ x = x' := Subtype.ext (add_sub_cancel x.1 x'.1)
    have e2 : φ y = y' := Subtype.ext (by
      change y.1 + (x'.1 - x.1) = y'.1
      rw [sub_eq_iff_eq_add.1 hxy', ← hxy]; abel)
    have := SimpleGraph.dist_le (w.map φ)
    rwa [SimpleGraph.Walk.length_map, hw, e1, e2] at this
  choose! N hN using key
  refine ⟨hfin.toFinset.sup N, fun b x y hxy hr => ?_⟩
  obtain ⟨u, hu, hmin⟩ := hS.exists_le_minimal (show x.1 ∈ S from ⟨b, x, y, rfl, hxy, hr⟩)
  exact (hN u hmin.prop b x y hu hxy).trans (Finset.le_sup (f := N) (hfin.mem_toFinset.2 hmin))

/-- **Local replacement**, `le:replace`. The bound depends on `D` and `J` only. -/
theorem local_replacement (D : MoveData m n) (J : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ (b : Fin m → ℤ) (x y : D.fiber b), supAbs (x.1 - y.1) ≤ J →
      (D.fiberGraph b).Reachable x y → ∃ w : (D.fiberGraph b).Walk x y, w.length ≤ T ∧
        ∀ z ∈ w.support, supAbs (x.1 - z.1) ≤ moveBound D * T := by
  classical
  choose T hT using exists_dist_le_of_sub_eq D
  let I : Finset (Fin n → ℤ) := Finset.Icc (fun _ => -(J : ℤ)) fun _ => (J : ℤ)
  refine ⟨I.sup T + 1, Nat.le_add_left _ _, fun b x y hxy hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hI : y.1 - x.1 ∈ I := by
    have h := supAbs_le_iff.1 (supAbs_sub_comm x.1 y.1 ▸ hxy)
    exact Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  have hl : w.length ≤ I.sup T + 1 := by
    rw [hw]
    exact ((hT _ b x y rfl hr).trans (Finset.le_sup hI)).trans (Nat.le_succ _)
  exact ⟨w, hl, fun z hz =>
    (supAbs_sub_le_of_mem_support w hz).trans (Nat.mul_le_mul_left _ hl)⟩

/-! ### Conformal decomposition and rounding -/

/-- `g` is conformal to `w`: every coordinate of `g` lies between `0` and that of `w`. -/
def Conformal (g w : Fin n → ℤ) : Prop := ∀ i, (0 ≤ g i ∧ g i ≤ w i) ∨ (w i ≤ g i ∧ g i ≤ 0)

/-- Positive and negative parts; conformality is the product order on them. -/
def parts (w : Fin n → ℤ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => (w i).toNat, fun i => (-w i).toNat)

theorem conformal_iff {g w : Fin n → ℤ} : Conformal g w ↔ parts g ≤ parts w := by
  simp only [Conformal, parts, Prod.mk_le_mk, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by omega

theorem parts_injective : Function.Injective (parts (n := n)) := fun g w h => funext fun i => by
  have h1 := congrFun (congrArg Prod.fst h) i
  have h2 := congrFun (congrArg Prod.snd h) i
  simp only [parts] at h1 h2
  omega

/-- `le:conf`: a finite list generates every integer kernel vector conformally. -/
theorem exists_conformal_list (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ G : Finset (Fin n → ℤ), (∀ g ∈ G, A.mulVec g = 0) ∧
      ∀ w, A.mulVec w = 0 → ∃ c : (Fin n → ℤ) → ℕ, w = ∑ g ∈ G, (c g : ℤ) • g ∧
        ∀ g ∈ G, c g ≠ 0 → Conformal g w := by
  classical
  let S : Set ((Fin n → ℕ) × (Fin n → ℕ)) := parts '' {w | A.mulVec w = 0 ∧ w ≠ 0}
  have hS : S.IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
  have hfin : {u | Minimal (· ∈ S) u}.Finite :=
    (setOfPred_minimal_antichain (· ∈ S)).finite_of_partiallyWellOrderedOn
      (hS.mono fun u hu => hu.prop)
  have hG := hfin.preimage (f := parts) parts_injective.injOn
  have mem {g} : g ∈ hG.toFinset ↔ Minimal (· ∈ S) (parts g) := by simp
  have ker {g} (hg : g ∈ hG.toFinset) : A.mulVec g = 0 ∧ g ≠ 0 := by
    obtain ⟨g', hg', e⟩ := (mem.1 hg).prop
    exact parts_injective e ▸ hg'
  refine ⟨hG.toFinset, fun g hg => (ker hg).1, fun w => ?_⟩
  induction hN : ∑ i, (w i).natAbs using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    intro hw
    by_cases h0 : w = 0
    · exact ⟨0, by simp [h0], fun g _ h => (h rfl).elim⟩
    obtain ⟨u, hu, hmin⟩ := hS.exists_le_minimal (mem_image_of_mem parts ⟨hw, h0⟩)
    obtain ⟨g, -, rfl⟩ := hmin.prop
    have hg : g ∈ hG.toFinset := mem.2 hmin
    have hgw : Conformal g w := conformal_iff.2 hu
    have hsub : Conformal (w - g) w := fun i => by
      have := hgw i
      simp only [Pi.sub_apply]
      omega
    have hlt : ∑ i, ((w - g) i).natAbs < N := by
      rw [← hN]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (ker hg).2
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · have := hgw i
        simp only [Pi.sub_apply]
        omega
      · have := hgw j
        simp only [Pi.sub_apply, Pi.zero_apply] at hj ⊢
        omega
    obtain ⟨c, hc, hconf⟩ := ih _ hlt (w - g) rfl (by
      rw [Matrix.mulVec_sub, hw, (ker hg).1, sub_zero])
    refine ⟨fun g' => c g' + if g' = g then 1 else 0, ?_, fun g' hg' h => ?_⟩
    · simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_smul, ite_smul,
        one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hg, ite_true, ← hc,
        sub_add_cancel]
    · by_cases e : g' = g
      · exact e ▸ hgw
      · have h1 := hconf g' hg' (by simpa [e] using h)
        exact conformal_iff.2 ((conformal_iff.1 h1).trans (conformal_iff.1 hsub))

/-- Rounding of a segment inside a fiber. The error depends on `D` only. No connectivity is used. -/
theorem conformal_rounding (D : MoveData m n) :
    ∃ J₀ : ℕ, ∀ (b : Fin m → ℤ) (x y : D.fiber b), ∃ z : Icc (0 : ℝ) 1 → D.fiber b,
      z 0 = x ∧ z 1 = y ∧ ∀ (t : Icc (0 : ℝ) 1) (i : Fin n),
        |((z t).1 i : ℝ) - ((1 - t) * x.1 i + t * y.1 i)| ≤ J₀ := by
  obtain ⟨G, hG, hdec⟩ := exists_conformal_list D.A
  refine ⟨∑ g ∈ G, supAbs g, fun b x y => ?_⟩
  obtain ⟨c, hc, hconf⟩ := hdec (y.1 - x.1) (by rw [Matrix.mulVec_sub, x.2.2, y.2.2, sub_self])
  have hci (i : Fin n) : y.1 i - x.1 i = ∑ g ∈ G, (c g : ℤ) * g i := by
    have := congrFun hc i
    simpa using this
  let z (t : ℝ) : Fin n → ℤ := x.1 + ∑ g ∈ G, ⌊t * c g⌋ • g
  have hz (t : ℝ) (i : Fin n) : z t i = x.1 i + ∑ g ∈ G, ⌊t * c g⌋ * g i := by simp [z]
  have hmem (t : Icc (0 : ℝ) 1) : z t ∈ D.fiber b := by
    refine ⟨fun i => ?_, ?_⟩
    · have hx : 0 ≤ x.1 i := x.2.1 i
      have hy : 0 ≤ y.1 i := y.2.1 i
      have f0 (g) : 0 ≤ ⌊(t : ℝ) * c g⌋ := Int.floor_nonneg.2 (mul_nonneg t.2.1 (Nat.cast_nonneg _))
      have f1 (g) : ⌊(t : ℝ) * c g⌋ ≤ c g := by
        have : (t : ℝ) * c g ≤ ((c g : ℤ) : ℝ) := by
          rw [Int.cast_natCast]
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2
        exact_mod_cast (Int.floor_le _).trans this
      change (0 : ℤ) ≤ z t i
      rw [hz]
      rcases le_total 0 (y.1 i - x.1 i) with h | h
      · refine add_nonneg hx (Finset.sum_nonneg fun g hg => ?_)
        by_cases h0 : c g = 0
        · simp [h0]
        · have := hconf g hg h0 i
          simp only [Pi.sub_apply] at this
          exact mul_nonneg (f0 g) (by omega)
      · have : ∑ g ∈ G, (c g : ℤ) * g i ≤ ∑ g ∈ G, ⌊(t : ℝ) * c g⌋ * g i :=
          Finset.sum_le_sum fun g hg => by
            by_cases h0 : c g = 0
            · simp [h0]
            · have := hconf g hg h0 i
              simp only [Pi.sub_apply] at this
              exact mul_le_mul_of_nonpos_right (f1 g) (by omega)
        have := hci i
        omega
    · simp only [z, Matrix.mulVec_add, x.2.2, Matrix.mulVec_sum, Matrix.mulVec_smul]
      rw [Finset.sum_eq_zero fun g hg => by rw [hG g hg, smul_zero], add_zero]
  refine ⟨fun t => ⟨z t, hmem t⟩, Subtype.ext ?_, Subtype.ext ?_, fun t i => ?_⟩
  · funext i; simp [hz]
  · funext i
    have := hci i
    simp only [hz, Icc.coe_one, one_mul, Int.floor_natCast]
    omega
  · have e : ((z t i : ℤ) : ℝ) - ((1 - t) * x.1 i + t * y.1 i) =
        ∑ g ∈ G, ((⌊(t : ℝ) * c g⌋ : ℝ) - t * c g) * g i := by
      have h := congrArg (Int.cast (R := ℝ)) (hci i)
      push_cast at h
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← h, hz]
      push_cast
      ring
    change |((z t i : ℤ) : ℝ) - _| ≤ _
    rw [e, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    have h1 : |(⌊(t : ℝ) * c g⌋ : ℝ) - t * c g| ≤ 1 := by
      have := Int.floor_le ((t : ℝ) * c g)
      have := Int.lt_floor_add_one ((t : ℝ) * c g)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |(g i : ℝ)| ≤ supAbs g := by exact_mod_cast abs_le_supAbs g i
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- `le:tube`: paths along a segment with a common clock. The number `q` of blocks may be any
positive integer at least `supAbs (x - y)`; `J₀` and `T` depend on `D` only. -/
theorem common_clock (D : MoveData m n) :
    ∃ J₀ T : ℕ, 1 ≤ T ∧ ∀ (b : Fin m → ℤ), (D.fiberGraph b).Preconnected →
      ∀ (x y : D.fiber b) (q : ℕ), 0 < q → supAbs (x.1 - y.1) ≤ q →
      ∃ z : ℕ → D.fiber b, z 0 = x ∧ z q = y ∧ ∀ i < q,
        ∃ w : (D.fiberGraph b).Walk (z i) (z (i + 1)), w.length ≤ T ∧
          ∀ v ∈ w.support, ∀ j, |(v.1 j : ℝ) -
            ((1 - (i : ℝ) / q) * x.1 j + (i : ℝ) / q * y.1 j)| ≤ J₀ + moveBound D * T := by
  obtain ⟨J₀, hJ⟩ := conformal_rounding D
  obtain ⟨T, hT1, hT⟩ := local_replacement D (1 + 2 * J₀)
  refine ⟨J₀, T, hT1, fun b hb x y q hq hxy => ?_⟩
  obtain ⟨ζ, h0, h1, hζ⟩ := hJ b x y
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  let u (i : ℕ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one ((i : ℝ) / q)
  have hu {i : ℕ} (hi : i ≤ q) : (u i : ℝ) = i / q := by
    have : (i : ℝ) / q ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hq').2 (Nat.cast_le.2 hi)⟩
    simp only [u, projIcc_of_mem _ this]
  have e0 : u 0 = 0 := Subtype.ext (by rw [hu hq.le]; simp)
  have e1 : u q = 1 := Subtype.ext (by rw [hu le_rfl, div_self hq'.ne']; rfl)
  refine ⟨fun i => ζ (u i), by simp only [e0, h0], by simp only [e1, h1], fun i hi => ?_⟩
  have hstep : supAbs ((ζ (u i)).1 - (ζ (u (i + 1))).1) ≤ 1 + 2 * J₀ := supAbs_le_iff.2 fun j => by
    have a1 := abs_le.1 (hζ (u i) j)
    have a2 := abs_le.1 (hζ (u (i + 1)) j)
    rw [hu hi.le] at a1
    rw [hu (Nat.succ_le_of_lt hi)] at a2
    have a3 : |((x.1 j : ℝ) - y.1 j) / q| ≤ 1 := by
      rw [abs_div, abs_of_pos hq', div_le_one hq']
      have := (abs_le_supAbs (x.1 - y.1) j).trans (Int.ofNat_le.2 hxy)
      exact_mod_cast this
    have a4 := abs_le.1 a3
    have e : ((1 - (i : ℝ) / q) * x.1 j + (i : ℝ) / q * y.1 j) -
        ((1 - ((i + 1 : ℕ) : ℝ) / q) * x.1 j + ((i + 1 : ℕ) : ℝ) / q * y.1 j) =
        ((x.1 j : ℝ) - y.1 j) / q := by
      push_cast
      ring
    have : |((ζ (u i)).1 j : ℝ) - (ζ (u (i + 1))).1 j| ≤ 1 + 2 * J₀ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this
  obtain ⟨w, hw, hs⟩ := hT b _ _ hstep (hb _ _)
  refine ⟨w, hw, fun v hv j => ?_⟩
  have a1 := hζ (u i) j
  rw [hu hi.le] at a1
  have a2 : |(v.1 j : ℝ) - (ζ (u i)).1 j| ≤ moveBound D * T := by
    have := (abs_le_supAbs ((ζ (u i)).1 - v.1) j).trans (Int.ofNat_le.2 (hs v hv))
    rw [abs_sub_comm]
    exact_mod_cast this
  exact (abs_sub_le _ ((ζ (u i)).1 j : ℝ) _).trans (by linarith)

/-- Steps of length at most `T` add up. -/
theorem dist_le_mul_of_steps (hc : (D.fiberGraph b).Connected) (z : ℕ → D.fiber b) {T q : ℕ}
    (hz : ∀ i < q, (D.fiberGraph b).dist (z i) (z (i + 1)) ≤ T) :
    ∀ i ≤ q, (D.fiberGraph b).dist (z 0) (z i) ≤ T * i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h2 := hc.dist_triangle (u := z 0) (v := z i) (w := z (i + 1))
    have h3 := hz i hi
    have h4 := ih (Nat.le_of_succ_le hi)
    rw [mul_add_one]
    omega

/-- The upper half of the distance comparison. -/
theorem exists_dist_le (D : MoveData m n) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (b : Fin m → ℤ), (D.fiberGraph b).Preconnected → ∀ x y : D.fiber b,
      (D.fiberGraph b).dist x y ≤ H * supAbs (x.1 - y.1) := by
  obtain ⟨_, T, hT1, hT⟩ := common_clock D
  refine ⟨T, hT1, fun b hb x y => ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  have hc : (D.fiberGraph b).Connected := { preconnected := hb, nonempty := ⟨x⟩ }
  obtain ⟨z, h0, h1, hz⟩ := hT b hb x y _
    (supAbs_pos (sub_ne_zero.2 fun h => hxy (Subtype.ext h))) le_rfl
  have h := dist_le_mul_of_steps hc z (T := T) (fun i hi => by
    obtain ⟨w, hw, -⟩ := hz i hi
    exact (SimpleGraph.dist_le w).trans hw) _ le_rfl
  rwa [h0, h1] at h

/-! ### Counting states in a box -/

/-- The number of integer points of `[-R, R]ⁿ`. -/
def boxCard (n R : ℕ) : ℕ := (Finset.Icc (fun _ : Fin n => -(R : ℤ)) fun _ => (R : ℤ)).card

theorem card_le_boxCard (s : Finset (D.fiber b)) (R : ℕ)
    (h : ∀ x ∈ s, ∀ y ∈ s, supAbs (x.1 - y.1) ≤ R) : s.card ≤ boxCard n R := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  refine Finset.card_le_card_of_injOn (fun x => x.1 - y.1) (fun x hx => ?_) fun x _ x' _ e =>
    Subtype.ext (sub_left_injective (b := y.1) e)
  have h' := supAbs_le_iff.1 (h x hx y hy)
  exact Finset.mem_coe.2 (Finset.mem_Icc.2
    ⟨fun i => (abs_le.1 (h' i)).1, fun i => (abs_le.1 (h' i)).2⟩)

section Balls

variable [Fintype (D.fiber b)]

open Classical in
/-- The closed ball of the maximum norm, called `U` in `paper/geometry.tex`. -/
noncomputable def coordBall (x : D.fiber b) (r : ℝ) : Finset (D.fiber b) :=
  Finset.univ.filter fun y => (supAbs (x.1 - y.1) : ℝ) ≤ r

open Classical in
/-- The closed ball of the graph distance, called `Q` in `paper/geometry.tex`. -/
noncomputable def graphBall (x : D.fiber b) (r : ℝ) : Finset (D.fiber b) :=
  Finset.univ.filter fun y => ((D.fiberGraph b).dist x y : ℝ) ≤ r

theorem mem_coordBall {x y : D.fiber b} {r : ℝ} :
    y ∈ coordBall x r ↔ (supAbs (x.1 - y.1) : ℝ) ≤ r := by simp [coordBall]

theorem mem_graphBall {x y : D.fiber b} {r : ℝ} :
    y ∈ graphBall x r ↔ ((D.fiberGraph b).dist x y : ℝ) ≤ r := by simp [graphBall]

theorem self_mem_graphBall (x : D.fiber b) {r : ℝ} (hr : 0 ≤ r) : x ∈ graphBall x r := by
  simpa [mem_graphBall] using hr

omit [Fintype (D.fiber b)] in
theorem supAbs_sub_le_add {x y z : D.fiber b} {r s : ℝ} (h : (supAbs (x.1 - y.1) : ℝ) ≤ r)
    (h' : (supAbs (x.1 - z.1) : ℝ) ≤ s) : (supAbs (y.1 - z.1) : ℝ) ≤ r + s := by
  have h1 := supAbs_add_le (y.1 - x.1) (x.1 - z.1)
  rw [sub_add_sub_cancel, supAbs_sub_comm y.1 x.1] at h1
  have : (supAbs (y.1 - z.1) : ℝ) ≤ supAbs (x.1 - y.1) + supAbs (x.1 - z.1) := by exact_mod_cast h1
  linarith

end Balls

/-! ### Volume doubling -/

/-- Doubling for coordinate balls by contraction to the center. No connectivity is used. -/
theorem coord_doubling (D : MoveData m n) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)] (x : D.fiber b) (r : ℝ), 0 < r →
      (coordBall x (2 * r)).card ≤ C * (coordBall x r).card := by
  classical
  obtain ⟨J₀, hJ⟩ := conformal_rounding D
  refine ⟨boxCard n (8 * J₀) + 1, Nat.le_add_left _ _, fun b _ x r hr => ?_⟩
  have hx : x ∈ coordBall x r := by
    rw [mem_coordBall, ← norm_eq_supAbs, sub_self, norm_zero]
    exact hr.le
  by_cases hrJ : r < 2 * J₀
  · have h1 : (coordBall x (2 * r)).card ≤ boxCard n (8 * J₀) :=
      card_le_boxCard _ _ fun y hy z hz => by
        have := supAbs_sub_le_add (mem_coordBall.1 hy) (mem_coordBall.1 hz)
        have h2 : (supAbs (y.1 - z.1) : ℝ) ≤ (8 * J₀ : ℕ) := by push_cast; linarith
        exact_mod_cast h2
    have h2 : 1 ≤ (coordBall x r).card := Finset.card_pos.2 ⟨x, hx⟩
    calc _ ≤ (boxCard n (8 * J₀) + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  push Not at hrJ
  choose ζ _ _ hζ using hJ b x
  let t : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  refine (Finset.card_le_mul_card_image_of_maps_to (f := fun y => ζ y t) (t := coordBall x r)
    (fun y hy => ?_) (boxCard n (8 * J₀)) fun z _ => ?_).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · have hy' := mem_coordBall.1 hy
    refine mem_coordBall.2 ?_
    rw [← norm_eq_supAbs, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    have h1 := abs_le.1 (hζ y t i)
    have h2 : |(x.1 i : ℝ) - y.1 i| ≤ 2 * r := by
      refine le_trans ?_ hy'
      exact_mod_cast abs_le_supAbs (x.1 - y.1) i
    have h3 := abs_le.1 h2
    simp only [t] at h1
    rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine card_le_boxCard _ _ fun y hy y' hy' => supAbs_le_iff.2 fun i => ?_
    have h1 := abs_le.1 (hζ y t i)
    have h2 := abs_le.1 (hζ y' t i)
    rw [(Finset.mem_filter.1 hy).2] at h1
    rw [(Finset.mem_filter.1 hy').2] at h2
    simp only [t] at h1 h2
    have : |(y.1 i : ℝ) - y'.1 i| ≤ 8 * J₀ := abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this

/-- Repeated doubling for graph balls, from one step. -/
theorem card_graphBall_two_pow [Fintype (D.fiber b)] {C : ℕ}
    (h : ∀ (x : D.fiber b) (r : ℝ), 0 < r → (graphBall x (2 * r)).card ≤ C * (graphBall x r).card)
    (x : D.fiber b) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (graphBall x (2 ^ j * r)).card ≤ C ^ j * (graphBall x r).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (h x _ (by positivity)).trans (Nat.mul_le_mul_left _ ih)

/-- **Volume doubling**, second display of `th:geo`. -/
theorem graph_doubling (D : MoveData m n) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)], (D.fiberGraph b).Preconnected →
      ∀ (x : D.fiber b) (r : ℝ), 0 < r →
        (graphBall x (2 * r)).card ≤ C * (graphBall x r).card := by
  obtain ⟨C, hC, hU⟩ := coord_doubling D
  obtain ⟨H, hH, hd⟩ := exists_dist_le D
  let j := 2 * moveBound D * H
  refine ⟨C ^ j, Nat.one_le_pow _ _ hC, fun b _ hb x r hr => ?_⟩
  have iter (s : ℝ) (hs : 0 < s) (i : ℕ) :
      (coordBall x (2 ^ i * s)).card ≤ C ^ i * (coordBall x s).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (hU b x _ (by positivity)).trans (Nat.mul_le_mul_left _ ih)
  have hH' : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have hj : (2 * moveBound D * H : ℝ) ≤ 2 ^ j := by
    have : ((2 * moveBound D * H : ℕ) : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact_mod_cast this
  have h1 : graphBall x (2 * r) ⊆ coordBall x (2 ^ j * (r / H)) := fun y hy => by
    have h2 : (supAbs (x.1 - y.1) : ℝ) ≤ moveBound D * (D.fiberGraph b).dist x y := by
      exact_mod_cast supAbs_sub_le_dist (hb x y)
    refine mem_coordBall.2 (h2.trans ?_)
    calc (moveBound D * (D.fiberGraph b).dist x y : ℝ) ≤ moveBound D * (2 * r) := by
          gcongr; exact mem_graphBall.1 hy
      _ = 2 * moveBound D * H * (r / H) := by field_simp
      _ ≤ _ := by gcongr
  have h2 : coordBall x (r / H) ⊆ graphBall x r := fun y hy => by
    have h3 : ((D.fiberGraph b).dist x y : ℝ) ≤ H * supAbs (x.1 - y.1) := by
      exact_mod_cast hd b hb x y
    refine mem_graphBall.2 (h3.trans ?_)
    calc (H * supAbs (x.1 - y.1) : ℝ) ≤ H * (r / H) := by gcongr; exact mem_coordBall.1 hy
      _ = r := by field_simp
  calc _ ≤ _ := Finset.card_le_card h1
    _ ≤ _ := iter _ (by positivity) j
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card h2)

/-- Polynomial growth of volume, with an exponent that need not be a dimension. -/
theorem volume_growth (D : MoveData m n) :
    ∃ C γ : ℕ, 1 ≤ C ∧ ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)], (D.fiberGraph b).Preconnected →
      ∀ (x : D.fiber b) (r a : ℝ), 0 < r → 1 ≤ a →
        ((graphBall x (a * r)).card : ℝ) ≤ C * a ^ γ * (graphBall x r).card := by
  obtain ⟨C, hC, h⟩ := graph_doubling D
  refine ⟨C, C, hC, fun b _ hb x r a hr ha => ?_⟩
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ha one_lt_two
  have h1 : (graphBall x (a * r)).card ≤ C ^ (j + 1) * (graphBall x r).card :=
    (Finset.card_le_card fun y hy => mem_graphBall.2 ((mem_graphBall.1 hy).trans
      (by gcongr))).trans (card_graphBall_two_pow (h b hb) x hr (j + 1))
  have h2 : (C : ℝ) ^ (j + 1) ≤ C * a ^ C := by
    have h3 : (C : ℝ) ≤ 2 ^ C := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (C : ℝ) ^ (j + 1) = C * C ^ j := pow_succ' _ _
      _ ≤ C * (2 ^ C) ^ j := by gcongr
      _ = C * (2 ^ j) ^ C := by rw [← pow_mul, ← pow_mul, mul_comm C j]
      _ ≤ C * a ^ C := by gcongr
  calc _ ≤ (C : ℝ) ^ (j + 1) * (graphBall x r).card := by exact_mod_cast h1
    _ ≤ _ := by gcongr

/-- `le:pack`: a separated set of centers whose balls of radius `r` cover the fiber, while a state
lies in a bounded number of the balls of radius `2 r`. -/
theorem exists_net (D : MoveData m n) :
    ∃ C : ℕ, ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)], (D.fiberGraph b).Preconnected →
      ∀ r : ℝ, 0 < r → ∃ s : Finset (D.fiber b),
        (∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → r < (D.fiberGraph b).dist c c') ∧
        (∀ x, ∃ c ∈ s, x ∈ graphBall c r) ∧
        ∀ (x : D.fiber b) (t : Finset (D.fiber b)), t ⊆ s → (∀ c ∈ t, x ∈ graphBall c (2 * r)) →
          t.card ≤ C := by
  classical
  obtain ⟨C, hC, h⟩ := graph_doubling D
  refine ⟨C ^ 4, fun b _ hb r hr => ?_⟩
  let Sep (s : Finset (D.fiber b)) : Prop :=
    ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → r < (D.fiberGraph b).dist c c'
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Sep) Finset.card
    ⟨∅, by simp [Sep]⟩
  replace hs : Sep s := (Finset.mem_filter.1 hs).2
  have tri (x y z : D.fiber b) : ((D.fiberGraph b).dist x z : ℝ) ≤
      (D.fiberGraph b).dist x y + (D.fiberGraph b).dist y z := by
    have hc : (D.fiberGraph b).Connected := { preconnected := hb, nonempty := ⟨x⟩ }
    exact_mod_cast hc.dist_triangle
  have symm (x y : D.fiber b) : ((D.fiberGraph b).dist x y : ℝ) = (D.fiberGraph b).dist y x := by
    rw [SimpleGraph.dist_comm]
  refine ⟨s, hs, fun x => ?_, fun x t hts ht => ?_⟩
  · by_contra! hx
    have hx' (c) (hc : c ∈ s) : r < (D.fiberGraph b).dist c x :=
      not_le.1 fun h => hx c hc (mem_graphBall.2 h)
    have hxs : x ∉ s := fun hxs => hx x hxs (self_mem_graphBall x hr.le)
    have h1 : Sep (insert x s) := fun c hc c' hc' hne => by
      rcases Finset.mem_insert.1 hc with rfl | h1 <;> rcases Finset.mem_insert.1 hc' with rfl | h2
      · exact (hne rfl).elim
      · rw [symm]; exact hx' c' h2
      · exact hx' c h1
      · exact hs c h1 c' h2 hne
    have h2 := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    rw [Finset.card_insert_of_notMem hxs] at h2
    omega
  · have hdisj : (t : Set (D.fiber b)).PairwiseDisjoint fun c => graphBall c (r / 2) := by
      intro c hc c' hc' hne
      refine Finset.disjoint_left.2 fun y hy hy' => ?_
      have h1 := hs c (hts hc) c' (hts hc') hne
      have h2 := tri c y c'
      have h3 := mem_graphBall.1 hy
      have h4 := mem_graphBall.1 hy'
      rw [symm c' y] at h4
      linarith
    have hsub : t.biUnion (fun c => graphBall c (r / 2)) ⊆ graphBall x (3 * r) := fun y hy => by
      obtain ⟨c, hc, hy⟩ := Finset.mem_biUnion.1 hy
      have h1 := mem_graphBall.1 (ht c hc)
      have h2 := mem_graphBall.1 hy
      have h3 := tri x c y
      rw [symm x c] at h3
      exact mem_graphBall.2 (by linarith)
    have hvol (c) (hc : c ∈ t) :
        (graphBall x (3 * r)).card ≤ C ^ 4 * (graphBall c (r / 2)).card := by
      refine (Finset.card_le_card fun y hy => mem_graphBall.2 ?_).trans
        (card_graphBall_two_pow (h b hb) c (half_pos hr) 4)
      have h1 := mem_graphBall.1 (ht c hc)
      have h2 := mem_graphBall.1 hy
      have h3 := tri c x y
      linarith
    have hpos : 0 < (graphBall x (3 * r)).card :=
      Finset.card_pos.2 ⟨x, self_mem_graphBall x (by positivity)⟩
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc t.card * (graphBall x (3 * r)).card
        ≤ ∑ c ∈ t, C ^ 4 * (graphBall c (r / 2)).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hvol
      _ = C ^ 4 * (t.biUnion fun c => graphBall c (r / 2)).card := by
          rw [← Finset.mul_sum, Finset.card_biUnion hdisj]
      _ ≤ C ^ 4 * (graphBall x (3 * r)).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

/-! ### Differences along walks -/

theorem abs_sub_le_length_mul {f : D.fiber b → ℝ} {c : ℝ} {x y : D.fiber b}
    (w : (D.fiberGraph b).Walk x y) (h : ∀ d ∈ w.darts, |f d.fst - f d.snd| ≤ c) :
    |f x - f y| ≤ w.length * c := by
  induction w with
  | nil => simp
  | @cons x y z e w ih =>
    have h1 := h ⟨(x, y), e⟩ (by simp)
    have h2 := ih fun d hd => h d (by simp [hd])
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have := abs_sub_le (f x) (f y) (f z)
    simp only at h1
    linarith

section Energy

variable [Fintype (D.fiber b)]

open Classical in
/-- The ordered pairs of neighbours in `S`. Every edge occurs twice. -/
noncomputable def edgePairs (S : Finset (D.fiber b)) : Finset (D.fiber b × D.fiber b) :=
  Finset.univ.filter fun e => (D.fiberGraph b).Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S

/-- The sum of the squared differences over `edgePairs S`. -/
noncomputable def edgeSum (S : Finset (D.fiber b)) (f : D.fiber b → ℝ) : ℝ :=
  ∑ e ∈ edgePairs S, (f e.1 - f e.2) ^ 2

theorem edgeSum_nonneg (S : Finset (D.fiber b)) (f : D.fiber b → ℝ) : 0 ≤ edgeSum S f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mem_edgePairs_of_mem_darts {S : Finset (D.fiber b)} {x y : D.fiber b}
    (w : (D.fiberGraph b).Walk x y) (hS : ∀ v ∈ w.support, v ∈ S) {d : (D.fiberGraph b).Dart}
    (hd : d ∈ w.darts) : (d.fst, d.snd) ∈ edgePairs S := by
  simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨d.adj, hS _ (w.dart_fst_mem_support_of_mem_darts hd),
    hS _ (w.dart_snd_mem_support_of_mem_darts hd)⟩

omit [Fintype (D.fiber b)] in
/-- A walk of length at most `T` whose steps belong to `P`. -/
theorem sq_sub_le_of_walk {f : D.fiber b → ℝ} {x y : D.fiber b} (w : (D.fiberGraph b).Walk x y)
    {T : ℝ} (hT : (w.length : ℝ) ≤ T) (P : Finset (D.fiber b × D.fiber b))
    (hP : ∀ d ∈ w.darts, (d.fst, d.snd) ∈ P) :
    (f x - f y) ^ 2 ≤ T ^ 2 * ∑ e ∈ P, (f e.1 - f e.2) ^ 2 := by
  set X := ∑ e ∈ P, (f e.1 - f e.2) ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := abs_sub_le_length_mul (f := f) (c := √X) w fun d hd => by
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun e : D.fiber b × D.fiber b => (f e.1 - f e.2) ^ 2)
      (fun _ _ => sq_nonneg _) (hP d hd)
  have h2 : |f x - f y| ≤ T * √X := h.trans (by gcongr)
  calc (f x - f y) ^ 2 = |f x - f y| ^ 2 := (sq_abs _).symm
    _ ≤ (T * √X) ^ 2 := by gcongr
    _ = T ^ 2 * X := by rw [mul_pow, Real.sq_sqrt hX0]

end Energy

/-! ### Counting traversals -/

/-- `v` is within `R` of the point at time `t` of the segment from `x` to `y`. -/
def Near (R : ℕ) (t : ℝ) (x y v : D.fiber b) : Prop :=
  ∀ j, |(v.1 j : ℝ) - ((1 - t) * x.1 j + t * y.1 j)| ≤ R

theorem Near.symm {R : ℕ} {t : ℝ} {x y v : D.fiber b} (h : Near R t x y v) :
    Near R (1 - t) y x v := fun j => by
  have e : (1 - (1 - t)) * (y.1 j : ℝ) + (1 - t) * x.1 j = (1 - t) * x.1 j + t * y.1 j := by ring
  rw [e]
  exact h j

/-- In the first half of the time the second endpoint and a state near the path determine the first
endpoint up to a box. -/
theorem card_near_le_of_le_half (R : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) (v : D.fiber b)
    (W : Finset (D.fiber b × D.fiber b)) (Q : Finset (D.fiber b))
    (hW : ∀ p ∈ W, p.2 ∈ Q ∧ Near R t p.1 p.2 v) : W.card ≤ boxCard n (4 * R) * Q.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun p hp => (hW p hp).1) _
    fun y _ => ?_
  rw [← Finset.card_image_of_injOn (f := Prod.fst) fun p hp p' hp' e =>
    Prod.ext e ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm)]
  refine card_le_boxCard _ _ fun x hx x' hx' => supAbs_le_iff.2 fun j => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨hpW, e⟩ := Finset.mem_filter.1 hp
  obtain ⟨hpW', e'⟩ := Finset.mem_filter.1 hp'
  have h1 := abs_le.1 ((hW p hpW).2 j)
  have h2 := abs_le.1 ((hW p' hpW').2 j)
  rw [e] at h1
  rw [e'] at h2
  have h3 : (1 - t) * |(p.1.1 j : ℝ) - p'.1.1 j| ≤ 2 * R := by
    have h : |(1 - t) * ((p.1.1 j : ℝ) - p'.1.1 j)| ≤ 2 * R :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)] at h
  have h4 := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - t)
    (abs_nonneg ((p.1.1 j : ℝ) - p'.1.1 j))
  have h5 : |(p.1.1 j : ℝ) - p'.1.1 j| ≤ 4 * R := by linarith
  exact_mod_cast h5

/-- At any given time few pairs pass near a given state. In the second half of the time the roles
of the endpoints are exchanged. -/
theorem card_near_le (R : ℕ) (t : ℝ) (v : D.fiber b) (W : Finset (D.fiber b × D.fiber b))
    (Q : Finset (D.fiber b)) (hW : ∀ p ∈ W, p.1 ∈ Q ∧ p.2 ∈ Q ∧ Near R t p.1 p.2 v) :
    W.card ≤ boxCard n (4 * R) * Q.card := by
  classical
  rcases le_total t (1 / 2) with ht | ht
  · exact card_near_le_of_le_half R ht v W Q fun p hp => (hW p hp).2
  · rw [← Finset.card_image_of_injective W Prod.swap_injective]
    refine card_near_le_of_le_half R (t := 1 - t) (by linarith) v _ Q fun p hp => ?_
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨(hW p hpW).1, (hW p hpW).2.2.symm⟩

/-- Squared differences over a family `W` of pairs with endpoints in `Q`, joined by paths with the
common clock `q`. One factor `q` is the length of a path, the other the number of blocks. -/
theorem sum_pairs_le (D : MoveData m n) :
    ∃ C T : ℕ, ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)], (D.fiberGraph b).Preconnected →
      ∀ (f : D.fiber b → ℝ) (W : Finset (D.fiber b × D.fiber b)) (Q S : Finset (D.fiber b))
        (q : ℕ), 0 < q → (∀ p ∈ W, p.1 ∈ Q ∧ p.2 ∈ Q) →
        (∀ p ∈ W, supAbs (p.1.1 - p.2.1) ≤ q) →
        (∀ p ∈ W, ∀ v, (D.fiberGraph b).dist p.1 v ≤ T * q → v ∈ S) →
        ∑ p ∈ W, (f p.1 - f p.2) ^ 2 ≤ C * (q : ℝ) ^ 2 * Q.card * edgeSum S f := by
  classical
  obtain ⟨J₀, T, hT1, hT⟩ := common_clock D
  let R := J₀ + moveBound D * T
  refine ⟨T ^ 2 * boxCard n (4 * R), T, fun b _ hb f W Q S q hq hQ hqW hS => ?_⟩
  let P (i : ℕ) (p : D.fiber b × D.fiber b) : Finset (D.fiber b × D.fiber b) :=
    (edgePairs S).filter fun e => Near R ((i : ℝ) / q) p.1 p.2 e.1
  have step (p) (hp : p ∈ W) : (f p.1 - f p.2) ^ 2 ≤
      q * ∑ i ∈ Finset.range q, (T : ℝ) ^ 2 * ∑ e ∈ P i p, (f e.1 - f e.2) ^ 2 := by
    obtain ⟨z, h0, h1, hz⟩ := hT b hb p.1 p.2 q hq (hqW p hp)
    have hc : (D.fiberGraph b).Connected := { preconnected := hb, nonempty := ⟨p.1⟩ }
    have hd := dist_le_mul_of_steps hc z (T := T) fun i hi => by
      obtain ⟨w, hw, -⟩ := hz i hi
      exact (SimpleGraph.dist_le w).trans hw
    have e : f p.1 - f p.2 = ∑ i ∈ Finset.range q, (f (z i) - f (z (i + 1))) := by
      rw [Finset.sum_range_sub', h0, h1]
    rw [e]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_range]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
    have hi := Finset.mem_range.1 hi
    obtain ⟨w, hw, hn⟩ := hz i hi
    refine sq_sub_le_of_walk w (Nat.cast_le.2 hw) _ fun d hd' => Finset.mem_filter.2
      ⟨mem_edgePairs_of_mem_darts w (fun v hv => hS p hp v ?_) hd', fun j => ?_⟩
    · have h2 := hd i hi.le
      rw [h0] at h2
      have h3 := hc.dist_triangle (u := p.1) (v := z i) (w := v)
      have h4 := (SimpleGraph.dist_le (w.takeUntil v hv)).trans (w.length_takeUntil_le_length hv)
      have h5 : T * i + T ≤ T * q := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ hi
      omega
    · have := hn _ (w.dart_fst_mem_support_of_mem_darts hd') j
      simpa [R] using this
  have count (i : ℕ) : ∑ p ∈ W, ∑ e ∈ P i p, (f e.1 - f e.2) ^ 2 ≤
      boxCard n (4 * R) * Q.card * edgeSum S f := by
    simp only [P, Finset.sum_filter]
    rw [Finset.sum_comm, edgeSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast card_near_le R ((i : ℝ) / q) e.1 _ Q fun p hp =>
      ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (hQ p (Finset.mem_filter.1 hp).1).2,
        (Finset.mem_filter.1 hp).2⟩
  calc _ ≤ ∑ p ∈ W, q * ∑ i ∈ Finset.range q, (T : ℝ) ^ 2 * ∑ e ∈ P i p, (f e.1 - f e.2) ^ 2 :=
        Finset.sum_le_sum step
    _ = q * ∑ i ∈ Finset.range q, (T : ℝ) ^ 2 * ∑ p ∈ W, ∑ e ∈ P i p, (f e.1 - f e.2) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ q * ∑ i ∈ Finset.range q, (T : ℝ) ^ 2 *
          (boxCard n (4 * R) * Q.card * edgeSum S f) := by
        gcongr with i _
        exact count i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### Averages -/

/-- The average of `f` over a finite set. -/
noncomputable def average {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ y ∈ s, f y

section Average

variable {α : Type*} {s t : Finset α} (f : α → ℝ)

theorem sq_sub_average_le (hs : s.Nonempty) (c : ℝ) :
    (c - average s f) ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ y ∈ s, (c - f y) ^ 2 := by
  have hs' : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have e : c - average s f = (s.card : ℝ)⁻¹ * ∑ y ∈ s, (c - f y) := by
    rw [average, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e, mul_pow, sq (s.card : ℝ)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs'.le)
  rw [inv_mul_le_iff₀ hs']
  exact sq_sum_le_card_mul_sum_sq

theorem sq_average_sub_average_le (hs : s.Nonempty) (ht : t.Nonempty) :
    (average s f - average t f) ^ 2 ≤
      (s.card : ℝ)⁻¹ * (t.card : ℝ)⁻¹ * ∑ x ∈ s, ∑ y ∈ t, (f x - f y) ^ 2 := by
  rw [← neg_sq, neg_sub]
  refine (sq_sub_average_le f hs _).trans ?_
  rw [mul_assoc, Finset.mul_sum (a := (t.card : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [← neg_sq, neg_sub]
  exact sq_sub_average_le f ht _

/-- The average minimizes the squared error. -/
theorem sum_sq_sub_average_le (c : ℝ) :
    ∑ y ∈ s, (f y - average s f) ^ 2 ≤ ∑ y ∈ s, (f y - c) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hs' : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  have h0 : ∑ y ∈ s, (f y - average s f) = 0 := by
    rw [average, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs', one_mul, sub_self]
  have e : ∑ y ∈ s, (f y - c) ^ 2 = ∑ y ∈ s, (f y - average s f) ^ 2 +
      s.card * (average s f - c) ^ 2 := by
    have (y : α) : (f y - c) ^ 2 = (f y - average s f) ^ 2 +
        2 * (average s f - c) * (f y - average s f) + (average s f - c) ^ 2 := by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

end Average

/-! ### The local Poincaré inequality -/

/-- A double sum over pairs that belong to `W`. -/
theorem sum_sum_le_sum_pairs {α : Type*} [DecidableEq α] (s : Finset α) (t : α → Finset α)
    (W : Finset (α × α)) (h : ∀ x ∈ s, ∀ y ∈ t x, (x, y) ∈ W) (g : α → α → ℝ)
    (hg : ∀ x y, 0 ≤ g x y) : ∑ x ∈ s, ∑ y ∈ t x, g x y ≤ ∑ p ∈ W, g p.1 p.2 := by
  rw [← Finset.sum_finset_product' (W.filter fun p => p.1 ∈ s ∧ p.2 ∈ t p.1) s t fun p => ?_]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hg _ _
  · simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hp => h _ hp.1 _ hp.2

/-- If `g` changes by at most `c` between states of the ball at distance at most `A`, it changes by
at most `N c` between the center and a state at distance at most `N A`. -/
theorem abs_sub_le_of_chain (hb : (D.fiberGraph b).Preconnected) (g : D.fiber b → ℝ) (o : D.fiber b)
    (r c : ℝ) (A : ℕ) (hg : ∀ x y : D.fiber b, ((D.fiberGraph b).dist o x : ℝ) ≤ r →
      ((D.fiberGraph b).dist o y : ℝ) ≤ r → (D.fiberGraph b).dist x y ≤ A → |g x - g y| ≤ c)
    (N : ℕ) : ∀ x : D.fiber b, ((D.fiberGraph b).dist o x : ℝ) ≤ r →
      (D.fiberGraph b).dist o x ≤ N * A → |g x - g o| ≤ N * c := by
  have hc : (D.fiberGraph b).Connected := { preconnected := hb, nonempty := ⟨o⟩ }
  induction N with
  | zero =>
    intro x _ hx
    have : o = x := hc.dist_eq_zero_iff.1 (by omega)
    simp [this]
  | succ N ih =>
    intro x hxr hx
    obtain ⟨w, hw⟩ := (hb o x).exists_walk_length_eq_dist
    let i := w.length - A
    have h1 : (D.fiberGraph b).dist o (w.getVert i) ≤ i := by
      refine (SimpleGraph.dist_le (w.take i)).trans ?_
      rw [SimpleGraph.Walk.take_length]
      exact min_le_left _ _
    have h2 : (D.fiberGraph b).dist (w.getVert i) x ≤ A := by
      refine (SimpleGraph.dist_le (w.drop i)).trans ?_
      rw [SimpleGraph.Walk.drop_length]
      omega
    rw [add_one_mul] at hx
    have h3 : ((D.fiberGraph b).dist o (w.getVert i) : ℝ) ≤ r :=
      le_trans (Nat.cast_le.2 (by omega)) hxr
    have h4 := ih _ h3 (by omega)
    have h5 := hg x _ hxr h3 (by rwa [SimpleGraph.dist_comm])
    have := abs_sub_le (g x) (g (w.getVert i)) (g o)
    push_cast
    linarith

/-- **Local Poincaré inequality**, third display of `th:geo`, with the sum of squared differences
over ordered pairs of neighbours in the ball of radius `2 r`. -/
theorem local_poincare_edgeSum (D : MoveData m n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)], (D.fiberGraph b).Preconnected →
      ∀ (o : D.fiber b) (r : ℝ), 0 < r → ∀ f : D.fiber b → ℝ,
        ∑ x ∈ graphBall o r, (f x - average (graphBall o r) f) ^ 2 ≤
          C * r ^ 2 * edgeSum (graphBall o (2 * r)) f := by
  classical
  obtain ⟨C₁, T, hpairs⟩ := sum_pairs_le D
  obtain ⟨CV, hCV, hdouble⟩ := graph_doubling D
  let a₀ := moveBound D
  let K := T * (3 * a₀ + 1) + 4
  have hK : (0 : ℝ) < K := by positivity
  let CK : ℝ := (CV : ℝ) ^ (3 * K)
  have hCK : 0 < CK := by positivity
  let C₂ : ℝ := (2 * CK + 2 * (2 * K) ^ 2 * CK ^ 2) * (C₁ * (3 * a₀ + 1) ^ 2)
  let B := boxCard n (2 * (a₀ * K))
  refine ⟨C₂ + B + 1, by positivity, fun b _ hb o r hr f => ?_⟩
  have hc : (D.fiberGraph b).Connected := { preconnected := hb, nonempty := ⟨o⟩ }
  set E := edgeSum (graphBall o (2 * r)) f with hE
  have hE0 : 0 ≤ E := edgeSum_nonneg _ _
  have tri (x y z : D.fiber b) : ((D.fiberGraph b).dist x z : ℝ) ≤
      (D.fiberGraph b).dist x y + (D.fiberGraph b).dist y z := by
    exact_mod_cast hc.dist_triangle
  have symm (x y : D.fiber b) : ((D.fiberGraph b).dist x y : ℝ) = (D.fiberGraph b).dist y x := by
    rw [SimpleGraph.dist_comm]
  by_cases hrK : r < K
  · -- a bounded number of states, joined to the center by shortest paths
    have hcard : ((graphBall o r).card : ℝ) ≤ B := by
      refine Nat.cast_le.2 (card_le_boxCard _ _ fun x hx y hy => ?_)
      have h (z) (hz : z ∈ graphBall o r) : (supAbs (o.1 - z.1) : ℝ) ≤ a₀ * K := by
        have h1 : (supAbs (o.1 - z.1) : ℝ) ≤ a₀ * (D.fiberGraph b).dist o z := by
          exact_mod_cast supAbs_sub_le_dist (hb o z)
        exact h1.trans (mul_le_mul_of_nonneg_left ((mem_graphBall.1 hz).trans hrK.le)
          (Nat.cast_nonneg _))
      have h2 := supAbs_sub_le_add (h x hx) (h y hy)
      have h3 : (supAbs (x.1 - y.1) : ℝ) ≤ (2 * (a₀ * K) : ℕ) := by push_cast; linarith
      exact_mod_cast h3
    have hx (x) (hx : x ∈ graphBall o r) : (f x - f o) ^ 2 ≤ r ^ 2 * E := by
      have hx := mem_graphBall.1 hx
      obtain ⟨w, hw⟩ := (hb o x).exists_walk_length_eq_dist
      rw [← neg_sq, neg_sub]
      refine sq_sub_le_of_walk w (by rwa [hw]) _ fun d hd => mem_edgePairs_of_mem_darts w
        (fun v hv => mem_graphBall.2 ?_) hd
      have h1 := (SimpleGraph.dist_le (w.takeUntil v hv)).trans (w.length_takeUntil_le_length hv)
      rw [hw] at h1
      have h2 : ((D.fiberGraph b).dist o v : ℝ) ≤ (D.fiberGraph b).dist o x := Nat.cast_le.2 h1
      linarith
    calc _ ≤ ∑ x ∈ graphBall o r, (f x - f o) ^ 2 := sum_sq_sub_average_le f _
      _ ≤ (graphBall o r).card * (r ^ 2 * E) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hx
      _ ≤ B * (r ^ 2 * E) := by gcongr
      _ ≤ (C₂ + B + 1) * (r ^ 2 * E) := by
        gcongr
        have : 0 ≤ C₂ := by positivity
        linarith
      _ = _ := by ring
  push Not at hrK
  -- averages over balls of radius `a`, compared along shortest paths
  let a := r / K
  have ha : 1 ≤ a := (one_le_div hK).2 hrK
  have hKa : K * a = r := by simp only [a]; field_simp
  have hKa' : T * ((3 * a₀ + 1) * a) + 4 * a = r := by
    rw [← hKa]; simp only [K]; push_cast; ring
  have hTa : 0 ≤ T * ((3 * a₀ + 1) * a) := by positivity
  let v : ℝ := (graphBall o (2 * r)).card
  have hv : 0 < v := Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, self_mem_graphBall o (by positivity)⟩)
  let W := Finset.univ.filter fun p : D.fiber b × D.fiber b =>
    ((D.fiberGraph b).dist o p.1 : ℝ) ≤ r + a ∧ ((D.fiberGraph b).dist p.1 p.2 : ℝ) ≤ 3 * a
  have memW {x y} : (x, y) ∈ W ↔ ((D.fiberGraph b).dist o x : ℝ) ≤ r + a ∧
      ((D.fiberGraph b).dist x y : ℝ) ≤ 3 * a := by simp [W]
  let P := ∑ p ∈ W, (f p.1 - f p.2) ^ 2
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : P ≤ C₁ * (3 * a₀ + 1) ^ 2 * r ^ 2 * v * E := by
    let q := ⌊a₀ * (3 * a)⌋₊ + 1
    have hq : (q : ℝ) ≤ (3 * a₀ + 1) * a := by
      have := Nat.floor_le (show 0 ≤ a₀ * (3 * a) by positivity)
      simp only [q]
      push_cast
      linarith
    have h1 := hpairs b hb f W (graphBall o (2 * r)) (graphBall o (2 * r)) q (Nat.succ_pos _)
      (fun p hp => ?_) (fun p hp => ?_) fun p hp u hu => ?_
    · refine h1.trans ?_
      have h2 : (q : ℝ) ^ 2 ≤ (3 * a₀ + 1) ^ 2 * r ^ 2 := by
        rw [← mul_pow]
        have : a ≤ r := by linarith
        gcongr
        exact hq.trans (by gcongr)
      calc _ ≤ C₁ * ((3 * a₀ + 1) ^ 2 * r ^ 2) * v * E := by gcongr
        _ = _ := by ring
    · have h2 := memW.1 hp
      have h3 := tri o p.1 p.2
      exact ⟨mem_graphBall.2 (by linarith), mem_graphBall.2 (by linarith)⟩
    · have h2 : (supAbs (p.1.1 - p.2.1) : ℝ) ≤ a₀ * (3 * a) := by
        have h3 : (supAbs (p.1.1 - p.2.1) : ℝ) ≤ a₀ * (D.fiberGraph b).dist p.1 p.2 := by
          exact_mod_cast supAbs_sub_le_dist (hb p.1 p.2)
        exact h3.trans (by gcongr; exact (memW.1 hp).2)
      exact (Nat.le_floor h2).trans (Nat.le_succ _)
    · have h2 := (memW.1 hp).1
      have h3 := tri o p.1 u
      have h4 : ((D.fiberGraph b).dist p.1 u : ℝ) ≤ T * q := by exact_mod_cast hu
      have h5 : (T : ℝ) * q ≤ T * ((3 * a₀ + 1) * a) := by gcongr
      exact mem_graphBall.2 (by linarith)
  let g (z : D.fiber b) : ℝ := average (graphBall z a) f
  have hne (z : D.fiber b) : (graphBall z a).Nonempty := ⟨z, self_mem_graphBall z (by linarith)⟩
  have hvol (z) (hz : ((D.fiberGraph b).dist o z : ℝ) ≤ r) :
      ((graphBall z a).card : ℝ)⁻¹ ≤ CK / v := by
    have h1 : graphBall o (2 * r) ⊆ graphBall z (2 ^ (3 * K) * a) := fun y hy => by
      have h2 := mem_graphBall.1 hy
      have h3 := tri z o y
      rw [symm z o] at h3
      have h4 : (3 * K : ℝ) ≤ 2 ^ (3 * K) := by
        have : ((3 * K : ℕ) : ℝ) ≤ 2 ^ (3 * K) := by exact_mod_cast (Nat.lt_two_pow_self).le
        exact_mod_cast this
      have h5 : (3 * K : ℝ) * a ≤ 2 ^ (3 * K) * a := by gcongr
      exact mem_graphBall.2 (by linarith)
    have h2 : v ≤ CK * (graphBall z a).card := by
      have := (Finset.card_le_card h1).trans
        (card_graphBall_two_pow (hdouble b hb) z (by linarith : 0 < a) (3 * K))
      simp only [v, CK]
      exact_mod_cast this
    have h3 : (0 : ℝ) < (graphBall z a).card := Nat.cast_pos.2 (hne z).card_pos
    rw [inv_eq_one_div, div_le_div_iff₀ h3 hv]
    linarith
  have hloc : ∑ x ∈ graphBall o r, (f x - g x) ^ 2 ≤ CK / v * P := by
    calc _ ≤ ∑ x ∈ graphBall o r, CK / v * ∑ y ∈ graphBall x a, (f x - f y) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => (sq_sub_average_le f (hne x) _).trans ?_
          exact mul_le_mul_of_nonneg_right (hvol x (mem_graphBall.1 hx))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_sum_le_sum_pairs _ _ W (fun x hx y hy => memW.2 ?_)
            (fun x y => (f x - f y) ^ 2) fun _ _ => sq_nonneg _
          have := mem_graphBall.1 hx
          have := mem_graphBall.1 hy
          exact ⟨by linarith, by linarith⟩
  have hnbr (x y : D.fiber b) (hx : ((D.fiberGraph b).dist o x : ℝ) ≤ r)
      (hy : ((D.fiberGraph b).dist o y : ℝ) ≤ r) (hxy : (D.fiberGraph b).dist x y ≤ ⌊a⌋₊) :
      |g x - g y| ≤ CK / v * √P := by
    have hxy' : ((D.fiberGraph b).dist x y : ℝ) ≤ a :=
      (Nat.cast_le.2 hxy).trans (Nat.floor_le (by linarith))
    have h1 : (g x - g y) ^ 2 ≤ (CK / v * √P) ^ 2 := by
      refine (sq_average_sub_average_le f (hne x) (hne y)).trans ?_
      rw [mul_pow, Real.sq_sqrt hP0, sq (CK / v)]
      have hs : ∑ u ∈ graphBall x a, ∑ w ∈ graphBall y a, (f u - f w) ^ 2 ≤ P := by
        refine sum_sum_le_sum_pairs _ _ W (fun u hu w hw => memW.2 ?_)
          (fun x y => (f x - f y) ^ 2) fun _ _ => sq_nonneg _
        have h1 := mem_graphBall.1 hu
        have h2 := mem_graphBall.1 hw
        have h3 := tri o x u
        have h4 := tri u x w
        have h5 := tri x y w
        rw [symm u x] at h4
        exact ⟨by linarith, by linarith⟩
      have := hvol x hx
      have := hvol y hy
      gcongr
    exact abs_le_of_sq_le_sq h1 (by positivity)
  have hchain (x) (hx : x ∈ graphBall o r) : (g x - g o) ^ 2 ≤ (2 * K) ^ 2 * (CK / v) ^ 2 * P := by
    have hx := mem_graphBall.1 hx
    have h1 := abs_sub_le_of_chain hb g o r _ ⌊a⌋₊ hnbr (2 * K) x hx (by
      have h2 : a / 2 ≤ ⌊a⌋₊ := by
        have h3 := Nat.lt_floor_add_one a
        have h4 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast ha)
        linarith
      have h3 : ((D.fiberGraph b).dist o x : ℝ) ≤ (2 * K) * ⌊a⌋₊ := by
        calc _ ≤ r := hx
          _ = (2 * K) * (a / 2) := by rw [← hKa]; ring
          _ ≤ _ := by gcongr
      exact_mod_cast h3)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hP0] at h2
    push_cast at h2
    linarith
  have hQv : ((graphBall o r).card : ℝ) ≤ v := Nat.cast_le.2 (Finset.card_le_card fun x hx =>
    mem_graphBall.2 ((mem_graphBall.1 hx).trans (by linarith)))
  calc _ ≤ ∑ x ∈ graphBall o r, (f x - g o) ^ 2 := sum_sq_sub_average_le f _
    _ ≤ ∑ x ∈ graphBall o r, (2 * (f x - g x) ^ 2 + 2 * ((2 * K) ^ 2 * (CK / v) ^ 2 * P)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h1 := hchain x hx
        have h2 := sq_nonneg ((f x - g x) - (g x - g o))
        linarith [show (f x - g o) ^ 2 + ((f x - g x) - (g x - g o)) ^ 2 =
          2 * (f x - g x) ^ 2 + 2 * (g x - g o) ^ 2 by ring]
    _ = 2 * ∑ x ∈ graphBall o r, (f x - g x) ^ 2 +
          (graphBall o r).card * (2 * ((2 * K) ^ 2 * (CK / v) ^ 2 * P)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (CK / v * P) + v * (2 * ((2 * K) ^ 2 * (CK / v) ^ 2 * P)) := by gcongr
    _ = (2 * CK + 2 * (2 * K) ^ 2 * CK ^ 2) * (P / v) := by field_simp
    _ ≤ (2 * CK + 2 * (2 * K) ^ 2 * CK ^ 2) * (C₁ * (3 * a₀ + 1) ^ 2 * r ^ 2 * E) := by
        gcongr
        rw [div_le_iff₀ hv]
        linarith
    _ = C₂ * (r ^ 2 * E) := by simp only [C₂]; ring
    _ ≤ (C₂ + B + 1) * (r ^ 2 * E) := by
        gcongr
        have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        linarith
    _ = _ := by ring

/-! ### Families of fibers -/

/-- **Distance comparison**, first display of `th:geo`, for every index `k`, including fibers with
one point. The constant is chosen before the family, so it does not depend on `L`. -/
theorem family_dist (D : MoveData m n) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (F : FiberFamily D) (k : ℕ) (x y : F.State k),
      supAbs (x.1 - y.1) ≤ moveBound D * (F.graph k).dist x y ∧
        (F.graph k).dist x y ≤ H * supAbs (x.1 - y.1) := by
  obtain ⟨H, hH, h⟩ := exists_dist_le D
  exact ⟨H, hH, fun F k x y =>
    ⟨supAbs_sub_le_dist (F.preconnected k x y), h _ (F.preconnected k) x y⟩⟩

variable {F : FiberFamily D} (S : ScalingLimit F)

theorem scale_mul_dist_scaled (k : ℕ) (x y : F.State k) :
    F.scale k * dist (S.scaled k x) (S.scaled k y) = ‖toE (x.1 - y.1)‖ := by
  have h := F.scale_cast_pos k
  rw [dist_eq_norm, ScalingLimit.scaled, ScalingLimit.scaled, ← smul_sub, sub_sub_sub_cancel_right,
    ← toE_sub, norm_smul, norm_inv, Real.norm_of_nonneg h.le, mul_inv_cancel_left₀ h.ne']

/-- The graph distance is comparable with `L` times the Euclidean distance of the scaled positions,
with constants chosen before the family, the limit and `k`. -/
theorem family_dist_scaled (D : MoveData m n) :
    ∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ∀ (F : FiberFamily D) (S : ScalingLimit F) (k : ℕ)
      (x y : F.State k),
      c * (F.scale k * dist (S.scaled k x) (S.scaled k y)) ≤ (F.graph k).dist x y ∧
        ((F.graph k).dist x y : ℝ) ≤ H * (F.scale k * dist (S.scaled k x) (S.scaled k y)) := by
  obtain ⟨H, hH, h⟩ := family_dist D
  have hC : (0 : ℝ) < √n * moveBound D + 1 := by positivity
  refine ⟨(√n * moveBound D + 1)⁻¹, H, inv_pos.2 hC, Nat.cast_pos.2 hH, fun F S k x y => ?_⟩
  rw [scale_mul_dist_scaled]
  obtain ⟨h1, h2⟩ := h F k x y
  constructor
  · rw [inv_mul_le_iff₀ hC]
    have h1' : (supAbs (x.1 - y.1) : ℝ) ≤ moveBound D * (F.graph k).dist x y := by exact_mod_cast h1
    calc ‖toE (x.1 - y.1)‖ ≤ √n * supAbs (x.1 - y.1) := norm_toE_le _
      _ ≤ √n * (moveBound D * (F.graph k).dist x y) := by gcongr
      _ ≤ (√n * moveBound D + 1) * (F.graph k).dist x y := by
        have : (0 : ℝ) ≤ (F.graph k).dist x y := Nat.cast_nonneg _
        linarith
  · calc ((F.graph k).dist x y : ℝ) ≤ H * supAbs (x.1 - y.1) := by exact_mod_cast h2
      _ ≤ H * ‖toE (x.1 - y.1)‖ := by gcongr; exact supAbs_le_norm_toE _

include S in
/-- `K` has two points, so all but finitely many fibers have two points. This is the hypothesis
`Nontrivial` of `FiberMix.Slice`. -/
theorem eventually_nontrivial : ∀ᶠ k in atTop, Nontrivial (F.State k) := by
  obtain ⟨x, hx, hx0⟩ := S.nontrivial.exists_ne 0
  filter_upwards [S.tendsto_hausdorffDist.eventually_lt_const (norm_pos_iff.2 hx0)] with k hk
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
    exists_dist_lt_of_hausdorffDist_lt' hx hk (S.hausdorffEDist_ne_top k)
  refine ⟨z, S.base k, fun h => ?_⟩
  rw [h, S.scaled_base, dist_zero_left] at hz
  exact lt_irrefl _ hz

end ReflectedFiber.Geometry
