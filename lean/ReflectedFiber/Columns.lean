module

public import ReflectedFiber.Core
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Limit body, lattice coordinates and complete columns

This file proves the geometric statements of the chapters "The limiting span" and "Complete
columns and boundary losses" (`paper/structure.tex`) that
follow from `ReflectedFiber.Core` alone. `S : ScalingLimit F` is fixed, `L = F.scale k`.

* `exists_subseq_labels`: the subsequence in Theorem A, with the set `H` of bounded coordinates and
  the joint projection `Y`.
* `mem_K_iff`, `convex_K`, `exists_halfspaces`, `exists_finset_convexHull`, `V_eq_W`,
  `interior_nonempty`: `K` is a convex polytope with nonempty interior in the rational space `V`.
* `Chart`, `nonempty_chart`: the coordinates `z = z⁰ + B j + U a`. `Chart.lab_eq_iff` identifies the
  label `a` with the class of `z` modulo `V`.
* `Chart.eventually_coords_near`, `Chart.tendsto_width`: `a / L → 0` and `dist(j / L, D) → 0`
  uniformly over the states.
* `Chart.eventually_complete`, `Chart.eventually_complete_shift`, `Chart.eventually_mem_labels_iff`:
  complete columns over compact subsets of the interior, and the description of the labels.
* `Chart.eventually_edge_count`, `Chart.eventually_weighted_count`, `Chart.tendsto_card`: counting
  with an error that is uniform over the varying labels and edge types.
* `tendsto_average_X`: the law of `X_L` under `μ_L` converges to normalized volume on `K`.
* `Chart.proj`: the Euclidean projection `π_L` onto `D`, with `Chart.eventually_dist_proj_X` and
  `Chart.tendsto_average_proj`.
* `metric_limit_of_dist_comparison`, `Chart.proj_metric_of_dist_comparison`,
  `diameter_of_dist_comparison`: the graph distance against the limit distance. The comparison before
  the limit is an explicit hypothesis. `ReflectedFiber.ColumnsContract` supplies it from Geometry.

## Difference from the paper

The paper first passes to a subsequence along which the offsets `z⁰_i / L` converge in `[0, ∞]`. Here
no such subsequence is taken. The set `I` is defined as the set of coordinates that vanish on `K`
(`tight`), and a constraint is called strict at `x` if `z⁰_i / L + x_i` is eventually bounded below by
a positive constant (`Strict`). All results therefore hold for the given family itself.

"For large `L`" is `∀ᶠ k in atTop`, always placed before the quantifiers over states, columns and
labels, so that the starting index does not depend on them.
-/

@[expose] public section

open Filter Metric Set Topology

namespace ReflectedFiber

namespace Columns

/-! ### Real and integer solutions of integer equations -/

/-- A real solution of integer homogeneous equations is a real combination of integer solutions. -/
theorem mem_span_int_solutions {ι : Type*} {n : ℕ} (M : ι → Fin n → ℤ) (x : E n)
    (hx : ∀ r, ∑ i, (M r i : ℝ) * x i = 0) :
    x ∈ Submodule.span ℝ (toE '' {z : Fin n → ℤ | ∀ r, ∑ i, M r i * z i = 0}) := by
  classical
  let Q : Submodule ℚ ℝ := Submodule.span ℚ (range fun i => x i)
  have : FiniteDimensional ℚ Q := FiniteDimensional.span_of_finite ℚ (finite_range _)
  let θ := Module.finBasis ℚ Q
  let y : Fin n → Q := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  let q : Fin (Module.finrank ℚ Q) → Fin n → ℚ := fun t i => θ.repr (y i) t
  have hxq : ∀ i, x i = ∑ t, (θ t : ℝ) * q t i := by
    intro i
    have h := congrArg (Subtype.val) (θ.sum_repr (y i))
    rw [Submodule.coe_sum] at h
    change _ = x i at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [q, Rat.smul_def, mul_comm]
  have hq : ∀ t r, ∑ i, (M r i : ℚ) * q t i = 0 := by
    intro t r
    have h0 : ∑ i, (M r i : ℚ) • y i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa [y, Rat.smul_def] using hx r
    have h1 := congrArg (fun v => θ.repr v t) h0
    simpa [q, map_sum, Finsupp.finsetSum_apply] using h1
  -- clear denominators
  have hz : ∀ t, ∃ (N : ℕ) (z : Fin n → ℤ), 0 < N ∧ (∀ i, (z i : ℚ) = N * q t i) := by
    intro t
    refine ⟨∏ i, (q t i).den, fun i => (∏ j ∈ Finset.univ.erase i, (q t j).den) * (q t i).num,
      Finset.prod_pos fun i _ => (q t i).den_pos, fun i => ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    push_cast
    have := Rat.den_mul_eq_num (q t i)
    rw [← this]
    ring
  choose N z hN hz using hz
  have hsum : x = ∑ t, ((θ t : ℝ) / N t) • toE (z t) := by
    ext i
    rw [hxq i]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, toE_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ((z t i : ℤ) : ℝ) = N t * q t i := by exact_mod_cast congrArg (Rat.cast (K := ℝ)) (hz t i)
    have h2 : (N t : ℝ) ≠ 0 := by exact_mod_cast (hN t).ne'
    rw [h1]
    field_simp
  rw [hsum]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z t, ?_, rfl⟩)
  intro r
  have h : ((∑ i, M r i * z t i : ℤ) : ℚ) = 0 := by
    push_cast
    simp only [hz]
    calc _ = (N t : ℚ) * ∑ i, (M r i : ℚ) * q t i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hq, mul_zero]
  exact_mod_cast h

/-- Integer vectors that are independent over `ℤ` are independent over `ℝ`. -/
theorem linearIndependent_toE {ι : Type*} [Finite ι] {n : ℕ} {b : ι → Fin n → ℤ}
    (hb : LinearIndependent ℤ b) : LinearIndependent ℝ fun i => toE (b i) := by
  classical
  suffices h : ∀ (d : ℕ) (b : Fin d → Fin n → ℤ), LinearIndependent ℤ b →
      LinearIndependent ℝ fun i => toE (b i) by
    obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    have := h d (b ∘ e.symm) (hb.comp _ e.symm.injective)
    exact (linearIndependent_equiv e.symm).1 this
  intro d b hb
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := mem_span_int_solutions (fun (i : Fin n) (j : Fin d) => b j i) (WithLp.toLp 2 c) fun i => by
    have := congrArg (fun v : E n => v i) hc
    simpa [mul_comm] using this
  have h0 : {z : Fin d → ℤ | ∀ i, ∑ j, b j i * z j = 0} = {0} := by
    ext z
    refine ⟨fun hz => ?_, fun hz => by simp [mem_singleton_iff.1 hz]⟩
    refine mem_singleton_iff.2 (funext fun j => Fintype.linearIndependent_iff.1 hb z ?_ j)
    ext i
    simpa [mul_comm] using hz i
  rw [h0, image_singleton] at h
  have h1 : toE (0 : Fin d → ℤ) = 0 := by ext; simp
  rw [h1, Submodule.span_zero_singleton, Submodule.mem_bot] at h
  intro i
  simpa using congrArg (fun v : E d => v i) h

/-! ### Extraction of subsequences -/

/-- Finitely many integer sequences have a common subsequence along which each of them is bounded
above or tends to infinity. -/
theorem exists_subseq_bounded_or_tendsto {ι : Type*} [Finite ι] (u : ι → ℕ → ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, (∃ B, ∀ k, u i (φ k) ≤ B) ∨ Tendsto (fun k => u i (φ k)) atTop atTop := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, (∃ B, ∀ k, u i (φ k) ≤ B) ∨ Tendsto (fun k => u i (φ k)) atTop atTop by
    obtain ⟨φ, hφ, h⟩ := h Finset.univ
    exact ⟨φ, hφ, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i s _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    have key : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ((∃ B, ∀ k, u i (φ (ψ k)) ≤ B) ∨ Tendsto (fun k => u i (φ (ψ k))) atTop atTop) := by
      by_cases ht : Tendsto (fun k => u i (φ k)) atTop atTop
      · exact ⟨id, strictMono_id, Or.inr ht⟩
      · rw [Filter.tendsto_atTop] at ht
        push Not at ht
        obtain ⟨B, hB⟩ := ht
        obtain ⟨ψ, hψ, hB⟩ := extraction_of_frequently_atTop hB
        exact ⟨ψ, hψ, Or.inl ⟨B, fun k => (hB k).le⟩⟩
    obtain ⟨ψ, hψ, hi⟩ := key
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hi
    · rcases h j hj with ⟨B, hB⟩ | hB
      · exact Or.inl ⟨B, fun k => hB _⟩
      · exact Or.inr (hB.comp hψ.tendsto_atTop)

/-- A sequence with values in a finite set is constant along a subsequence. -/
theorem exists_subseq_const {α : Type*} {s : Set α} (hs : s.Finite) (u : ℕ → α)
    (hu : ∀ k, u k ∈ s) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ s, ∀ k, u (φ k) = a := by
  have := hs.to_subtype
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber fun k => (⟨u k, hu k⟩ : s)
  have ha' : ∃ᶠ k in atTop, u k = a := by
    rw [Nat.frequently_atTop_iff_infinite]
    convert Set.infinite_coe_iff.1 ha using 1
    ext k
    simp [Subtype.ext_iff]
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop ha'
  exact ⟨φ, hφ, a, a.2, h⟩

variable {m n : ℕ} {D : MoveData m n}

/-- **The subsequence of Theorem A.** Along a subsequence every coordinate is bounded on all fibers
or has maximum tending to infinity, `H` consists of the bounded coordinates, and the joint projection
of `F_L` onto `H` is a constant set `Y`. No translation is needed, because the coordinates are
nonnegative. -/
theorem exists_subseq_labels (F : FiberFamily D) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (H : Finset (Fin n)) (Y : Finset (H → ℤ)),
      (∀ i ∈ H, ∃ B, ∀ k, ∀ z : (F.subseq φ hφ).State k, z.1 i ≤ B) ∧
      (∀ i ∉ H, ∀ B, ∀ᶠ k in atTop, ∃ z : (F.subseq φ hφ).State k, B ≤ z.1 i) ∧
      ∀ k, (range fun z : (F.subseq φ hφ).State k => fun i : H => z.1 i) = Y := by
  classical
  let u : Fin n → ℕ → ℤ := fun i k =>
    Finset.univ.sup' Finset.univ_nonempty fun z : F.State k => z.1 i
  have hle : ∀ i k (z : F.State k), z.1 i ≤ u i k := fun i k z =>
    Finset.le_sup' (fun z : F.State k => z.1 i) (Finset.mem_univ z)
  have hmax : ∀ i k, ∃ z : F.State k, u i k = z.1 i := fun i k =>
    let ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun z : F.State k => z.1 i
    ⟨z, hz⟩
  obtain ⟨φ, hφ, hu⟩ := exists_subseq_bounded_or_tendsto u
  let H : Finset (Fin n) := {i | ∃ B, ∀ k, u i (φ k) ≤ B}
  have hH : ∀ i : H, ∃ B, ∀ k, u i (φ k) ≤ B := fun i => (Finset.mem_filter.1 i.2).2
  choose B hB using hH
  have hfin : {s : Set (H → ℤ) | s ⊆ Icc 0 B}.Finite := (finite_Icc 0 B).finite_subsets
  obtain ⟨ψ, hψ, Y, hY, hconst⟩ := exists_subseq_const hfin
    (fun k => range fun z : F.State (φ k) => fun i : H => z.1 i) fun k => by
      rintro _ ⟨z, rfl⟩
      exact ⟨fun i => z.2.1 i, fun i => (hle i _ z).trans (hB i k)⟩
  refine ⟨φ ∘ ψ, hφ.comp hψ, H, ((finite_Icc 0 B).subset hY).toFinset, ?_, ?_, ?_⟩
  · exact fun i hi => ⟨B ⟨i, hi⟩, fun k z => (hle i _ z).trans (hB ⟨i, hi⟩ (ψ k))⟩
  · intro i hi b
    have ht := ((hu i).resolve_left fun h => hi (by simpa [H] using h)).comp hψ.tendsto_atTop
    filter_upwards [ht.eventually_ge_atTop b] with k hk
    obtain ⟨z, hz⟩ := hmax i (φ (ψ k))
    exact ⟨z, by rw [← hz]; exact hk⟩
  · intro k
    rw [Finite.coe_toFinset]
    exact hconst k

variable {F : FiberFamily D} (S : ScalingLimit F)

/-! ### Approximation by states -/

/-- The scaled base point `z⁰_i / L`. -/
noncomputable def offset (k : ℕ) (i : Fin n) : ℝ := (S.base k).1 i / F.scale k

theorem offset_nonneg (k : ℕ) (i : Fin n) : 0 ≤ offset S k i :=
  div_nonneg (by exact_mod_cast (S.base k).2.1 i) (F.scale_cast_pos k).le

theorem offset_add_scaled (k : ℕ) (z : F.State k) (i : Fin n) :
    offset S k i + S.scaled k z i = z.1 i / F.scale k := by
  rw [S.scaled_apply, offset, ← add_div]
  congr 1
  ring

theorem offset_add_scaled_nonneg (k : ℕ) (z : F.State k) (i : Fin n) :
    0 ≤ offset S k i + S.scaled k z i := by
  rw [offset_add_scaled]
  exact div_nonneg (by exact_mod_cast z.2.1 i) (F.scale_cast_pos k).le

/-- Every point of `K` is approximated by states, uniformly over `K`. -/
theorem eventually_exists_scaled_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ S.K, ∃ z : F.State k, dist (S.scaled k z) x < ε := by
  filter_upwards [S.tendsto_hausdorffDist.eventually_lt_const hε] with k hk x hx
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
    exists_dist_lt_of_hausdorffDist_lt' hx hk (S.hausdorffEDist_ne_top k)
  exact ⟨z, hz⟩

/-- Limits of scaled states belong to `K`. -/
theorem mem_K_of_forall_near {x : E n}
    (h : ∀ ε > 0, ∃ᶠ k in atTop, ∃ z : F.State k, dist (S.scaled k z) x < ε) : x ∈ S.K := by
  rw [← S.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, ⟨z, hz⟩, hk⟩ :=
    ((h (ε / 2) (half_pos hε)).and_eventually (S.eventually_dist_scaled_X_lt (half_pos hε))).exists
  refine ⟨S.X k z, S.X_mem_K k z, ?_⟩
  calc dist x (S.X k z) ≤ dist (S.scaled k z) x + dist (S.scaled k z) (S.X k z) :=
        dist_triangle_left _ _ _
    _ < ε := by linarith [hk z]

theorem abs_apply_sub_le (x y : E n) (i : Fin n) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le (x - y) i

/-- Every constraint holds on `K` up to an error that is uniform over `K`. -/
theorem eventually_slack_gt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ S.K, ∀ i, -ε < offset S k i + x i := by
  filter_upwards [eventually_exists_scaled_near S hε] with k hk x hx i
  obtain ⟨z, hz⟩ := hk x hx
  have h1 := offset_add_scaled_nonneg S k z i
  have h2 := (abs_lt.1 ((abs_apply_sub_le _ _ i).trans_lt hz)).2
  linarith

theorem sum_scaled_eq_zero (k : ℕ) (z : F.State k) (r : Fin m) :
    ∑ i, (D.A r i : ℝ) * S.scaled k z i = 0 := by
  have h : ∑ i, D.A r i * (z.1 i - (S.base k).1 i) = 0 := by
    have h1 := congrFun z.2.2 r
    have h2 := congrFun (S.base k).2.2 r
    simp only [Matrix.mulVec, dotProduct] at h1 h2
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have h' : ∑ i, (D.A r i : ℝ) * ((z.1 i : ℝ) - (S.base k).1 i) = 0 := by exact_mod_cast h
  simp only [S.scaled_apply, mul_div_assoc', ← Finset.sum_div, h', zero_div]

/-! ### The direction space -/

open Classical in
/-- The index set `I`: the coordinates that vanish on `K`. No limiting offsets are needed to define
it, so it does not depend on an auxiliary subsequence. -/
noncomputable def tight : Finset (Fin n) := {i | ∀ x ∈ S.K, x i = 0}

theorem mem_tight {i : Fin n} : i ∈ tight S ↔ ∀ x ∈ S.K, x i = 0 := by simp [tight]

/-- The rational space `W = {x : A x = 0, x_I = 0}`. -/
def W : Submodule ℝ (E n) where
  carrier := {x | (∀ r, ∑ i, (D.A r i : ℝ) * x i = 0) ∧ ∀ i ∈ tight S, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun r => by simp [mul_add, Finset.sum_add_distrib, hx r, hy r],
      fun i hi => by simp [hx' i hi, hy' i hi]⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨fun r => ?_, fun i hi => by simp [hx' i hi]⟩
    have : ∑ i, (D.A r i : ℝ) * (c • x) i = c * ∑ i, (D.A r i : ℝ) * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [this, hx r, mul_zero]

theorem mem_W {x : E n} :
    x ∈ W S ↔ (∀ r, ∑ i, (D.A r i : ℝ) * x i = 0) ∧ ∀ i ∈ tight S, x i = 0 := Iff.rfl

theorem K_subset_W : S.K ⊆ W S := by
  intro x hx
  refine ⟨fun r => ?_, fun i hi => (mem_tight S).1 hi x hx⟩
  have hcont : Continuous fun y : E n => ∑ i, (D.A r i : ℝ) * y i := by fun_prop
  have hclosed : IsClosed {y : E n | ∑ i, (D.A r i : ℝ) * y i = 0} :=
    isClosed_eq hcont continuous_const
  change x ∈ {y : E n | ∑ i, (D.A r i : ℝ) * y i = 0}
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := (eventually_exists_scaled_near S hε).exists
  obtain ⟨z, hz⟩ := hk x hx
  exact ⟨S.scaled k z, sum_scaled_eq_zero S k z r, by rwa [dist_comm]⟩

/-- The integer points of `W`. -/
def intW : AddSubgroup (Fin n → ℤ) where
  carrier := {z | (∀ r, ∑ i, D.A r i * z i = 0) ∧ ∀ i ∈ tight S, z i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun r => by simp [mul_add, Finset.sum_add_distrib, hx r, hy r],
      fun i hi => by simp [hx' i hi, hy' i hi]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨fun r => by simp [hx r], fun i hi => by simp [hx' i hi]⟩

theorem mem_intW {z : Fin n → ℤ} :
    z ∈ intW S ↔ (∀ r, ∑ i, D.A r i * z i = 0) ∧ ∀ i ∈ tight S, z i = 0 := Iff.rfl

theorem toE_mem_W_iff {z : Fin n → ℤ} : toE z ∈ W S ↔ z ∈ intW S := by
  simp only [mem_W, mem_intW, toE_apply]
  norm_cast

theorem toE_add (z w : Fin n → ℤ) : toE (z + w) = toE z + toE w := by ext; simp

theorem toE_sub (z w : Fin n → ℤ) : toE (z - w) = toE z - toE w := by ext; simp

theorem toE_zsmul (c : ℤ) (z : Fin n → ℤ) : toE (c • z) = (c : ℝ) • toE z := by ext; simp

/-- `W` is spanned by its integer points. -/
theorem span_intW : Submodule.span ℝ (toE '' (intW S : Set (Fin n → ℤ))) = W S := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (toE_mem_W_iff S).2 hz
  · let M : Fin m ⊕ tight S → Fin n → ℤ := fun r i =>
      r.elim (fun r => D.A r i) fun j => if i = j.1 then 1 else 0
    have h := mem_span_int_solutions M x (by
      rintro (r | i)
      · exact hx.1 r
      · simpa [M] using hx.2 i i.2)
    refine Submodule.span_mono (image_mono fun z hz => ?_) h
    refine ⟨fun r => hz (Sum.inl r), fun i hi => ?_⟩
    simpa [M] using hz (Sum.inr ⟨i, hi⟩)

/-- Rounding: multiples of a point in the span of a lattice stay within bounded distance of it. -/
theorem exists_round (Λ : AddSubgroup (Fin n → ℤ)) {x : E n}
    (hx : x ∈ Submodule.span ℝ (toE '' (Λ : Set (Fin n → ℤ)))) :
    ∃ c, ∀ t : ℝ, ∃ u ∈ Λ, ‖toE u - t • x‖ ≤ c := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨‖toE z‖, fun t => ⟨round t • z, Λ.zsmul_mem hz _, ?_⟩⟩
    rw [toE_zsmul, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have := abs_sub_round t
    nlinarith [norm_nonneg (toE z)]
  | zero => exact ⟨0, fun t => ⟨0, Λ.zero_mem, by
      have : toE (0 : Fin n → ℤ) = 0 := by ext; simp
      simp [this]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    refine ⟨c + c', fun t => ?_⟩
    obtain ⟨u, hu, h⟩ := hc t
    obtain ⟨u', hu', h'⟩ := hc' t
    refine ⟨u + u', Λ.add_mem hu hu', ?_⟩
    have : toE (u + u') - t • (x + y) = (toE u - t • x) + (toE u' - t • y) := by
      rw [toE_add]; module
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add h h')
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, fun t => ?_⟩
    obtain ⟨u, hu, h⟩ := hc (t * a)
    exact ⟨u, hu, by rwa [smul_smul]⟩

/-! ### Strict points and convexity -/

/-- All constraints outside `I` have a positive scaled slack at `x`. -/
def Strict (x : E n) : Prop := ∀ i ∉ tight S, ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k i + x i

/-- All constraints hold at `x` in the limit. -/
def Weak (x : E n) : Prop := ∀ i, ∀ ε > 0, ∀ᶠ k in atTop, -ε < offset S k i + x i

theorem tendsto_scale_real : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp F.tendsto_scale

/-- A strict point of `W` belongs to `K`. Convexity is not used. -/
theorem mem_K_of_strict {x : E n} (hx : x ∈ W S) (hs : Strict S x) : x ∈ S.K := by
  rw [← span_intW] at hx
  obtain ⟨c, hc⟩ := exists_round _ hx
  choose u hu hcu using hc
  refine mem_K_of_forall_near S fun ε hε => Eventually.frequently ?_
  have hslack : ∀ᶠ k in atTop, ∀ i ∉ tight S,
      0 ≤ ((S.base k).1 i : ℝ) + u (F.scale k) i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ tight S
    · exact Eventually.of_forall fun k h => absurd hi h
    obtain ⟨a, ha, h⟩ := hs i hi
    filter_upwards [h, (tendsto_scale_real (F := F)).eventually_ge_atTop (c / a)] with k hk hL _
    have hpos := F.scale_cast_pos k
    have h1 := (abs_le.1 ((PiLp.norm_apply_le (toE (u (F.scale k)) - (F.scale k : ℝ) • x) i).trans
      (hcu (F.scale k)))).1
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, toE_apply,
      smul_eq_mul] at h1
    have h2 : c ≤ F.scale k * a := by rwa [div_le_iff₀ ha] at hL
    have h3 : (F.scale k : ℝ) * offset S k i = (S.base k).1 i := by
      rw [offset]; field_simp
    have h4 := mul_le_mul_of_nonneg_left hk hpos.le
    rw [mul_add, h3] at h4
    linarith
  filter_upwards [hslack, (tendsto_scale_real (F := F)).eventually_gt_atTop (c / ε)] with k hk hL
  have hmem := hu (F.scale k)
  have hst : (S.base k).1 + u (F.scale k) ∈ D.fiber (F.rhs k) := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ tight S
      · simpa [hmem.2 i hi] using (S.base k).2.1 i
      · have := hk i hi
        simp only [Pi.zero_apply, Pi.add_apply]
        exact_mod_cast this
    · rw [Matrix.mulVec_add, (S.base k).2.2]
      have : D.A.mulVec (u (F.scale k)) = 0 := funext fun r => hmem.1 r
      rw [this, add_zero]
  have hpos := F.scale_cast_pos k
  have h1 : S.scaled k ⟨_, hst⟩ - x =
      (F.scale k : ℝ)⁻¹ • (toE (u (F.scale k)) - (F.scale k : ℝ) • x) := by
    rw [ScalingLimit.scaled, toE_add, add_sub_cancel_left, smul_sub, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  refine ⟨⟨_, hst⟩, ?_⟩
  rw [dist_eq_norm, h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hL
  exact (hcu _).trans_lt hL

theorem weak_of_mem_K {x : E n} (hx : x ∈ S.K) : Weak S x := fun i _ hε =>
  (eventually_slack_gt S hε).mono fun _ hk => hk x hx i

theorem Weak.combo {x y : E n} (hx : Weak S x) (hy : Weak S y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : Weak S (a • x + b • y) := by
  intro i ε hε
  filter_upwards [hx i ε hε, hy i ε hε] with k h1 h2
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : offset S k i + (a * x i + b * y i) =
      a * (offset S k i + x i) + b * (offset S k i + y i) := by
    linear_combination (-offset S k i) * hab
  have hb' : b = 1 - a := by linarith
  rw [h3]
  subst hb'
  rcases ha.eq_or_lt with rfl | ha
  · linarith
  · nlinarith

/-- Mixing with a point that is strict in one constraint keeps that constraint strict. -/
theorem Weak.strict_combo {x y : E n} (hx : Weak S x) {i : Fin n}
    (hy : ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k i + y i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a + b = 1) : ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k i + (a • x + b • y) i := by
  obtain ⟨c, hc, hy⟩ := hy
  refine ⟨b * c / 2, by positivity, ?_⟩
  filter_upwards [hx i (b * c / 2) (by positivity), hy] with k h1 h2
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : offset S k i + (a * x i + b * y i) =
      a * (offset S k i + x i) + b * (offset S k i + y i) := by
    linear_combination (-offset S k i) * hab
  have ha1 : a ≤ 1 := by linarith
  have h4 : -(b * c / 2) ≤ a * (offset S k i + x i) := by
    have : 0 < b * c / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1.le ha]
  have h5 := mul_le_mul_of_nonneg_left h2 hb.le
  rw [h3]
  linarith

/-- Half of a point of `K` with `y_i ≠ 0` is strict in the constraint `i`. -/
theorem strict_half {y : E n} (hy : y ∈ S.K) {i : Fin n} (hi : y i ≠ 0) :
    ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k i + ((1 / 2 : ℝ) • y) i := by
  have h0 : 0 < |y i| := abs_pos.2 hi
  refine ⟨|y i| / 4, by positivity, ?_⟩
  filter_upwards [weak_of_mem_K S hy i (|y i| / 4) (by positivity)] with k hk
  have := offset_nonneg S k i
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rcases abs_cases (y i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hk ⊢ <;> linarith

/-- The strict point `x_*`. -/
theorem exists_strict : ∃ x ∈ W S, Weak S x ∧ Strict S x := by
  classical
  suffices h : ∀ T : Finset (Fin n), ∃ x ∈ W S, Weak S x ∧
      ∀ i ∈ T, i ∉ tight S → ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k i + x i by
    obtain ⟨x, hx, hw, h⟩ := h Finset.univ
    exact ⟨x, hx, hw, fun i hi => h i (Finset.mem_univ i) hi⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨0, (W S).zero_mem, weak_of_mem_K S S.zero_mem_K, by simp⟩
  | insert j T _ ih =>
    obtain ⟨x, hx, hw, h⟩ := ih
    by_cases hj : j ∈ tight S
    · refine ⟨x, hx, hw, fun i hi hi' => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact absurd hj hi'
      · exact h i hi hi'
    · obtain ⟨y, hy, hyj⟩ : ∃ y ∈ S.K, y j ≠ 0 := by
        simpa [mem_tight] using hj
      have hy' : Weak S ((1 / 2 : ℝ) • y) := by
        have := Weak.combo S (weak_of_mem_K S hy) (weak_of_mem_K S S.zero_mem_K)
          (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        simpa using this
      refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • y),
        (W S).add_mem ((W S).smul_mem _ hx)
          ((W S).smul_mem _ ((W S).smul_mem _ (K_subset_W S hy))),
        Weak.combo S hw hy' (by norm_num) (by norm_num) (by norm_num), fun i hi hi' => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Weak.strict_combo S hw (strict_half S hy hyj) (by norm_num) (by norm_num)
          (by norm_num)
      · rw [add_comm]
        exact Weak.strict_combo S hy' (h i hi hi') (by norm_num) (by norm_num) (by norm_num)

/-- `K` is the set of points of `W` satisfying the limiting inequalities. -/
theorem mem_K_iff {x : E n} : x ∈ S.K ↔ x ∈ W S ∧ Weak S x := by
  refine ⟨fun hx => ⟨K_subset_W S hx, weak_of_mem_K S hx⟩, fun ⟨hx, hw⟩ => ?_⟩
  obtain ⟨y, hy, -, hs⟩ := exists_strict S
  have hlim : Tendsto (fun t : ℝ => (1 - t) • x + t • y) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => (1 - t) • x + t • y := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine S.isCompact.isClosed.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  refine mem_K_of_strict S ((W S).add_mem ((W S).smul_mem _ hx) ((W S).smul_mem _ hy)) fun i hi => ?_
  exact Weak.strict_combo S hw (hs i hi) (by linarith [ht.2]) ht.1 (by ring)

/-- The limit body is convex. -/
theorem convex_K : Convex ℝ S.K := by
  intro x hx y hy a b ha hb hab
  rw [mem_K_iff] at hx hy ⊢
  exact ⟨(W S).add_mem ((W S).smul_mem _ hx.1) ((W S).smul_mem _ hy.1),
    Weak.combo S hx.2 hy.2 ha hb hab⟩

/-- `K` is a polytope: it is cut out of `W` by finitely many inequalities `x_i ≥ c_i`. -/
theorem exists_halfspaces : ∃ c : Fin n → ℝ, S.K = {x | x ∈ W S ∧ ∀ i, c i ≤ x i} := by
  have h : ∀ i : Fin n, ∃ y ∈ S.K, ∀ x ∈ S.K, y i ≤ x i := fun i =>
    S.isCompact.exists_isMinOn S.nonempty_K
      (f := fun x : E n => x i) (by fun_prop : Continuous fun x : E n => x i).continuousOn
  choose y hy hmin using h
  refine ⟨fun i => y i i, Subset.antisymm (fun x hx => ⟨K_subset_W S hx, fun i => hmin i x hx⟩) ?_⟩
  rintro x ⟨hx, hle⟩
  refine (mem_K_iff S).2 ⟨hx, fun i ε hε => ?_⟩
  filter_upwards [weak_of_mem_K S (hy i) i ε hε] with k hk
  linarith [hle i]

/-- A ball of `W` around the strict point lies in `K`. -/
theorem exists_ball_subset : ∃ x ∈ S.K, ∃ r > 0, ∀ w ∈ W S, dist w x < r → w ∈ S.K := by
  obtain ⟨x, hx, -, hs⟩ := exists_strict S
  have h : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), i ∉ tight S → ∀ᶠ k in atTop, 2 * r ≤ offset S k i + x i := by
    intro i
    by_cases hi : i ∈ tight S
    · exact Eventually.of_forall fun r h => absurd hi h
    obtain ⟨c, hc, hk⟩ := hs i hi
    filter_upwards [Ioo_mem_nhdsGT (half_pos hc)] with r hr _
    filter_upwards [hk] with k hk
    linarith [hr.2]
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  refine ⟨x, mem_K_of_strict S hx hs, r, hr0, fun w hw hd => mem_K_of_strict S hw fun i hi => ?_⟩
  refine ⟨r, hr0, (hr i hi).mono fun k hk => ?_⟩
  have := (abs_lt.1 ((abs_apply_sub_le w x i).trans_lt hd)).1
  linarith

/-- The limiting span is the rational space `W`. -/
theorem V_eq_W : S.V = W S := by
  refine le_antisymm (Submodule.span_le.2 (K_subset_W S)) fun w hw => ?_
  obtain ⟨x, hx, r, hr, hball⟩ := exists_ball_subset S
  have hlim : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (Metric.ball_mem_nhds x hr)).and
    self_mem_nhdsWithin).exists
  have h1 := hball _ ((W S).add_mem (K_subset_W S hx) ((W S).smul_mem t hw)) ht
  have h2 : w = t⁻¹ • ((x + t • w) - x) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul]
  rw [h2]
  exact S.V.smul_mem _ (S.V.sub_mem (S.K_subset_V h1) (S.K_subset_V hx))

/-- `K` has nonempty interior in `V`. -/
theorem interior_nonempty : (interior {v : S.V | (v : E n) ∈ S.K}).Nonempty := by
  obtain ⟨x, hx, r, hr, hball⟩ := exists_ball_subset S
  refine ⟨⟨x, S.K_subset_V hx⟩, mem_interior.2 ⟨Metric.ball _ r, fun v hv => ?_, isOpen_ball,
    mem_ball_self hr⟩⟩
  exact hball v (V_eq_W S ▸ v.2) hv

/-- On a compact subset of the relative interior, the constraints outside `I` have a common
positive slack. -/
theorem exists_common_slack {T : Set S.V} (hT : IsCompact T)
    (hTK : T ⊆ interior {v : S.V | (v : E n) ∈ S.K}) :
    ∃ c > 0, ∀ᶠ k in atTop, ∀ v ∈ T, ∀ i ∉ tight S, c ≤ offset S k i + (v : E n) i := by
  obtain ⟨r, hr, hrT⟩ := hT.exists_cthickening_subset_open isOpen_interior hTK
  have h : ∀ i, i ∉ tight S → ∃ w : S.V, ‖w‖ ≤ r ∧ 0 < (w : E n) i := by
    intro i hi
    obtain ⟨y, hy, hyi⟩ : ∃ y ∈ S.K, y i ≠ 0 := by simpa [mem_tight] using hi
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h => hyi (by simp [h])
    refine ⟨(r / ‖y‖ * SignType.sign (y i) : ℝ) • ⟨y, S.K_subset_V hy⟩, ?_, ?_⟩
    · rw [norm_smul, ← Submodule.norm_coe, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : ‖((SignType.sign (y i) : SignType) : ℝ)‖ ≤ 1 := by
        rcases lt_or_gt_of_ne hyi with h | h <;> simp [h]
      calc _ ≤ r / ‖y‖ * 1 * ‖y‖ := by gcongr
        _ = r := by field_simp
    · have : 0 < r / ‖y‖ * |y i| := mul_pos (by positivity) (abs_pos.2 hyi)
      rw [← sign_mul_self] at this
      simpa [mul_assoc] using this
  have h' : ∀ i, ∀ᶠ c in 𝓝[>] (0 : ℝ), i ∉ tight S →
      ∀ᶠ k in atTop, ∀ v ∈ T, c ≤ offset S k i + (v : E n) i := by
    intro i
    by_cases hi : i ∈ tight S
    · exact Eventually.of_forall fun r h => absurd hi h
    obtain ⟨w, hw, hwi⟩ := h i hi
    filter_upwards [Ioo_mem_nhdsGT (half_pos hwi)] with c hc _
    filter_upwards [eventually_slack_gt S (half_pos hwi)] with k hk v hv
    have hmem : v - w ∈ {v : S.V | (v : E n) ∈ S.K} := by
      refine interior_subset (hrT (mem_cthickening_of_dist_le _ v _ _ hv ?_))
      simpa [dist_eq_norm] using hw
    have := hk _ hmem i
    simp only [Submodule.coe_sub, WithLp.ofLp_sub, Pi.sub_apply] at this
    linarith [hc.2]
  obtain ⟨c, hc, hc0⟩ := ((eventually_all.2 h').and self_mem_nhdsWithin).exists
  refine ⟨c, hc0, ?_⟩
  have h2 : ∀ᶠ k in atTop, ∀ i, i ∉ tight S → ∀ v ∈ T, c ≤ offset S k i + (v : E n) i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ tight S
    · exact Eventually.of_forall fun r h => absurd hi h
    · exact (hc i hi).mono fun k hk _ => hk
  exact h2.mono fun k hk v hv i hi => hk i hi v hv

/-! ### Lattice coordinates -/

/-- The integer combination `∑ t, c t • b t`. -/
def comb {ι : Type*} [Fintype ι] (b : ι → Fin n → ℤ) (c : ι → ℤ) : Fin n → ℤ := ∑ t, c t • b t

/-- The real combination `∑ t, c t • b t` of integer vectors, a linear map. -/
noncomputable def realComb {ι : Type*} [Fintype ι] (b : ι → Fin n → ℤ) : (ι → ℝ) →ₗ[ℝ] E n :=
  Fintype.linearCombination ℝ fun t => toE (b t)

/-- The point `c / L`. -/
noncomputable def grid {ι : Type*} (L : ℝ) (c : ι → ℤ) : ι → ℝ := fun t => L⁻¹ * c t

theorem comb_sub {ι : Type*} [Fintype ι] (b : ι → Fin n → ℤ) (c c' : ι → ℤ) :
    comb b (c - c') = comb b c - comb b c' := by
  simp [comb, sub_smul]

theorem comb_add {ι : Type*} [Fintype ι] (b : ι → Fin n → ℤ) (c c' : ι → ℤ) :
    comb b (c + c') = comb b c + comb b c' := by
  simp [comb, add_smul, Finset.sum_add_distrib]

theorem realComb_grid {ι : Type*} [Fintype ι] (b : ι → Fin n → ℤ) (L : ℝ) (c : ι → ℤ) :
    realComb b (grid L c) = L⁻¹ • toE (comb b c) := by
  ext i
  simp only [realComb, Fintype.linearCombination_apply, grid, comb, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, toE_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- A basis `B` of `V ∩ ℤⁿ` together with vectors `U` completing it to a basis of `ker_ℤ A`. -/
structure Chart where
  /-- The number `d` of longitudinal coordinates. -/
  d : ℕ
  /-- The number `e` of transverse coordinates. -/
  e : ℕ
  B : Fin d → Fin n → ℤ
  U : Fin e → Fin n → ℤ
  B_mem : ∀ t, B t ∈ intW S
  U_mem : ∀ t, D.A.mulVec (U t) = 0
  exists_comb : ∀ z : Fin n → ℤ, D.A.mulVec z = 0 → ∃ j a, z = comb B j + comb U a
  exists_comb_B : ∀ z ∈ intW S, ∃ j, z = comb B j
  linearIndependent : LinearIndependent ℤ (Sum.elim B U)

/-- The lattice coordinates exist. -/
theorem nonempty_chart : Nonempty (Chart S) := by
  classical
  let Λ : Submodule ℤ (Fin n → ℤ) := LinearMap.ker D.A.mulVecLin
  let ρ : Λ →ₗ[ℤ] (tight S → ℤ) := (LinearMap.funLeft ℤ ℤ (Subtype.val : tight S → Fin n)) ∘ₗ
    Λ.subtype
  have hρ : ∀ (z : Λ) (i : tight S), ρ z i = z.1 i := fun z i => rfl
  let β := Module.finBasis ℤ (LinearMap.ker ρ)
  let υ := Module.finBasis ℤ (LinearMap.range ρ)
  have hlift : ∀ t, ∃ u : Λ, ρ u = υ t := fun t => (υ t).2
  choose u hu using hlift
  have hker : ∀ z : Fin n → ℤ, z ∈ Λ ↔ D.A.mulVec z = 0 := fun z => by simp [Λ]
  have hintW : ∀ z : Λ, ρ z = 0 ↔ z.1 ∈ intW S := by
    intro z
    refine ⟨fun h => ⟨fun r => congrFun ((hker z).1 z.2) r, fun i hi => ?_⟩, fun h => ?_⟩
    · exact congrFun h ⟨i, hi⟩
    · ext i
      exact h.2 i i.2
  have hcombB : ∀ z ∈ intW S, ∃ j, z = comb (fun t => (β t).1.1) j := by
    intro z hz
    have hzΛ : z ∈ Λ := (hker z).2 (funext hz.1)
    obtain ⟨j, hj⟩ : ∃ j : _ → ℤ, ∑ t, j t • β t = ⟨⟨z, hzΛ⟩, (hintW ⟨z, hzΛ⟩).2 hz⟩ :=
      ⟨_, β.sum_repr _⟩
    refine ⟨j, ?_⟩
    have h' := congrArg (fun v => (v.1.1 : Fin n → ℤ)) hj
    simpa [comb] using h'.symm
  refine ⟨⟨_, _, fun t => (β t).1.1, fun t => (u t).1, fun t => (hintW _).1 (β t).2,
    fun t => (hker _).1 (u t).2, fun z hz => ?_, hcombB, ?_⟩⟩
  · let zΛ : Λ := ⟨z, (hker z).2 hz⟩
    let a := fun t => υ.repr ⟨ρ zΛ, zΛ, rfl⟩ t
    have h1 : ρ (zΛ - ∑ t, a t • u t) = 0 := by
      have h := congrArg Subtype.val (υ.sum_repr ⟨ρ zΛ, zΛ, rfl⟩)
      rw [Submodule.coe_sum] at h
      rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_smul, hu]
      exact h.symm
    obtain ⟨j, hj⟩ := hcombB _ ((hintW _).1 h1)
    refine ⟨j, a, ?_⟩
    rw [← hj]
    simp [comb, zΛ]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    have hΛ : ∑ t, g (Sum.inl t) • (β t).1 + ∑ t, g (Sum.inr t) • u t = 0 := by
      apply Subtype.ext
      simpa using hg
    have h2 : ∑ t, g (Sum.inr t) • υ t = 0 := by
      apply Subtype.ext
      have h := congrArg ρ hΛ
      have h0 : ∀ t, ρ (β t).1 = 0 := fun t => (β t).2
      simpa [map_add, map_sum, h0, hu] using h
    have h3 := Fintype.linearIndependent_iff.1 υ.linearIndependent _ h2
    have h4 : ∑ t, g (Sum.inl t) • β t = 0 := by
      apply Subtype.ext
      simpa [h3] using hΛ
    have h5 := Fintype.linearIndependent_iff.1 β.linearIndependent _ h4
    rintro (t | t)
    · exact h5 t
    · exact h3 t

namespace Chart

variable {S} (c : Chart S)

theorem toE_B_mem (t : Fin c.d) : toE (c.B t) ∈ S.V := by
  rw [V_eq_W]
  exact (toE_mem_W_iff S).2 (c.B_mem t)

theorem linearIndependent_real :
    LinearIndependent ℝ fun t => toE (Sum.elim c.B c.U t) := linearIndependent_toE c.linearIndependent

theorem linearIndependent_real_B : LinearIndependent ℝ fun t => toE (c.B t) :=
  c.linearIndependent_real.comp Sum.inl Sum.inl_injective

theorem span_B : Submodule.span ℝ (range fun t => toE (c.B t)) = S.V := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨t, rfl⟩
    exact c.toE_B_mem t
  · rw [V_eq_W, ← span_intW]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, rfl⟩ := c.exists_comb_B z hz
    have : toE (comb c.B j) = ∑ t, (j t : ℝ) • toE (c.B t) := by
      ext i; simp [comb]
    rw [this]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- `d = dim V`. -/
theorem d_eq_finrank : c.d = Module.finrank ℝ S.V := by
  rw [← c.span_B, finrank_span_eq_card c.linearIndependent_real_B, Fintype.card_fin]

theorem d_pos : 0 < c.d := c.d_eq_finrank ▸ S.finrank_V_pos

/-- The matrix `B` as an isomorphism `ℝᵈ ≃ V`. It need not be an isometry. -/
noncomputable def equivV : (Fin c.d → ℝ) ≃L[ℝ] S.V :=
  (((Module.Basis.span c.linearIndependent_real_B).map
    (LinearEquiv.ofEq _ _ c.span_B)).equivFun.symm).toContinuousLinearEquiv

theorem coe_equivV (x : Fin c.d → ℝ) : (c.equivV x : E n) = realComb c.B x := by
  simp [equivV, realComb, Module.Basis.equivFun_symm_apply, Fintype.linearCombination_apply,
    Module.Basis.span_apply]

/-- The limit body in lattice coordinates, `D = {x : B x ∈ K}`. -/
def body : Set (Fin c.d → ℝ) := {x | realComb c.B x ∈ S.K}

theorem body_eq_preimage : c.body = c.equivV ⁻¹' {v : S.V | (v : E n) ∈ S.K} := by
  ext x
  simp [body, coe_equivV]

theorem isCompact_body : IsCompact c.body := by
  have h : IsCompact {v : S.V | (v : E n) ∈ S.K} :=
    (Submodule.isClosed_of_finiteDimensional S.V).isClosedEmbedding_subtypeVal.isCompact_preimage S.isCompact
  rw [body_eq_preimage]
  exact c.equivV.toHomeomorph.isCompact_preimage.2 h

theorem convex_body : Convex ℝ c.body := (convex_K S).linear_preimage (realComb c.B)

theorem interior_body : interior c.body = c.equivV ⁻¹' interior {v : S.V | (v : E n) ∈ S.K} := by
  rw [body_eq_preimage]
  exact (c.equivV.toHomeomorph.preimage_interior _).symm

theorem interior_body_nonempty : (interior c.body).Nonempty := by
  rw [interior_body]
  exact (interior_nonempty S).preimage c.equivV.surjective

/-- The state with coordinates `(j, a)`. -/
def point (k : ℕ) (j : Fin c.d → ℤ) (a : Fin c.e → ℤ) : Fin n → ℤ :=
  (S.base k).1 + comb c.B j + comb c.U a

theorem comb_inj {j j' : Fin c.d → ℤ} {a a' : Fin c.e → ℤ}
    (h : comb c.B j + comb c.U a = comb c.B j' + comb c.U a') : j = j' ∧ a = a' := by
  have h0 : ∑ t, Sum.elim (j - j') (a - a') t • Sum.elim c.B c.U t = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    change comb c.B (j - j') + comb c.U (a - a') = 0
    rw [comb_sub, comb_sub, sub_add_sub_comm, h, sub_self]
  have h1 := Fintype.linearIndependent_iff.1 c.linearIndependent _ h0
  exact ⟨funext fun t => sub_eq_zero.1 (h1 (Sum.inl t)),
    funext fun t => sub_eq_zero.1 (h1 (Sum.inr t))⟩

/-- Every state has unique coordinates `z = z⁰ + B j + U a`. -/
theorem existsUnique_coords (k : ℕ) (z : F.State k) :
    ∃! p : (Fin c.d → ℤ) × (Fin c.e → ℤ), c.point k p.1 p.2 = z.1 := by
  obtain ⟨j, a, h⟩ := c.exists_comb (z.1 - (S.base k).1) (by
    rw [Matrix.mulVec_sub, z.2.2, (S.base k).2.2, sub_self])
  refine ⟨(j, a), by simp [point, add_assoc, ← h], fun p hp => ?_⟩
  have h2 : comb c.B p.1 + comb c.U p.2 = comb c.B j + comb c.U a := by
    rw [← h, ← hp, point, add_assoc, add_sub_cancel_left]
  exact Prod.ext_iff.2 (c.comb_inj h2)

/-- The longitudinal coordinate `j` of a state. -/
noncomputable def col (k : ℕ) (z : F.State k) : Fin c.d → ℤ :=
  (c.existsUnique_coords k z).choose.1

/-- The transverse label `a` of a state. -/
noncomputable def lab (k : ℕ) (z : F.State k) : Fin c.e → ℤ :=
  (c.existsUnique_coords k z).choose.2

theorem point_col_lab (k : ℕ) (z : F.State k) : c.point k (c.col k z) (c.lab k z) = z.1 :=
  (c.existsUnique_coords k z).choose_spec.1

theorem col_lab_of_point {k : ℕ} {z : F.State k} {j a} (h : c.point k j a = z.1) :
    c.col k z = j ∧ c.lab k z = a := by
  have := (c.existsUnique_coords k z).unique (c.point_col_lab k z) (y₂ := (j, a)) h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem comb_U_mem_intW_iff {a : Fin c.e → ℤ} : comb c.U a ∈ intW S ↔ a = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := c.exists_comb_B _ h
    have h0 : comb c.B 0 + comb c.U a = comb c.B j + comb c.U 0 := by simpa [comb] using hj
    exact (c.comb_inj h0).2
  · rintro rfl
    simp [comb]

theorem comb_B_mem_intW (j : Fin c.d → ℤ) : comb c.B j ∈ intW S :=
  AddSubgroup.sum_mem _ fun t _ => (intW S).zsmul_mem (c.B_mem t) _

/-- Two states have the same label exactly when they agree modulo `V`. So the labels `a` are the
classes in `ℝⁿ / V`. -/
theorem lab_eq_iff (k : ℕ) (z w : F.State k) :
    c.lab k z = c.lab k w ↔ toE z.1 - toE w.1 ∈ S.V := by
  rw [← toE_sub, V_eq_W, toE_mem_W_iff, ← c.point_col_lab k z, ← c.point_col_lab k w]
  have h : c.point k (c.col k z) (c.lab k z) - c.point k (c.col k w) (c.lab k w) =
      comb c.B (c.col k z - c.col k w) + comb c.U (c.lab k z - c.lab k w) := by
    rw [comb_sub, comb_sub, point, point]; abel
  rw [h, AddSubgroup.add_mem_cancel_left _ (c.comb_B_mem_intW _), comb_U_mem_intW_iff, sub_eq_zero]

/-! ### Uniform vanishing of the transverse width -/

theorem scaled_eq (k : ℕ) (z : F.State k) : S.scaled k z =
    realComb c.B (grid (F.scale k) (c.col k z)) + realComb c.U (grid (F.scale k) (c.lab k z)) := by
  rw [realComb_grid, realComb_grid, ← smul_add, ← toE_add, ScalingLimit.scaled, ← toE_sub]
  congr 2
  conv_lhs => rw [← c.point_col_lab k z]
  rw [point, add_assoc, add_sub_cancel_left]

/-- The inverse coordinate map: a fixed linear left inverse of `(j, a) ↦ B j + U a`. -/
theorem exists_inverse : ∃ (G : E n →L[ℝ] (Fin c.d → ℝ)) (G' : E n →L[ℝ] (Fin c.e → ℝ)),
    ∀ x y, G (realComb c.B x + realComb c.U y) = x ∧ G' (realComb c.B x + realComb c.U y) = y := by
  let T : ((Fin c.d → ℝ) × (Fin c.e → ℝ)) →ₗ[ℝ] E n := (realComb c.B).coprod (realComb c.U)
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    have h0 : ∑ t, Sum.elim x y t • toE (Sum.elim c.B c.U t) = 0 := by
      rw [Fintype.sum_sum_type]
      simpa [T, realComb, Fintype.linearCombination_apply] using h
    have h1 := Fintype.linearIndependent_iff.1 c.linearIndependent_real _ h0
    exact Prod.ext (funext fun t => h1 (Sum.inl t)) (funext fun t => h1 (Sum.inr t))
  obtain ⟨g, hg⟩ := T.exists_leftInverse_of_injective hT
  refine ⟨(LinearMap.fst ℝ _ _ ∘ₗ g).toContinuousLinearMap,
    (LinearMap.snd ℝ _ _ ∘ₗ g).toContinuousLinearMap, fun x y => ?_⟩
  have h := LinearMap.congr_fun hg (x, y)
  simp only [T, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.id_apply] at h
  constructor <;> simp [h]

theorem realComb_equivV_symm (v : S.V) : realComb c.B (c.equivV.symm v) = v := by
  rw [← coe_equivV, ContinuousLinearEquiv.apply_symm_apply]

/-- Uniformly over the states, `a / L → 0` and `j / L` is close to the coordinates of `X_L z`,
which form a point of `D`. -/
theorem eventually_coords_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : F.State k, ‖grid (F.scale k) (c.lab k z)‖ < ε ∧
      dist (grid (F.scale k) (c.col k z))
        (c.equivV.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩) < ε := by
  obtain ⟨G, G', hG⟩ := c.exists_inverse
  have hC : 0 < ‖G‖ + ‖G'‖ + 1 := by positivity
  filter_upwards [S.eventually_dist_scaled_X_lt (div_pos hε hC)] with k hk z
  have hz := hk z
  rw [lt_div_iff₀ hC, dist_eq_norm] at hz
  set x := c.equivV.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩ with hx
  have hX : S.X k z = realComb c.B x + realComb c.U 0 := by
    rw [map_zero, add_zero, hx, realComb_equivV_symm]
  have h1 : G (S.scaled k z - S.X k z) = grid (F.scale k) (c.col k z) - x := by
    rw [map_sub, c.scaled_eq, hX, (hG _ _).1, (hG _ _).1]
  have h2 : G' (S.scaled k z - S.X k z) = grid (F.scale k) (c.lab k z) := by
    rw [map_sub, c.scaled_eq, hX, (hG _ _).2, (hG _ _).2, sub_zero]
  have h3 := norm_nonneg (S.scaled k z - S.X k z)
  constructor
  · rw [← h2]
    refine (G'.le_opNorm _).trans_lt ?_
    nlinarith [norm_nonneg G, norm_nonneg G']
  · rw [dist_eq_norm, ← h1]
    refine (G.le_opNorm _).trans_lt ?_
    nlinarith [norm_nonneg G, norm_nonneg G']

theorem coords_X_mem_body (k : ℕ) (z : F.State k) :
    c.equivV.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩ ∈ c.body := by
  change realComb c.B _ ∈ S.K
  rw [realComb_equivV_symm]
  exact S.X_mem_K k z

/-- Conversely every point of `D` is approximated by columns, uniformly. -/
theorem eventually_exists_col_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ c.body, ∃ z : F.State k, dist (grid (F.scale k) (c.col k z)) x < ε := by
  obtain ⟨G, _, hG⟩ := c.exists_inverse
  have hC : 0 < ‖G‖ + 1 := by positivity
  filter_upwards [eventually_exists_scaled_near S (div_pos hε hC)] with k hk x hx
  obtain ⟨z, hz⟩ := hk _ hx
  refine ⟨z, ?_⟩
  rw [lt_div_iff₀ hC, dist_eq_norm] at hz
  have hX : realComb c.B x = realComb c.B x + realComb c.U 0 := by rw [map_zero, add_zero]
  have h1 : G (S.scaled k z - realComb c.B x) = grid (F.scale k) (c.col k z) - x := by
    rw [map_sub, c.scaled_eq, (hG _ _).1, hX, (hG _ _).1]
  rw [dist_eq_norm, ← h1]
  refine (G.le_opNorm _).trans_lt ?_
  nlinarith [norm_nonneg G, norm_nonneg (S.scaled k z - realComb c.B x)]

/-! ### Complete columns -/

/-- The labels `S_L`. -/
noncomputable def labels (k : ℕ) : Finset (Fin c.e → ℤ) :=
  Finset.univ.image (c.lab k)

theorem mem_labels {k : ℕ} {a : Fin c.e → ℤ} : a ∈ c.labels k ↔ ∃ z, c.lab k z = a := by
  simp [labels]

theorem labels_nonempty (k : ℕ) : (c.labels k).Nonempty := Finset.univ_nonempty.image _

/-- The width `w = 1 + max |a|`. -/
noncomputable def width (k : ℕ) : ℝ := 1 + (c.labels k).sup' (c.labels_nonempty k) fun a => ‖a‖

theorem norm_le_width {k : ℕ} {a : Fin c.e → ℤ} (ha : a ∈ c.labels k) : ‖a‖ ≤ c.width k :=
  (Finset.le_sup' (fun a => ‖a‖) ha).trans (by rw [width]; linarith)

theorem norm_grid {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) (a : ι → ℤ) :
    ‖grid L a‖ = ‖a‖ / L := by
  have h : grid L a = L⁻¹ • fun t => (a t : ℝ) := rfl
  have h' : ‖fun t => (a t : ℝ)‖ = ‖a‖ := by
    have h0 : ∀ m : ℤ, ‖(m : ℝ)‖₊ = ‖m‖₊ := fun m => NNReal.eq (Int.norm_cast_real m)
    simp only [Pi.norm_def, h0]
  rw [h, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL, h', div_eq_inv_mul]

/-- `w = o(L)`. -/
theorem tendsto_width : Tendsto (fun k => c.width k / F.scale k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [c.eventually_coords_near (half_pos hε),
    (tendsto_scale_real (F := F)).eventually_gt_atTop (2 / ε)] with k hk hL
  have hpos := F.scale_cast_pos k
  have h1 : (c.labels k).sup' (c.labels_nonempty k) (fun a => ‖a‖) < ε / 2 * F.scale k := by
    rw [Finset.sup'_lt_iff]
    intro a ha
    obtain ⟨z, rfl⟩ := c.mem_labels.1 ha
    have := (hk z).1
    rwa [norm_grid hpos, div_lt_iff₀ hpos] at this
  have h0 : 0 ≤ c.width k := by
    obtain ⟨a, ha⟩ := c.labels_nonempty k
    exact (norm_nonneg a).trans (c.norm_le_width ha)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hpos, width]
  rw [div_lt_iff₀ hε] at hL
  nlinarith

theorem point_mulVec (k : ℕ) (j a) : D.A.mulVec (c.point k j a) = F.rhs k := by
  have h1 : D.A.mulVec (comb c.B j) = 0 := funext (c.comb_B_mem_intW j).1
  have h2 : D.A.mulVec (comb c.U a) = 0 := by
    rw [comb, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [Matrix.mulVec_smul, c.U_mem, smul_zero]
  rw [point, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, (S.base k).2.2, add_zero, add_zero]

/-- Above a compact subset of the interior, the only constraints on a label of size `o(L)` are those
in `I`, which do not depend on the column. The starting index is common to all columns and labels. -/
theorem eventually_point_mem {T : Set (Fin c.d → ℝ)} (hT : IsCompact T) (hTD : T ⊆ interior c.body)
    {r : ℕ → ℝ} (hr : Tendsto (fun k => r k / F.scale k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ j a, grid (F.scale k) j ∈ T → ‖a‖ ≤ r k →
      (∀ i ∈ tight S, 0 ≤ (S.base k).1 i + comb c.U a i) → c.point k j a ∈ D.fiber (F.rhs k) := by
  obtain ⟨s, hs, hslack⟩ := exists_common_slack S (hT.image c.equivV.continuous) (by
    rw [image_subset_iff, ← interior_body]; exact hTD)
  let R := (realComb c.U).toContinuousLinearMap
  have hC : 0 < ‖R‖ + 1 := by positivity
  filter_upwards [hslack, hr.eventually_lt_const (div_pos hs hC)] with k hk hrk j a hj ha hI
  have hpos := F.scale_cast_pos k
  refine ⟨fun i => ?_, c.point_mulVec k j a⟩
  by_cases hi : i ∈ tight S
  · have h1 := (c.comb_B_mem_intW j).2 i hi
    have h2 := hI i hi
    simpa [point, h1] using h2
  · have h1 := hk _ (mem_image_of_mem _ hj) i hi
    rw [coe_equivV, realComb_grid] at h1
    have h2 : |realComb c.U (grid (F.scale k) a) i| < s := by
      refine (PiLp.norm_apply_le (realComb c.U (grid (F.scale k) a)) i).trans_lt ?_
      refine (R.le_opNorm _).trans_lt ?_
      rw [norm_grid hpos]
      have h3 : ‖a‖ / F.scale k ≤ r k / F.scale k := by gcongr
      rw [lt_div_iff₀ hC] at hrk
      have h4 : 0 ≤ ‖a‖ / (F.scale k : ℝ) := by positivity
      nlinarith [norm_nonneg R]
    rw [realComb_grid] at h2
    have h3 := (abs_lt.1 h2).1
    simp only [WithLp.ofLp_smul, Pi.smul_apply, toE_apply, smul_eq_mul, offset] at h1 h3
    have h4 : 0 < ((c.point k j a i : ℤ) : ℝ) / F.scale k := by
      have : ((c.point k j a i : ℤ) : ℝ) / F.scale k = ((S.base k).1 i : ℝ) / F.scale k +
          (F.scale k : ℝ)⁻¹ * (comb c.B j i : ℤ) + (F.scale k : ℝ)⁻¹ * (comb c.U a i : ℤ) := by
        simp only [point, Pi.add_apply, Int.cast_add]; ring
      rw [this]; linarith
    have h5 : (0 : ℝ) < (c.point k j a i : ℤ) := by
      rwa [lt_div_iff₀ hpos, zero_mul] at h4
    have h6 : 0 < c.point k j a i := by exact_mod_cast h5
    exact h6.le

theorem tight_nonneg {k : ℕ} {a : Fin c.e → ℤ} (ha : a ∈ c.labels k) :
    ∀ i ∈ tight S, 0 ≤ (S.base k).1 i + comb c.U a i := by
  intro i hi
  obtain ⟨z, rfl⟩ := c.mem_labels.1 ha
  have h := z.2.1 i
  rw [← c.point_col_lab k z] at h
  simpa [point, (c.comb_B_mem_intW _).2 i hi] using h

/-- **Complete columns.** Every label is present in every column over a compact subset of the
interior. -/
theorem eventually_complete {T : Set (Fin c.d → ℝ)} (hT : IsCompact T)
    (hTD : T ⊆ interior c.body) :
    ∀ᶠ k in atTop, ∀ j, grid (F.scale k) j ∈ T → ∀ a ∈ c.labels k,
      c.point k j a ∈ D.fiber (F.rhs k) :=
  (c.eventually_point_mem hT hTD c.tendsto_width).mono fun _ hk j hj a ha =>
    hk j a hj (c.norm_le_width ha) (c.tight_nonneg ha)

/-- Complete columns, simultaneously for a finite list of shifts of `j`. -/
theorem eventually_complete_shift {T : Set (Fin c.d → ℝ)} (hT : IsCompact T)
    (hTD : T ⊆ interior c.body) (s : Finset (Fin c.d → ℤ)) :
    ∀ᶠ k in atTop, ∀ j, grid (F.scale k) j ∈ T → ∀ r ∈ s, ∀ a ∈ c.labels k,
      c.point k (j + r) a ∈ D.fiber (F.rhs k) := by
  obtain ⟨δ, hδ, hδT⟩ := hT.exists_cthickening_subset_open isOpen_interior hTD
  have hs : ∀ᶠ k in atTop, ∀ r ∈ s, ‖r‖ / F.scale k ≤ δ := by
    rw [Finset.eventually_all]
    intro r _
    filter_upwards [(tendsto_scale_real (F := F)).eventually_ge_atTop (‖r‖ / δ)] with k hk
    rwa [div_le_iff₀ (F.scale_cast_pos k), mul_comm, ← div_le_iff₀ hδ]
  filter_upwards [c.eventually_complete hT.cthickening hδT, hs] with k hk hsk j hj r hr a ha
  refine hk _ (mem_cthickening_of_dist_le _ _ _ _ hj ?_) a ha
  have : grid (F.scale k) (j + r) - grid (F.scale k) j = grid (F.scale k) r := by
    ext t; simp [grid]; ring
  rw [dist_eq_norm, this, norm_grid (F.scale_cast_pos k)]
  exact hsk r hr

/-- Conversely, every integer label satisfying the constraints in `I` and of size at most `w`
occurs. -/
theorem eventually_mem_labels_iff : ∀ᶠ k in atTop, ∀ a : Fin c.e → ℤ, ‖a‖ ≤ c.width k →
    (a ∈ c.labels k ↔ ∀ i ∈ tight S, 0 ≤ (S.base k).1 i + comb c.U a i) := by
  obtain ⟨x, hx⟩ := c.interior_body_nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hT : closedBall x (δ / 2) ⊆ interior c.body :=
    (closedBall_subset_ball (by linarith)).trans hball
  filter_upwards [c.eventually_point_mem (isCompact_closedBall x (δ / 2)) hT c.tendsto_width,
    c.eventually_exists_col_near (half_pos hδ)] with k hk hcol a ha
  refine ⟨c.tight_nonneg, fun hI => ?_⟩
  obtain ⟨z, hz⟩ := hcol x (interior_subset hx)
  exact c.mem_labels.2 ⟨⟨_, hk (c.col k z) a hz.le ha hI⟩, (c.col_lab_of_point rfl).2⟩

end Chart

/-! ### Counting lattice points with a uniform error -/

section Counting

open MeasureTheory
open scoped Pointwise

variable {d : ℕ}

theorem grid_injective {ι : Type*} {L : ℝ} (hL : 0 < L) :
    Function.Injective (grid L : (ι → ℤ) → ι → ℝ) := by
  intro a b h
  funext t
  have := congrFun h t
  simp only [grid, mul_eq_mul_left_iff, Int.cast_inj, inv_eq_zero] at this
  exact this.resolve_right hL.ne'

theorem finite_grid {Q : Set (Fin d → ℝ)} (hQ : Bornology.IsBounded Q) {L : ℝ} (hL : 0 < L) :
    {j : Fin d → ℤ | grid L j ∈ Q}.Finite := by
  obtain ⟨R, hR⟩ := hQ.subset_closedBall 0
  refine (finite_Icc (fun _ : Fin d => -⌈L * R⌉) fun _ => ⌈L * R⌉).subset fun j hj => ?_
  have h1 : ∀ t, |(j t : ℝ)| ≤ L * R := by
    intro t
    have h2 := (norm_le_pi_norm (grid L j) t).trans (mem_closedBall_zero_iff.1 (hR hj))
    rw [grid, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL,
      inv_mul_le_iff₀ hL] at h2
    exact h2
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have := (abs_le.1 (h1 t)).1
    have h3 := Int.le_ceil (L * R)
    have : (-⌈L * R⌉ : ℝ) ≤ j t := by linarith
    exact_mod_cast this
  · exact Int.cast_le.1 (((abs_le.1 (h1 t)).2).trans (Int.le_ceil (L * R)))

/-- Riemann sums over the lattice points of a bounded set with null boundary. -/
theorem tendsto_grid_sum {Q : Set (Fin d → ℝ)} (hQ : Bornology.IsBounded Q)
    (hQm : MeasurableSet Q) (hQf : volume (frontier Q) = 0) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (J : ℕ → Finset (Fin d → ℤ))
    (hJ : ∀ᶠ L : ℕ in atTop, ∀ j, j ∈ J L ↔ grid (L : ℝ) j ∈ Q) :
    Tendsto (fun L : ℕ => (∑ j ∈ J L, f (grid (L : ℝ) j)) / (L : ℝ) ^ d) atTop
      (𝓝 (∫ x in Q, f x)) := by
  classical
  have h := tendsto_tsum_div_pow_atTop_integral Q f hf hQ hQm hQf
  rw [Fintype.card_fin] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hJ] with L hL hJL
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hset : (Q ∩ (L : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d))) :
      Set (Fin d → ℝ))) = ((J L).image (grid (L : ℝ)) : Finset (Fin d → ℝ)) := by
    ext x
    simp only [mem_inter_iff, Finset.coe_image, mem_image, SetLike.mem_coe, hJL, mem_smul_set,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨hx, y, ⟨g, rfl⟩, rfl⟩
      have : grid (L : ℝ) g = (L : ℝ)⁻¹ • ∑ i, g i • (Pi.basisFun ℝ (Fin d)) i := by
        ext t; simp [grid, Pi.single_apply]
      exact ⟨g, this ▸ hx, this⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨hg, _, ⟨g, rfl⟩, ?_⟩
      ext t; simp [grid, Pi.single_apply]
  rw [hset, Finset.tsum_subtype', Finset.sum_image (grid_injective hL').injOn]

/-- An inner parallel body: a compact convex subset of the interior of nearly full volume. -/
theorem exists_inner {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : (interior K).Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ T ⊆ interior K, IsCompact T ∧ Convex ℝ T ∧ volume.real K - η < volume.real T := by
  obtain ⟨p, hp⟩ := hne
  have hlim : Tendsto (fun s : ℝ => |s ^ d| * volume.real K) (𝓝[<] 1) (𝓝 (volume.real K)) := by
    have : Continuous fun s : ℝ => |s ^ d| * volume.real K := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs1⟩ := ((hlim.eventually_const_lt (sub_lt_self _ hη)).and
    (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  refine ⟨AffineMap.homothety p s '' K, ?_, hK.image (AffineMap.homothety_continuous p s),
    hconv.affine_image _, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine hconv.combo_interior_self_subset_interior (a := 1 - s) (b := s) (by linarith [hs1.2])
      hs1.1.le (by ring) ?_
    refine ⟨(1 - s) • p, smul_mem_smul_set hp, s • x, smul_mem_smul_set hx, ?_⟩
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  · have : volume.real (AffineMap.homothety p s '' K) = |s ^ d| * volume.real K := by
      simp only [Measure.real, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), Module.finrank_fin_fun]
    rw [this]
    exact hs

/-- An outer parallel body of nearly the same volume. -/
theorem exists_outer {K : Set (Fin d → ℝ)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ volume.real (cthickening δ K) < volume.real K + η := by
  have h := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure (Fin d → ℝ))) hK
  have h' := (ENNReal.tendsto_toReal hK.measure_lt_top.ne).comp h
  have h'' := (h'.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const
    (lt_add_of_pos_right _ hη)
  obtain ⟨δ, h1, h2⟩ := (h''.and (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  exact ⟨δ, h2.1, h2.2, h1⟩

/-- **Counting with a uniform error.** The error is uniform over all sets `J` of lattice points
between an inner and an outer parallel body. -/
theorem exists_uniform_count {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : (interior K).Nonempty) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ interior K, IsCompact T ∧ ∃ δ > 0, ∀ᶠ L : ℕ in atTop, ∀ J : Finset (Fin d → ℤ),
      (∀ j, grid (L : ℝ) j ∈ T → j ∈ J) → (∀ j ∈ J, grid (L : ℝ) j ∈ cthickening δ K) →
        |(∑ j ∈ J, f (grid (L : ℝ) j)) / (L : ℝ) ^ d - ∫ x in K, f x| < ε := by
  classical
  obtain ⟨C, hC⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hC0 : 0 < |C| + 1 := by positivity
  set η := ε / (8 * (|C| + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨T, hTK, hT, hTc, hTv⟩ := exists_inner hK hconv hne hη
  obtain ⟨δ, hδ, hδ1, hδv⟩ := exists_outer hK hη
  refine ⟨T, hTK, hT, δ, hδ, ?_⟩
  set O := cthickening δ K with hO
  have hOc : IsCompact O := hK.cthickening
  have hKO : K ⊆ O := self_subset_cthickening K
  have hTO : T ⊆ O := (hTK.trans interior_subset).trans hKO
  have hbound : ∀ x ∈ O, |f x| ≤ |C| + 1 := fun x hx =>
    (hC x (cthickening_mono hδ1 K hx)).trans ((le_abs_self C).trans (by linarith))
  let N : Set (Fin d → ℝ) → ℕ → Finset (Fin d → ℤ) := fun Q L =>
    if h : {j : Fin d → ℤ | grid (L : ℝ) j ∈ Q}.Finite then h.toFinset else ∅
  have hN : ∀ Q, IsCompact Q → ∀ L : ℕ, 0 < L → ∀ j, j ∈ N Q L ↔ grid (L : ℝ) j ∈ Q := by
    intro Q hQ L hL j
    have h := finite_grid hQ.isBounded (Nat.cast_pos.2 hL : (0 : ℝ) < L)
    simp [N, h]
  have hN' : ∀ Q, IsCompact Q → ∀ᶠ L : ℕ in atTop, ∀ j, j ∈ N Q L ↔ grid (L : ℝ) j ∈ Q :=
    fun Q hQ => (eventually_gt_atTop 0).mono fun L hL => hN Q hQ L hL
  have h1 := tendsto_grid_sum hT.isBounded hT.measurableSet (hTc.addHaar_frontier volume) hf
    (N T) (hN' T hT)
  have h2 := tendsto_grid_sum hT.isBounded hT.measurableSet (hTc.addHaar_frontier volume)
    (continuous_const (y := (1 : ℝ))) (N T) (hN' T hT)
  have h3 := tendsto_grid_sum hOc.isBounded hOc.measurableSet
    ((hconv.cthickening δ).addHaar_frontier volume) (continuous_const (y := (1 : ℝ))) (N O)
    (hN' O hOc)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul] at h2 h3
  have hvol : volume.real O - volume.real T < 2 * η := by linarith
  have hint : |(∫ x in K, f x) - ∫ x in T, f x| ≤ (|C| + 1) * η := by
    have hTK' : T ⊆ K := hTK.trans interior_subset
    rw [← setIntegral_sdiff hT.measurableSet (hf.continuousOn.integrableOn_compact hK) hTK']
    have hlt : volume (K \ T) < ⊤ := (measure_mono sdiff_subset).trans_lt hK.measure_lt_top
    refine (norm_setIntegral_le_of_norm_le_const (f := f) (C := |C| + 1) hlt
      fun x hx => hbound x (hKO hx.1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    rw [measureReal_sdiff hTK' hT.measurableSet hK.measure_lt_top.ne]
    linarith
  filter_upwards [eventually_gt_atTop 0, (Metric.tendsto_nhds.1 h1) (ε / 4) (by positivity),
    (h3.sub h2).eventually_lt_const hvol] with L hL hL1 hL2 J hJT hJO
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hsub : N T L ⊆ J := fun j hj => hJT j ((hN T hT L hL j).1 hj)
  have hsub' : J ⊆ N O L := fun j hj => (hN O hOc L hL j).2 (hJO j hj)
  have h4 : |∑ j ∈ J \ N T L, f (grid (L : ℝ) j)| ≤ (|C| + 1) * ((N O L).card - (N T L).card) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      hbound _ (hJO j (Finset.mem_sdiff.1 hj).1)).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have : ((J.card : ℕ) : ℝ) ≤ (N O L).card := by exact_mod_cast Finset.card_le_card hsub'
    linarith
  have h5 : |(∑ j ∈ J \ N T L, f (grid (L : ℝ) j)) / (L : ℝ) ^ d| ≤ (|C| + 1) * (2 * η) := by
    rw [abs_div, abs_of_pos hLd, div_le_iff₀ hLd]
    refine h4.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    rw [← sub_div, div_lt_iff₀ hLd] at hL2
    exact hL2.le
  have h6 : (∑ j ∈ J, f (grid (L : ℝ) j)) / (L : ℝ) ^ d =
      (∑ j ∈ J \ N T L, f (grid (L : ℝ) j)) / (L : ℝ) ^ d +
        (∑ j ∈ N T L, f (grid (L : ℝ) j)) / (L : ℝ) ^ d := by
    rw [← add_div, Finset.sum_sdiff hsub]
  have h7 : (|C| + 1) * η = ε / 8 := by rw [hηdef]; field_simp
  rw [Real.dist_eq] at hL1
  rw [h6]
  rw [abs_lt] at hL1 ⊢
  have h8 := abs_le.1 h5
  have h9 := abs_le.1 hint
  constructor <;> linarith [h8.1, h8.2, h9.1, h9.2, hL1.1, hL1.2]

end Counting

/-! ### Vertices of the limit body -/

/-- An extreme point of `K` is determined by the constraints that are active there, so `K` has
finitely many extreme points and is their convex hull. -/
theorem exists_finset_convexHull : ∃ s : Finset (E n), S.K = convexHull ℝ (s : Set (E n)) := by
  classical
  obtain ⟨c, hc⟩ := exists_halfspaces S
  have hmem : ∀ x, x ∈ S.K ↔ x ∈ W S ∧ ∀ i, c i ≤ x i := fun x => by
    conv_lhs => rw [hc]
    rfl
  let act : E n → Finset (Fin n) := fun x => {i | x i = c i}
  have hinj : InjOn act (S.K.extremePoints ℝ) := by
    intro x hx y hy hxy
    have hxK := (hmem x).1 hx.1
    have hyK := (hmem y).1 hy.1
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
        c i ≤ x i + t * (y i - x i) ∧ c i ≤ x i - t * (y i - x i) := by
      rw [eventually_all]
      intro i
      by_cases hi : x i = c i
      · have hi' : y i = c i := by
          have : i ∈ act x := by simp [act, hi]
          rw [hxy] at this
          simpa [act] using this
        exact Eventually.of_forall fun t => by simp [hi, hi']
      · have hlt : c i < x i := lt_of_le_of_ne (hxK.2 i) (Ne.symm hi)
        have h1 : Tendsto (fun t : ℝ => x i + t * (y i - x i)) (𝓝[>] 0) (𝓝 (x i)) := by
          have : Continuous fun t : ℝ => x i + t * (y i - x i) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ => x i - t * (y i - x i)) (𝓝[>] 0) (𝓝 (x i)) := by
          have : Continuous fun t : ℝ => x i - t * (y i - x i) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (h1.eventually_const_le hlt).and (h2.eventually_const_le hlt)
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hd : y - x ∈ W S := (W S).sub_mem hyK.1 hxK.1
    have h1 : x + t • (y - x) ∈ S.K :=
      (hmem _).2 ⟨(W S).add_mem hxK.1 ((W S).smul_mem _ hd), fun i => by simpa using (ht i).1⟩
    have h2 : x - t • (y - x) ∈ S.K :=
      (hmem _).2 ⟨(W S).sub_mem hxK.1 ((W S).smul_mem _ hd), fun i => by simpa using (ht i).2⟩
    have h3 : x ∈ openSegment ℝ (x + t • (y - x)) (x - t • (y - x)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h4 := ((mem_extremePoints.1 hx).2 _ h1 _ h2 h3).1
    have h5 : t • (y - x) = 0 := by simpa using h4
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_left (ne_of_gt ht0))).symm
  have hfin : (S.K.extremePoints ℝ).Finite := Finite.of_finite_image (toFinite _) hinj
  refine ⟨hfin.toFinset, ?_⟩
  have h := closure_convexHull_extremePoints S.isCompact (convex_K S)
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at h
  rw [Finite.coe_toFinset, h]

/-! ### Columns of a label or of an edge type -/

namespace Chart

open MeasureTheory

variable {S} (c : Chart S)

/-- The set `J_a` of columns containing the label `a`. -/
noncomputable def cols (k : ℕ) (a : Fin c.e → ℤ) : Finset (Fin c.d → ℤ) :=
  {z : F.State k | c.lab k z = a}.toFinite.toFinset.image (c.col k)

theorem mem_cols {k : ℕ} {a : Fin c.e → ℤ} {j : Fin c.d → ℤ} :
    j ∈ c.cols k a ↔ c.point k j a ∈ D.fiber (F.rhs k) := by
  simp only [cols, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    rw [c.point_col_lab]
    exact z.2
  · intro h
    have := c.col_lab_of_point (k := k) (z := ⟨_, h⟩) rfl
    exact ⟨⟨_, h⟩, this.2, this.1⟩

theorem mem_labels_of_mem_cols {k : ℕ} {a : Fin c.e → ℤ} {j : Fin c.d → ℤ} (h : j ∈ c.cols k a) :
    a ∈ c.labels k := by
  simp only [cols, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq] at h
  obtain ⟨z, hz, -⟩ := h
  exact c.mem_labels.2 ⟨z, hz⟩

/-- The set `J_e` of initial columns on which the edge from `(j, a)` to `(j + r, a')` exists. -/
noncomputable def edgeCols (k : ℕ) (a : Fin c.e → ℤ) (r : Fin c.d → ℤ) (a' : Fin c.e → ℤ) :
    Finset (Fin c.d → ℤ) :=
  {j ∈ c.cols k a | j + r ∈ c.cols k a'}

theorem edgeCols_self (k : ℕ) (a : Fin c.e → ℤ) : c.edgeCols k a 0 a = c.cols k a := by
  simp [edgeCols]

/-- Every move is `g = B r_g + U σ_g`. -/
theorem exists_move_coords {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    ∃ r σ, g = comb c.B r + comb c.U σ := c.exists_comb g (D.mulVec_eq_zero g hg)

theorem point_add (k : ℕ) (j r : Fin c.d → ℤ) (a σ : Fin c.e → ℤ) :
    c.point k j a + (comb c.B r + comb c.U σ) = c.point k (j + r) (a + σ) := by
  rw [point, point, comb_add, comb_add]; abel

/-- **Counting columns.** The error is uniform over the varying labels, for a finite list of shifts.
The columns `J_a` are the case `r = 0`, `a' = a`. -/
theorem eventually_edge_count {f : (Fin c.d → ℝ) → ℝ} (hf : Continuous f)
    (s : Finset (Fin c.d → ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ a ∈ c.labels k, ∀ a' ∈ c.labels k, ∀ r ∈ s,
      |(∑ j ∈ c.edgeCols k a r a', f (grid (F.scale k) j)) / (F.scale k : ℝ) ^ c.d -
        ∫ x in c.body, f x| < ε := by
  classical
  obtain ⟨T, hTD, hT, δ, hδ, h⟩ :=
    exists_uniform_count c.isCompact_body c.convex_body c.interior_body_nonempty hf hε
  filter_upwards [F.tendsto_scale.eventually h, c.eventually_complete hT hTD,
    c.eventually_complete_shift hT hTD s, c.eventually_coords_near hδ]
    with k hk hcomp hshift hnear a ha a' ha' r hr
  refine hk _ (fun j hj => ?_) fun j hj => ?_
  · exact Finset.mem_filter.2 ⟨c.mem_cols.2 (hcomp j hj a ha),
      c.mem_cols.2 (hshift j hj r hr a' ha')⟩
  · have hj' := c.mem_cols.1 (Finset.mem_filter.1 hj).1
    have h1 := (hnear ⟨_, hj'⟩).2
    rw [(c.col_lab_of_point (k := k) (z := ⟨_, hj'⟩) rfl).1] at h1
    exact mem_cthickening_of_dist_le _ _ _ _ (c.coords_X_mem_body k _) h1.le

/-- Sandwich between parallel bodies, uniform in the labels: the inner inclusion holds on every
compact subset of the interior, the outer one on every neighborhood of `D`. -/
theorem eventually_edge_sandwich {T : Set (Fin c.d → ℝ)} (hT : IsCompact T)
    (hTD : T ⊆ interior c.body) {δ : ℝ} (hδ : 0 < δ) (s : Finset (Fin c.d → ℤ)) :
    ∀ᶠ k in atTop, ∀ a ∈ c.labels k, ∀ a' ∈ c.labels k, ∀ r ∈ s, ∀ j,
      (grid (F.scale k) j ∈ T → j ∈ c.edgeCols k a r a') ∧
        (j ∈ c.edgeCols k a r a' → grid (F.scale k) j ∈ cthickening δ c.body) := by
  classical
  filter_upwards [c.eventually_complete hT hTD, c.eventually_complete_shift hT hTD s,
    c.eventually_coords_near hδ] with k hcomp hshift hnear a ha a' ha' r hr j
  refine ⟨fun hj => Finset.mem_filter.2 ⟨c.mem_cols.2 (hcomp j hj a ha),
      c.mem_cols.2 (hshift j hj r hr a' ha')⟩, fun hj => ?_⟩
  have hj' := c.mem_cols.1 (Finset.mem_filter.1 hj).1
  have h1 := (hnear ⟨_, hj'⟩).2
  rw [(c.col_lab_of_point (k := k) (z := ⟨_, hj'⟩) rfl).1] at h1
  exact mem_cthickening_of_dist_le _ _ _ _ (c.coords_X_mem_body k _) h1.le

/-- **Counting with varying weights.** Only the average of `|t_e|` over the labels is bounded; no
bound on a single weight is needed. An edge type is a triple `e = (a, r, a')`. -/
theorem eventually_weighted_count {f : (Fin c.d → ℝ) → ℝ} (hf : Continuous f)
    (s : Finset (Fin c.d → ℤ)) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (Θ : Finset ((Fin c.e → ℤ) × (Fin c.d → ℤ) × (Fin c.e → ℤ)))
      (t : (Fin c.e → ℤ) × (Fin c.d → ℤ) × (Fin c.e → ℤ) → ℝ),
      (∀ e ∈ Θ, e.1 ∈ c.labels k ∧ e.2.1 ∈ s ∧ e.2.2 ∈ c.labels k) →
      ((c.labels k).card : ℝ)⁻¹ * ∑ e ∈ Θ, |t e| ≤ M →
      |((c.labels k).card : ℝ)⁻¹ * ∑ e ∈ Θ, t e *
          ((∑ j ∈ c.edgeCols k e.1 e.2.1 e.2.2, f (grid (F.scale k) j)) / (F.scale k : ℝ) ^ c.d) -
        (((c.labels k).card : ℝ)⁻¹ * ∑ e ∈ Θ, t e) * ∫ x in c.body, f x| < ε := by
  have hM : 0 < |M| + 1 := by positivity
  filter_upwards [c.eventually_edge_count hf s (div_pos hε hM)] with k hk Θ t hΘ ht
  have hh : (0 : ℝ) ≤ ((c.labels k).card : ℝ)⁻¹ := by positivity
  rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hh]
  calc _ ≤ ((c.labels k).card : ℝ)⁻¹ * ∑ e ∈ Θ, |t e| * (ε / (|M| + 1)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e he => ?_)) hh
        rw [← mul_sub, abs_mul]
        obtain ⟨h1, h2, h3⟩ := hΘ e he
        exact mul_le_mul_of_nonneg_left (hk _ h1 _ h3 _ h2).le (abs_nonneg _)
    _ = (((c.labels k).card : ℝ)⁻¹ * ∑ e ∈ Θ, |t e|) * (ε / (|M| + 1)) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ |M| * (ε / (|M| + 1)) := by
        exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self M)) (by positivity)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hM]
        nlinarith

/-- Summation over the states, column by column. -/
theorem sum_states (k : ℕ) (f : (Fin c.d → ℤ) → ℝ) :
    ∑ z : F.State k, f (c.col k z) = ∑ a ∈ c.labels k, ∑ j ∈ c.cols k a, f j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := c.lab k) (t := c.labels k)
    fun z _ => c.mem_labels.2 ⟨z, rfl⟩]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cols, Finset.sum_image]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    simp
  · intro z hz w hw h
    simp only [Finite.coe_toFinset, mem_ofPred_eq] at hz hw
    apply Subtype.ext
    rw [← c.point_col_lab k z, ← c.point_col_lab k w, h, hz, hw]

/-- Riemann sums over all states, normalized by `h L^d`. -/
theorem tendsto_sum_states {f : (Fin c.d → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun k => (∑ z : F.State k, f (grid (F.scale k) (c.col k z))) /
      ((c.labels k).card * (F.scale k : ℝ) ^ c.d)) atTop (𝓝 (∫ x in c.body, f x)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [c.eventually_edge_count hf {0} (half_pos hε)] with k hk
  have hh : (0 : ℝ) < (c.labels k).card := Nat.cast_pos.2 (c.labels_nonempty k).card_pos
  have h1 : (∑ z : F.State k, f (grid (F.scale k) (c.col k z))) /
      ((c.labels k).card * (F.scale k : ℝ) ^ c.d) - ∫ x in c.body, f x =
      ((c.labels k).card : ℝ)⁻¹ * ∑ a ∈ c.labels k,
        ((∑ j ∈ c.cols k a, f (grid (F.scale k) j)) / (F.scale k : ℝ) ^ c.d -
          ∫ x in c.body, f x) := by
    rw [c.sum_states k fun j => f (grid (F.scale k) j), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hh.ne', ← Finset.sum_div,
      div_mul_eq_div_div_swap, inv_mul_eq_div]
  rw [Real.dist_eq, h1, abs_mul, abs_of_nonneg (inv_nonneg.2 hh.le), inv_mul_lt_iff₀ hh]
  calc _ ≤ ∑ a ∈ c.labels k, ε / 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        have := hk a ha a ha 0 (Finset.mem_singleton_self 0)
        rw [edgeCols_self] at this
        exact this.le
    _ = (c.labels k).card * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < _ := by nlinarith

theorem volume_body_pos : 0 < volume.real c.body :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ c.interior_body_nonempty).ne'
    c.isCompact_body.measure_lt_top.ne

/-- `M = |F_L| ∼ h L^d |D|`. -/
theorem tendsto_card : Tendsto (fun k => (Fintype.card (F.State k) : ℝ) /
    ((c.labels k).card * (F.scale k : ℝ) ^ c.d)) atTop (𝓝 (volume.real c.body)) := by
  have h := c.tendsto_sum_states (continuous_const (y := (1 : ℝ)))
  simpa using h

/-- The law of `j / L` under `μ_L` converges to normalized volume on `D`. -/
theorem tendsto_average_col {f : (Fin c.d → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun k => (Fintype.card (F.State k) : ℝ)⁻¹ *
      ∑ z : F.State k, f (grid (F.scale k) (c.col k z))) atTop
      (𝓝 ((volume.real c.body)⁻¹ * ∫ x in c.body, f x)) := by
  have h := (c.tendsto_sum_states hf).div c.tendsto_card c.volume_body_pos.ne'
  rw [← div_eq_inv_mul]
  refine h.congr fun k => ?_
  have hh : (0 : ℝ) < (c.labels k).card := Nat.cast_pos.2 (c.labels_nonempty k).card_pos
  have hL := F.scale_cast_pos k
  have hM : (0 : ℝ) < Fintype.card (F.State k) := Nat.cast_pos.2 Fintype.card_pos
  simp only [Pi.div_apply]
  field_simp

/-- Normalized volume on `K` is the image of normalized volume on `D`. The constant Jacobian of `B`
cancels. -/
theorem integral_cond_eq (g : S.V → ℝ) :
    ∫ v, g v ∂ProbabilityTheory.cond volume {v : S.V | (v : E n) ∈ S.K} =
      (volume.real c.body)⁻¹ * ∫ x in c.body, g (c.equivV x) := by
  set Kv : Set S.V := {v : S.V | (v : E n) ∈ S.K} with hKv
  have he : MeasurableEmbedding c.equivV := c.equivV.toHomeomorph.measurableEmbedding
  let μ' : Measure S.V := (volume : Measure (Fin c.d → ℝ)).map c.equivV
  have hμ : (volume : Measure S.V) = Measure.addHaarScalarFactor volume μ' • μ' :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set q := Measure.addHaarScalarFactor (volume : Measure S.V) μ' with hq
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, zero_smul] at hμ
    exact (NeZero.ne (volume : Measure S.V)) hμ
  have h1 : (volume : Measure S.V) Kv = q * volume c.body := by
    rw [hμ, smul_apply, he.map_apply, ← body_eq_preimage]
    rfl
  have h2 : ∫ v in Kv, g v = q * ∫ x in c.body, g (c.equivV x) := by
    rw [hμ, Measure.restrict_smul, integral_smul_nnreal_measure, he.setIntegral_map,
      ← body_eq_preimage]
    rfl
  rw [ProbabilityTheory.cond, integral_smul_measure, h2, h1, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.coe_toReal, mul_inv]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  rw [Measure.real]
  field_simp

/-- `sup_z |B (j/L) - X_L z| → 0`. -/
theorem eventually_dist_equivV_X {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : F.State k, dist (c.equivV (grid (F.scale k) (c.col k z)))
      ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩ < ε := by
  have hu := c.equivV.toContinuousLinearMap.uniformContinuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  filter_upwards [c.eventually_coords_near hδ] with k hk z
  have := h (hk z).2
  simpa using this

end Chart

/-! ### Two maps onto the limit -/

/-- The nearest-point map of a compact convex set does not increase distances. -/
theorem dist_nearestPoint_nearestPoint_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) (x y : H) :
    dist (nearestPoint K x) (nearestPoint K y) ≤ dist x y := by
  have key : ∀ u, ∀ w ∈ K, inner ℝ (u - nearestPoint K u) (w - nearestPoint K u) ≤ 0 := by
    intro u
    refine (norm_eq_iInf_iff_real_inner_le_zero hconv (nearestPoint_mem hK hne u)).1 ?_
    have : Nonempty K := hne.to_subtype
    refine le_antisymm (le_ciInf fun w => ?_)
      (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
        (⟨_, nearestPoint_mem hK hne u⟩ : K))
    simpa [dist_eq_norm] using dist_nearestPoint_le hK u w.2
  set p := nearestPoint K x
  set q := nearestPoint K y
  have h1 := key x q (nearestPoint_mem hK hne y)
  have h2 := key y p (nearestPoint_mem hK hne x)
  have h3 : ‖p - q‖ * ‖p - q‖ ≤ ‖x - y‖ * ‖p - q‖ := by
    refine le_trans ?_ (real_inner_le_norm (x - y) (p - q))
    rw [← real_inner_self_eq_norm_mul_norm]
    have h4 : inner ℝ (x - y) (p - q) - inner ℝ (p - q) (p - q) =
        -inner ℝ (x - p) (q - p) - inner ℝ (y - q) (p - q) := by
      rw [← neg_sub p q, inner_neg_right, neg_neg, ← inner_sub_left, ← inner_sub_left]
      congr 1
      abel
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  rcases (norm_nonneg (p - q)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h3 h

/-- Averages of a continuous function along two uniformly close families of points have the same
limit. -/
theorem tendsto_average_sub {α : Type*} [PseudoMetricSpace α] {K : Set α} (hK : IsCompact K)
    {g : α → ℝ} (hg : Continuous g) {p q : ∀ k, F.State k → α} (hp : ∀ k z, p k z ∈ K)
    (hpq : ∀ δ > 0, ∀ᶠ k in atTop, ∀ z, dist (p k z) (q k z) < δ) :
    Tendsto (fun k => (Fintype.card (F.State k) : ℝ)⁻¹ * ∑ z, g (p k z) -
      (Fintype.card (F.State k) : ℝ)⁻¹ * ∑ z, g (q k z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt g (fun _ _ => hg.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε)))
  filter_upwards [hpq δ hδ] with k hk
  have hM : (0 : ℝ) < Fintype.card (F.State k) := Nat.cast_pos.2 Fintype.card_pos
  rw [Real.dist_0_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hM.le), inv_mul_lt_iff₀ hM]
  calc _ ≤ ∑ _z : F.State k, ε / 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        have h2 : dist (g (p k z)) (g (q k z)) < ε / 2 := hu (hk z) (hp k z)
        rw [Real.dist_eq] at h2
        exact h2.le
    _ = Fintype.card (F.State k) * (ε / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < _ := by nlinarith

open MeasureTheory in
/-- **Convergence of the measures.** The law of `X_L` under the uniform law `μ_L` converges to
normalized volume `ν` on `K`. The test function is continuous on `V`; it need not be bounded, since
`K` is compact. -/
theorem tendsto_average_X {g : S.V → ℝ} (hg : Continuous g) :
    Tendsto (fun k => (Fintype.card (F.State k) : ℝ)⁻¹ *
      ∑ z : F.State k, g ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩) atTop
      (𝓝 (∫ v, g v ∂ProbabilityTheory.cond volume {v : S.V | (v : E n) ∈ S.K})) := by
  obtain ⟨c⟩ := nonempty_chart S
  rw [c.integral_cond_eq g]
  have h := c.tendsto_average_col (hg.comp c.equivV.continuous)
  have hK : IsCompact {v : S.V | (v : E n) ∈ S.K} :=
    (Submodule.isClosed_of_finiteDimensional S.V).isClosedEmbedding_subtypeVal.isCompact_preimage
      S.isCompact
  have hdiff := tendsto_average_sub (F := F) hK hg
    (p := fun k z => ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩)
    (q := fun k z => c.equivV (grid (F.scale k) (c.col k z))) S.X_mem_K fun δ hδ =>
      (c.eventually_dist_equivV_X hδ).mono fun k hk z => by rw [dist_comm]; exact hk z
  simpa using hdiff.add h

namespace Chart
open MeasureTheory

variable {S} (c : Chart S)

/-- The body `D` as a subset of Euclidean space `ℝᵈ`. -/
def bodyE : Set (E c.d) := {x | x.ofLp ∈ c.body}

theorem isCompact_bodyE : IsCompact c.bodyE :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin c.d => ℝ).toHomeomorph.isCompact_preimage.2
    c.isCompact_body

theorem convex_bodyE : Convex ℝ c.bodyE :=
  c.convex_body.linear_preimage (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin c.d => ℝ).toLinearMap

theorem bodyE_nonempty : c.bodyE.Nonempty := by
  obtain ⟨x, hx⟩ := c.interior_body_nonempty
  exact ⟨WithLp.toLp 2 x, interior_subset (s := c.body) hx⟩

/-- `π_L z`, the point of `D` nearest to `j / L` in the Euclidean distance of the lattice
coordinates. -/
noncomputable def proj (k : ℕ) (z : F.State k) : E c.d :=
  nearestPoint c.bodyE (WithLp.toLp 2 (grid (F.scale k) (c.col k z)))

theorem proj_mem (k : ℕ) (z : F.State k) : c.proj k z ∈ c.bodyE :=
  nearestPoint_mem c.isCompact_bodyE c.bodyE_nonempty _

/-- The isomorphism `B` on Euclidean space. -/
noncomputable def equivE : E c.d ≃L[ℝ] S.V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin c.d => ℝ).trans c.equivV

theorem equivE_apply (x : E c.d) : c.equivE x = c.equivV x.ofLp := rfl

/-- `sup_z |π_L z - B⁻¹ X_L z| → 0`. -/
theorem eventually_dist_proj_coords {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : F.State k, dist (c.proj k z)
      (c.equivE.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩) < ε := by
  have hu := (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin c.d => ℝ).symm.toContinuousLinearMap.uniformContinuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  filter_upwards [c.eventually_coords_near hδ] with k hk z
  have h1 : dist (WithLp.toLp 2 (grid (F.scale k) (c.col k z)))
      (c.equivE.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩) < ε / 2 := h (hk z).2
  have h2 := dist_nearestPoint_le c.isCompact_bodyE
    (WithLp.toLp 2 (grid (F.scale k) (c.col k z)))
    (y := c.equivE.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩) (c.coords_X_mem_body k z)
  refine (dist_triangle_left _ _ (WithLp.toLp 2 (grid (F.scale k) (c.col k z)))).trans_lt ?_
  rw [proj]
  linarith

/-- `sup_z |B π_L z - X_L z| → 0`. -/
theorem eventually_dist_proj_X {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : F.State k, dist (c.equivE (c.proj k z))
      ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩ < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    c.equivE.toContinuousLinearMap.uniformContinuous ε hε
  filter_upwards [c.eventually_dist_proj_coords hδ] with k hk z
  simpa using h (hk z)

/-- The law of `π_L` under `μ_L` converges to normalized volume on `D`. -/
theorem tendsto_average_proj {f : (Fin c.d → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun k => (Fintype.card (F.State k) : ℝ)⁻¹ * ∑ z, f (c.proj k z).ofLp) atTop
      (𝓝 ((volume.real c.body)⁻¹ * ∫ x in c.body, f x)) := by
  have hf' : Continuous fun x : E c.d => f x.ofLp := by fun_prop
  have hu := (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin c.d => ℝ).symm.toContinuousLinearMap.uniformContinuous
  have h := tendsto_average_sub (F := F) c.isCompact_bodyE hf' (p := c.proj)
    (q := fun k z => WithLp.toLp 2 (grid (F.scale k) (c.col k z))) c.proj_mem fun δ hδ => by
      obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1 hu (δ / 2) (half_pos hδ)
      filter_upwards [c.eventually_coords_near hη, c.eventually_dist_proj_coords (half_pos hδ)]
        with k hk hk' z
      have h1 : dist (WithLp.toLp 2 (grid (F.scale k) (c.col k z)))
        (c.equivE.symm ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩) < δ / 2 := h (hk z).2
      exact (dist_triangle_right _ _ _).trans_lt (by linarith [hk' z])
  simpa using h.add (c.tendsto_average_col hf)

/-- **Metric comparison for `π_L`.** The lower bound has no error term, because the projection does
not increase distances. The hypothesis `hG` is supplied by `Geometry.family_dist_scaled`. -/
theorem proj_metric_of_dist_comparison {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hG : ∀ (k : ℕ) (x y : F.State k),
      a * (F.scale k * dist (S.scaled k x) (S.scaled k y)) ≤ (F.graph k).dist x y ∧
        ((F.graph k).dist x y : ℝ) ≤ H * (F.scale k * dist (S.scaled k x) (S.scaled k y))) :
    ∃ a' H' : ℝ, 0 < a' ∧ 0 < H' ∧
      (∀ k, ∀ z w : F.State k,
        a' * dist (c.proj k z) (c.proj k w) ≤ (F.graph k).dist z w / F.scale k) ∧
      ∀ δ > 0, ∀ᶠ k in atTop, ∀ z w : F.State k,
        (F.graph k).dist z w / F.scale k ≤ H' * dist (c.proj k z) (c.proj k w) + δ := by
  obtain ⟨G, _, hGi⟩ := c.exists_inverse
  let P := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin c.d => ℝ).symm.toContinuousLinearMap ∘L G
  let Q := c.equivE.toContinuousLinearMap
  have hP : 0 < ‖P‖ + 1 := by positivity
  have hQ : 0 < ‖Q‖ + 1 := by positivity
  refine ⟨a / (‖P‖ + 1), H * (‖Q‖ + 1), by positivity, by positivity, fun k z w => ?_,
    fun δ hδ => ?_⟩
  · have hpos := F.scale_cast_pos k
    have h1 : ∀ z : F.State k, P (S.scaled k z) =
        WithLp.toLp 2 (grid (F.scale k) (c.col k z)) := by
      intro z
      change WithLp.toLp 2 (G (S.scaled k z)) = _
      rw [c.scaled_eq, (hGi _ _).1]
    have h2 : dist (c.proj k z) (c.proj k w) ≤ (‖P‖ + 1) * dist (S.scaled k z) (S.scaled k w) := by
      refine (dist_nearestPoint_nearestPoint_le c.isCompact_bodyE c.convex_bodyE
        c.bodyE_nonempty _ _).trans ?_
      rw [← h1, ← h1, dist_eq_norm, dist_eq_norm, ← map_sub]
      refine (P.le_opNorm _).trans ?_
      gcongr
      linarith
    rw [le_div_iff₀ hpos]
    refine le_trans ?_ (hG k z w).1
    calc _ ≤ a / (‖P‖ + 1) * ((‖P‖ + 1) * dist (S.scaled k z) (S.scaled k w)) * F.scale k := by
          gcongr
      _ = _ := by field_simp
  · have hε : 0 < δ / (4 * H) := by positivity
    filter_upwards [S.eventually_dist_scaled_X_lt hε, c.eventually_dist_proj_X hε] with k hk hk' z w
    have hpos := F.scale_cast_pos k
    have hz := hk z
    have hw := hk w
    have hz' := hk' z
    have hw' := hk' w
    have h1 : dist (c.equivE (c.proj k z)) (c.equivE (c.proj k w)) ≤
        (‖Q‖ + 1) * dist (c.proj k z) (c.proj k w) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      refine (Q.le_opNorm _).trans ?_
      gcongr
      linarith
    have h2 : dist (S.X k z) (S.X k w) ≤ dist (c.equivE (c.proj k z))
        ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩ +
        dist (c.equivE (c.proj k z)) (c.equivE (c.proj k w)) +
        dist (c.equivE (c.proj k w)) ⟨S.X k w, S.K_subset_V (S.X_mem_K k w)⟩ := by
      rw [dist_comm (c.equivE (c.proj k z)) ⟨S.X k z, _⟩]
      exact dist_triangle4 (⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩ : S.V) _ _
        ⟨S.X k w, S.K_subset_V (S.X_mem_K k w)⟩
    have h3 : dist (S.scaled k z) (S.scaled k w) ≤ dist (S.scaled k z) (S.X k z) +
        dist (S.X k z) (S.X k w) + dist (S.scaled k w) (S.X k w) := by
      rw [dist_comm (S.scaled k w) (S.X k w)]
      exact dist_triangle4 _ _ _ _
    rw [div_le_iff₀ hpos]
    refine (hG k z w).2.trans ?_
    have h4 : dist (S.scaled k z) (S.scaled k w) ≤
        (‖Q‖ + 1) * dist (c.proj k z) (c.proj k w) + 4 * (δ / (4 * H)) := by linarith
    calc _ ≤ H * (F.scale k *
          ((‖Q‖ + 1) * dist (c.proj k z) (c.proj k w) + 4 * (δ / (4 * H)))) := by gcongr
      _ = _ := by field_simp

end Chart

/-- **Metric comparison, conditional on Geometry.** The hypothesis `hG` is the comparison of the
graph distance with the scaled positions; `Geometry.family_dist_scaled` provides it. -/
theorem metric_limit_of_dist_comparison {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hG : ∀ (k : ℕ) (x y : F.State k),
      c * (F.scale k * dist (S.scaled k x) (S.scaled k y)) ≤ (F.graph k).dist x y ∧
        ((F.graph k).dist x y : ℝ) ≤ H * (F.scale k * dist (S.scaled k x) (S.scaled k y)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z w : F.State k,
      c * dist (S.X k z) (S.X k w) - δ ≤ (F.graph k).dist z w / F.scale k ∧
        (F.graph k).dist z w / F.scale k ≤ H * dist (S.X k z) (S.X k w) + δ := by
  have hε : 0 < δ / (2 * (c + H)) := by positivity
  filter_upwards [S.eventually_dist_scaled_X_lt hε] with k hk z w
  have hpos := F.scale_cast_pos k
  obtain ⟨h1, h2⟩ := hG k z w
  have hz := hk z
  have hw := hk w
  have h3 : dist (S.X k z) (S.X k w) ≤ dist (S.scaled k z) (S.X k z) +
      dist (S.scaled k z) (S.scaled k w) + dist (S.scaled k w) (S.X k w) := by
    rw [dist_comm (S.scaled k z) (S.X k z)]
    exact dist_triangle4 _ _ _ _
  have h4 : dist (S.scaled k z) (S.scaled k w) ≤ dist (S.scaled k z) (S.X k z) +
      dist (S.X k z) (S.X k w) + dist (S.scaled k w) (S.X k w) := by
    rw [dist_comm (S.scaled k w) (S.X k w)]
    exact dist_triangle4 _ _ _ _
  set ε := δ / (2 * (c + H)) with hεdef
  have h5 : 2 * (c + H) * ε = δ := by rw [hεdef]; field_simp
  have h6 : 0 < c * ε := by positivity
  have h7 : 0 < H * ε := by positivity
  constructor
  · rw [le_div_iff₀ hpos]
    refine le_trans ?_ h1
    have : c * dist (S.X k z) (S.X k w) - δ ≤ c * dist (S.scaled k z) (S.scaled k w) := by
      have := mul_le_mul_of_nonneg_left
        (show dist (S.X k z) (S.X k w) ≤ dist (S.scaled k z) (S.scaled k w) + 2 * ε by linarith) hc.le
      nlinarith
    calc _ ≤ c * dist (S.scaled k z) (S.scaled k w) * F.scale k :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = _ := by ring
  · rw [div_le_iff₀ hpos]
    refine h2.trans ?_
    have : H * dist (S.scaled k z) (S.scaled k w) ≤ H * dist (S.X k z) (S.X k w) + δ := by
      have := mul_le_mul_of_nonneg_left
        (show dist (S.scaled k z) (S.scaled k w) ≤ dist (S.X k z) (S.X k w) + 2 * ε by linarith) hH.le
      nlinarith
    calc _ = H * dist (S.scaled k z) (S.scaled k w) * F.scale k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hpos.le

/-- **The graph diameter is comparable to `L`.** The hypothesis `hG` is supplied by
`Geometry.family_dist_scaled`. -/
theorem diameter_of_dist_comparison {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hG : ∀ (k : ℕ) (x y : F.State k),
      c * (F.scale k * dist (S.scaled k x) (S.scaled k y)) ≤ (F.graph k).dist x y ∧
        ((F.graph k).dist x y : ℝ) ≤ H * (F.scale k * dist (S.scaled k x) (S.scaled k y))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k in atTop,
      (∃ z w : F.State k, a * F.scale k ≤ (F.graph k).dist z w) ∧
        ∀ z w : F.State k, ((F.graph k).dist z w : ℝ) ≤ b * F.scale k := by
  obtain ⟨x, hx, y, hy, hxy⟩ := S.nontrivial
  have hd : 0 < dist x y := dist_pos.2 hxy
  refine ⟨c * (dist x y / 2), H * (diam S.K + 2), by positivity,
    mul_pos hH (by linarith [diam_nonneg (s := S.K)]), ?_⟩
  filter_upwards [eventually_exists_scaled_near S (show 0 < dist x y / 4 by positivity),
    S.eventually_dist_scaled_X_lt one_pos] with k hk hk'
  have hpos := F.scale_cast_pos k
  constructor
  · obtain ⟨z, hz⟩ := hk x hx
    obtain ⟨w, hw⟩ := hk y hy
    refine ⟨z, w, le_trans ?_ (hG k z w).1⟩
    have h1 : dist x y ≤ dist (S.scaled k z) x + dist (S.scaled k z) (S.scaled k w) +
        dist (S.scaled k w) y := by
      rw [dist_comm (S.scaled k z) x]
      exact dist_triangle4 _ _ _ _
    have h2 : dist x y / 2 ≤ dist (S.scaled k z) (S.scaled k w) := by linarith
    calc _ = c * (F.scale k * (dist x y / 2)) := by ring
      _ ≤ _ := by gcongr
  · intro z w
    refine (hG k z w).2.trans ?_
    have h1 : dist (S.scaled k z) (S.scaled k w) ≤ dist (S.scaled k z) (S.X k z) +
        dist (S.X k z) (S.X k w) + dist (S.scaled k w) (S.X k w) := by
      rw [dist_comm (S.scaled k w) (S.X k w)]
      exact dist_triangle4 _ _ _ _
    have h2 := dist_le_diam_of_mem S.isCompact.isBounded (S.X_mem_K k z) (S.X_mem_K k w)
    have h3 : dist (S.scaled k z) (S.scaled k w) ≤ diam S.K + 2 := by linarith [hk' z, hk' w]
    calc _ ≤ H * (F.scale k * (diam S.K + 2)) := by gcongr
      _ = _ := by ring

end Columns

end ReflectedFiber
