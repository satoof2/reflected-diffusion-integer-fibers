module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Common data of Chapter 4

This file fixes the objects introduced in the paragraph "The walk" and in the setup following it
in Chapter 4 of the paper (`paper/opening.tex`).

* `MoveData m n`: the fixed integer matrix `A` with `n` columns and the fixed move list `𝓑`.
* `MoveData.fiber`, `MoveData.fiberGraph`: the fiber `{z ∈ ℤ_{≥0}ⁿ : A z = b}` and its move graph.
* `FiberFamily D`: finite, nonempty, connected fibers `F_L` along scales `L → ∞`.
* `ScalingLimit F`: base points `z_L⁰ ∈ F_L` and a compact set `K` with at least two points which is
  the Hausdorff limit of `(F_L - z_L⁰) / L`.
* `ScalingLimit.V`, `ScalingLimit.X`: the span of `K` and the nearest-point map `X_L`.

## Quantification over `L`

`A` and `𝓑` are parameters, so they cannot depend on `L`. A family is indexed by `k : ℕ`, with
spatial scale `L = F.scale k`. Finiteness, nonemptiness and connectivity are required for *every*
index `k`; only the Hausdorff convergence is asymptotic. Indexing by `k` makes the passage to
subsequences in Theorem A an operation on families (`FiberFamily.subseq`, `ScalingLimit.subseq`).
The literal family `(F_L)_{L ≥ 1}` of the paper is `FiberFamily.ofAllScales`.

## What is not assumed

The paper derives from the fixed-matrix geometry that `K` is a convex polytope with nonempty
interior in `V`. These are conclusions, so they are not fields of `ScalingLimit`. In particular
`nearestPoint` is defined for any set by choosing a minimizer. `nearestPoint_eq_of_convex` shows
that the choice is irrelevant as soon as `K` is known to be convex.
-/

@[expose] public section

open Filter Metric Set Topology

namespace ReflectedFiber

/-- Euclidean space `ℝⁿ`, the ambient space of the scaled fibers. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The inclusion `ℤⁿ → ℝⁿ`. -/
def toE {n : ℕ} (z : Fin n → ℤ) : E n := WithLp.toLp 2 fun i => (z i : ℝ)

@[simp] theorem toE_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : toE z i = z i := rfl

/-! ### The fixed matrix and moves -/

/-- The data that do not depend on `L`: an integer matrix `A` with `n` columns and a finite set
`𝓑` of `s ≥ 1` nonzero integer kernel vectors, one per sign pair. -/
structure MoveData (m n : ℕ) where
  /-- The constraint matrix `A`. -/
  A : Matrix (Fin m) (Fin n) ℤ
  /-- The move list `𝓑`, containing one representative of each pair `{g, -g}`. -/
  moves : Finset (Fin n → ℤ)
  /-- `s ≥ 1`. -/
  moves_nonempty : moves.Nonempty
  /-- Every move is nonzero. -/
  ne_zero : ∀ g ∈ moves, g ≠ 0
  /-- Every move lies in the integer kernel of `A`. -/
  mulVec_eq_zero : ∀ g ∈ moves, A.mulVec g = 0
  /-- Only one member of each sign pair is listed. -/
  neg_notMem : ∀ g ∈ moves, -g ∉ moves

namespace MoveData

variable {m n : ℕ} (D : MoveData m n)

/-- The number `s` of listed moves. -/
def s : ℕ := D.moves.card

theorem one_le_s : 1 ≤ D.s := D.moves_nonempty.card_pos

/-- The fiber `{z ∈ ℤ_{≥0}ⁿ : A z = b}`. -/
def fiber (b : Fin m → ℤ) : Set (Fin n → ℤ) := {z | 0 ≤ z ∧ D.A.mulVec z = b}

theorem mem_fiber {b : Fin m → ℤ} {z : Fin n → ℤ} :
    z ∈ D.fiber b ↔ (∀ i, 0 ≤ z i) ∧ D.A.mulVec z = b := Iff.rfl

/-- A move can only leave the fiber by violating nonnegativity. -/
theorem add_mem_fiber_iff {b : Fin m → ℤ} {z g : Fin n → ℤ} (hz : z ∈ D.fiber b)
    (hg : g ∈ D.moves) : z + g ∈ D.fiber b ↔ ∀ i, 0 ≤ z i + g i := by
  simp only [mem_fiber, Matrix.mulVec_add, D.mulVec_eq_zero g hg, add_zero, hz.2, and_true,
    Pi.add_apply]

/-- The graph on a fiber whose edges are the feasible signed moves. -/
def fiberGraph (b : Fin m → ℤ) : SimpleGraph (D.fiber b) where
  Adj z w := w.1 - z.1 ∈ D.moves ∨ z.1 - w.1 ∈ D.moves
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun z h => D.ne_zero (z.1 - z.1) (h.elim id id) (sub_self _)⟩

theorem fiberGraph_adj {b : Fin m → ℤ} {z w : D.fiber b} :
    (D.fiberGraph b).Adj z w ↔ w.1 - z.1 ∈ D.moves ∨ z.1 - w.1 ∈ D.moves := Iff.rfl

/-- Each edge comes from exactly one listed move and one sign. -/
theorem not_sub_mem_and_sub_mem (z w : Fin n → ℤ) :
    ¬ (w - z ∈ D.moves ∧ z - w ∈ D.moves) := fun h =>
  D.neg_notMem _ h.1 (by rw [neg_sub]; exact h.2)

end MoveData

/-! ### Families of fibers -/

/-- A family of finite, nonempty, connected fibers with fixed matrix and moves, along positive
integer scales `L = scale k` tending to infinity. -/
structure FiberFamily {m n : ℕ} (D : MoveData m n) where
  /-- The spatial scale `L`. -/
  scale : ℕ → ℕ
  scale_pos : ∀ k, 0 < scale k
  tendsto_scale : Tendsto scale atTop atTop
  /-- The right-hand side `b_L`. -/
  rhs : ℕ → Fin m → ℤ
  /-- Every `F_L` is finite. -/
  finite : ∀ k, (D.fiber (rhs k)).Finite
  /-- Every `F_L` is nonempty. -/
  nonempty : ∀ k, (D.fiber (rhs k)).Nonempty
  /-- Every `F_L` is connected by the listed moves. -/
  preconnected : ∀ k, (D.fiberGraph (rhs k)).Preconnected

namespace FiberFamily

variable {m n : ℕ} {D : MoveData m n}

/-- The hypotheses of Chapter 4 stated literally for the family `(F_L)_{L ≥ 1}`. -/
def ofAllScales (b : ℕ → Fin m → ℤ) (finite : ∀ L, 0 < L → (D.fiber (b L)).Finite)
    (nonempty : ∀ L, 0 < L → (D.fiber (b L)).Nonempty)
    (preconnected : ∀ L, 0 < L → (D.fiberGraph (b L)).Preconnected) : FiberFamily D where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  rhs k := b (k + 1)
  finite k := finite _ k.succ_pos
  nonempty k := nonempty _ k.succ_pos
  preconnected k := preconnected _ k.succ_pos

variable (F : FiberFamily D)

/-- The state space `F_L`. -/
abbrev State (k : ℕ) : Type := D.fiber (F.rhs k)

/-- The move graph on `F_L`. -/
abbrev graph (k : ℕ) : SimpleGraph (F.State k) := D.fiberGraph (F.rhs k)

instance (k : ℕ) : Finite (F.State k) := (F.finite k).to_subtype

noncomputable instance (k : ℕ) : Fintype (F.State k) := Fintype.ofFinite _

instance (k : ℕ) : Nonempty (F.State k) := (F.nonempty k).to_subtype

theorem connected (k : ℕ) : (F.graph k).Connected := ⟨F.preconnected k⟩

theorem scale_cast_pos (k : ℕ) : (0 : ℝ) < F.scale k := Nat.cast_pos.2 (F.scale_pos k)

/-- Pass to the subsequence `φ`. -/
def subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) : FiberFamily D where
  scale := F.scale ∘ φ
  scale_pos k := F.scale_pos (φ k)
  tendsto_scale := F.tendsto_scale.comp hφ.tendsto_atTop
  rhs := F.rhs ∘ φ
  finite k := F.finite (φ k)
  nonempty k := F.nonempty (φ k)
  preconnected k := F.preconnected (φ k)

end FiberFamily

/-! ### The nearest point of a set -/

section NearestPoint

variable {α : Type*} [PseudoMetricSpace α]

open Classical in
/-- A point of `K` nearest to `x`, chosen among the minimizers of the distance. If the distance to
`K` is not attained the value is `x`; this does not occur for nonempty compact `K`. -/
noncomputable def nearestPoint (K : Set α) (x : α) : α :=
  if h : ∃ y ∈ K, infDist x K = dist x y then h.choose else x

variable {K : Set α}

theorem nearestPoint_mem (hK : IsCompact K) (hne : K.Nonempty) (x : α) : nearestPoint K x ∈ K := by
  have h := hK.exists_infDist_eq_dist hne x
  rw [nearestPoint, dite_eq_left h]
  exact h.choose_spec.1

theorem dist_nearestPoint (hK : IsCompact K) (hne : K.Nonempty) (x : α) :
    dist x (nearestPoint K x) = infDist x K := by
  have h := hK.exists_infDist_eq_dist hne x
  rw [nearestPoint, dite_eq_left h]
  exact h.choose_spec.2.symm

theorem dist_nearestPoint_le (hK : IsCompact K) (x : α) {y : α} (hy : y ∈ K) :
    dist x (nearestPoint K x) ≤ dist x y :=
  (dist_nearestPoint hK ⟨y, hy⟩ x).trans_le (infDist_le_dist_of_mem hy)

/-- In a convex set the nearest point is unique, so `nearestPoint` is *the* nearest point. -/
theorem nearestPoint_eq_of_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : IsCompact K) (hconv : Convex ℝ K) {x y : H} (hy : y ∈ K)
    (hmin : ∀ w ∈ K, dist x y ≤ dist x w) : nearestPoint K x = y := by
  have hne : K.Nonempty := ⟨y, hy⟩
  set z := nearestPoint K x with hz
  have hzK : z ∈ K := nearestPoint_mem hK hne x
  have hzy : dist x z = dist x y :=
    le_antisymm (dist_nearestPoint_le hK x hy) (hmin z hzK)
  have hmid : midpoint ℝ z y ∈ K := hconv.midpoint_mem hzK hy
  have h1 : dist x y ≤ dist x (midpoint ℝ z y) := hmin _ hmid
  by_contra hzy_ne
  have h2 : ‖(1 / 2 : ℝ) • ((x - z) + (x - y))‖ < ‖x - z‖ :=
    (norm_midpoint_lt_iff (by simpa [dist_eq_norm] using hzy)).2 fun h => hzy_ne (sub_right_injective h)
  have h3 : (1 / 2 : ℝ) • ((x - z) + (x - y)) = x - midpoint ℝ z y := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [h3, ← dist_eq_norm, ← dist_eq_norm, hzy] at h2
  exact absurd h1 (not_le.2 h2)

end NearestPoint

/-! ### The scaling limit -/

/-- Base points `z_L⁰ ∈ F_L` for which `(F_L - z_L⁰) / L` converges in Hausdorff distance to a
compact set `K` containing at least two distinct points.

Convergence is stated with the extended Hausdorff distance. The real-valued `hausdorffDist` is `0`
by convention when the extended distance is infinite. -/
structure ScalingLimit {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) where
  /-- The base point `z_L⁰`, a state of `F_L`. -/
  base : ∀ k, F.State k
  /-- The limit body. -/
  K : Set (E n)
  isCompact : IsCompact K
  /-- `K` contains two distinct points. -/
  nontrivial : K.Nontrivial
  tendsto_hausdorffEDist :
    Tendsto (fun k => hausdorffEDist
      (range fun z : F.State k => (F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)) K) atTop (𝓝 0)

namespace ScalingLimit

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- The scaled position `(z - z_L⁰) / L`. -/
noncomputable def scaled (k : ℕ) (z : F.State k) : E n :=
  (F.scale k : ℝ)⁻¹ • (toE z.1 - toE (S.base k).1)

@[simp] theorem scaled_apply (k : ℕ) (z : F.State k) (i : Fin n) :
    S.scaled k z i = ((z.1 i : ℝ) - (S.base k).1 i) / F.scale k := by
  simp [scaled, div_eq_inv_mul]

@[simp] theorem scaled_base (k : ℕ) : S.scaled k (S.base k) = 0 := by simp [scaled]

/-- The scaled fiber `(F_L - z_L⁰) / L`. -/
noncomputable def scaledFiber (k : ℕ) : Set (E n) := range (S.scaled k)

theorem tendsto_scaledFiber :
    Tendsto (fun k => hausdorffEDist (S.scaledFiber k) S.K) atTop (𝓝 0) :=
  S.tendsto_hausdorffEDist

theorem zero_mem_scaledFiber (k : ℕ) : (0 : E n) ∈ S.scaledFiber k :=
  ⟨S.base k, S.scaled_base k⟩

theorem finite_scaledFiber (k : ℕ) : (S.scaledFiber k).Finite := finite_range _

theorem nonempty_K : S.K.Nonempty := S.nontrivial.nonempty

theorem hausdorffEDist_ne_top (k : ℕ) : hausdorffEDist (S.scaledFiber k) S.K ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨0, S.zero_mem_scaledFiber k⟩ S.nonempty_K
    (S.finite_scaledFiber k).isBounded S.isCompact.isBounded

theorem tendsto_hausdorffDist :
    Tendsto (fun k => hausdorffDist (S.scaledFiber k) S.K) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp S.tendsto_scaledFiber
  rwa [ENNReal.toReal_zero] at h

/-- The origin belongs to `K`, because every base point is a state. -/
theorem zero_mem_K : (0 : E n) ∈ S.K := by
  rw [← S.isCompact.isClosed.closure_eq, mem_closure_iff_infEDist_zero]
  refine le_antisymm (ge_of_tendsto' S.tendsto_scaledFiber fun k => ?_) bot_le
  exact infEDist_le_hausdorffEDist_of_mem (S.zero_mem_scaledFiber k)

/-- `V = span K`, with the inner product inherited from `ℝⁿ`. -/
def V : Submodule ℝ (E n) := Submodule.span ℝ S.K

theorem K_subset_V : S.K ⊆ S.V := Submodule.subset_span

theorem V_ne_bot : S.V ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := S.nontrivial.exists_ne 0
  exact fun h => hx0 ((Submodule.mem_bot ℝ).1 (h ▸ S.K_subset_V hx))

/-- The limiting problem has positive dimension. -/
theorem finrank_V_pos : 0 < Module.finrank ℝ S.V := by
  have := Submodule.nontrivial_iff_ne_bot.2 S.V_ne_bot
  exact Module.finrank_pos

/-- `X_L z`, the point of `K` nearest to `(z - z_L⁰) / L`. -/
noncomputable def X (k : ℕ) (z : F.State k) : E n := nearestPoint S.K (S.scaled k z)

theorem X_mem_K (k : ℕ) (z : F.State k) : S.X k z ∈ S.K :=
  nearestPoint_mem S.isCompact S.nonempty_K _

theorem dist_scaled_X_le (k : ℕ) (z : F.State k) :
    dist (S.scaled k z) (S.X k z) ≤ hausdorffDist (S.scaledFiber k) S.K := by
  rw [X, dist_nearestPoint S.isCompact S.nonempty_K]
  exact infDist_le_hausdorffDist_of_mem (mem_range_self z) (S.hausdorffEDist_ne_top k)

/-- The projection error tends to zero uniformly over the states. -/
theorem eventually_dist_scaled_X_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : F.State k, dist (S.scaled k z) (S.X k z) < ε :=
  (S.tendsto_hausdorffDist.eventually_lt_const hε).mono fun k hk z =>
    (S.dist_scaled_X_le k z).trans_lt hk

/-- Pass to the subsequence `φ`. The body, and hence `V`, does not change. -/
def subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) : ScalingLimit (F.subseq φ hφ) where
  base k := S.base (φ k)
  K := S.K
  isCompact := S.isCompact
  nontrivial := S.nontrivial
  tendsto_hausdorffEDist := S.tendsto_hausdorffEDist.comp hφ.tendsto_atTop

@[simp] theorem subseq_K (φ : ℕ → ℕ) (hφ : StrictMono φ) : (S.subseq φ hφ).K = S.K := rfl

@[simp] theorem subseq_V (φ : ℕ → ℕ) (hφ : StrictMono φ) : (S.subseq φ hφ).V = S.V := rfl

theorem subseq_X (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) (z : F.State (φ k)) :
    (S.subseq φ hφ).X k z = S.X (φ k) z := rfl

end ScalingLimit

end ReflectedFiber
