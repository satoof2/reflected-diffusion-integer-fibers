module
public import ReflectedFiber.Contracts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# Tests for `ReflectedFiber.Contracts`

The cell formula of Theorem A is evaluated on the example of Chapters 1 and 3. This checks the
factor `p / |Y|`, the single count of each edge type and the contribution of moves with `g_H = 0`.
The last section checks that the intermediate statements have matching types.
-/

public section
open Finset
open scoped RealInnerProductSpace
namespace ReflectedFiber.Test
/-! ### Figure 1.1: one interval, two speeds

The fibers `j + j' = L`, `2 x + y = L`, `y + z = 2` in the coordinates `(j, j', x, y, z)`. The
bounded coordinates are `y` and `z`. For even `L` the joint projection has two points, for odd `L`
one. The formula of Theorem A gives the speeds `5 / 48` and `1 / 12` of Chapter 3. -/

/-- The horizontal move. -/
def twoHor : Fin 5 → ℤ := ![1, -1, 0, 0, 0]

/-- The move between the layers. -/
def twoVert : Fin 5 → ℤ := ![0, 0, -1, 2, -2]

/-- The matrix and the three moves of Figure 1.1. -/
def twoData : MoveData 3 5 where
  A := !![1, 1, 0, 0, 0; 0, 0, 2, 1, 0; 0, 0, 0, 1, 1]
  moves := {twoHor, twoVert, twoHor + twoVert}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- The span of the limit interval. -/
noncomputable def twoSpan : Submodule ℝ (E 5) := Submodule.span ℝ {toE twoHor}

/-- The indices of `y` and `z`. -/
def twoH : Finset (Fin 5) := {3, 4}

/-- The point `(y, z)` of the joint projection. -/
def twoPt (y z : ℤ) : twoH → ℤ := fun i => if i.1 = 3 then y else z

theorem twoHor_mem : toE twoHor ∈ twoSpan := Submodule.mem_span_singleton_self _

theorem inner_eq_of_proj {l : E 5} {v : twoSpan} (h : twoSpan.orthogonalProjectionOnto l = v) :
    ⟪l, toE twoHor⟫ = ⟪(v : E 5), toE twoHor⟫ := by
  rw [← h]
  have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
    (K := twoSpan) ⟨toE twoHor, twoHor_mem⟩ l
  exact this.symm

theorem inner_vert (v : twoSpan) : ⟪(v : E 5), toE twoVert⟫ = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  rw [← hc]
  simp [inner_smul_left, PiLp.inner_apply, Fin.sum_univ_five, twoHor, twoVert]

theorem toE_add (x y : Fin 5 → ℤ) : toE (x + y) = toE x + toE y := by
  ext i; simp

theorem two_prob : twoData.prob = 1 / 12 := by
  have : twoData.s = 3 := by decide
  rw [MoveData.prob, this]
  norm_num

theorem sum_twoMoves (φ : (Fin 5 → ℤ) → ℝ) :
    ∑ g ∈ twoData.moves, φ g = φ twoHor + φ twoVert + φ (twoHor + twoVert) := by
  change ∑ g ∈ {twoHor, twoVert, twoHor + twoVert}, φ g = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- Even `L`: two layers, speed `5 / 48`. -/
theorem even_speed (v : twoSpan) :
    IsLeast (twoData.cellValues twoSpan twoH {twoPt 0 2, twoPt 2 0} v)
      (5 / 48 * ⟪(v : E 5), toE twoHor⟫ ^ 2) := by
  have hcard : (({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ)).card : ℝ) = 2 := by
    have : ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ)).card = 2 := by decide
    rw [this]; norm_num
  have f1 : ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ)).filter
      (fun y => y + restr twoH twoHor ∈ ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ))) =
      {twoPt 0 2, twoPt 2 0} := by decide
  have f2 : ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ)).filter
      (fun y => y + restr twoH twoVert ∈ ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ))) =
      {twoPt 0 2} := by decide
  have f3 : ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ)).filter
      (fun y => y + restr twoH (twoHor + twoVert) ∈
        ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ))) = {twoPt 0 2} := by decide
  have e0 (y : twoH → ℤ) : y + restr twoH twoHor = y := by
    have : restr twoH twoHor = 0 := by decide
    rw [this, add_zero]
  have e2 : twoPt 0 2 + restr twoH twoVert = twoPt 2 0 := by decide
  have e3 : twoPt 0 2 + restr twoH (twoHor + twoVert) = twoPt 2 0 := by decide
  have cost (l : E 5) (f : (twoH → ℤ) → ℝ) :
      twoData.cellCost twoH {twoPt 0 2, twoPt 2 0} l f =
        2 * ⟪l, toE twoHor⟫ ^ 2 + (⟪l, toE twoVert⟫ + f (twoPt 2 0) - f (twoPt 0 2)) ^ 2 +
          (⟪l, toE twoHor⟫ + ⟪l, toE twoVert⟫ + f (twoPt 2 0) - f (twoPt 0 2)) ^ 2 := by
    rw [MoveData.cellCost, sum_twoMoves, f1, f2, f3, sum_pair (by decide), sum_singleton,
      sum_singleton, e0, e0, e2, e3, toE_add, inner_add_right]
    ring
  constructor
  · refine ⟨v, fun y => if y = twoPt 2 0 then -⟪(v : E 5), toE twoHor⟫ / 2 else 0,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, ?_⟩
    rw [cost, hcard, two_prob, inner_vert, ite_eq_left rfl, ite_eq_right (by decide)]
    ring
  · rintro _ ⟨l, f, hl, rfl⟩
    rw [cost, hcard, two_prob, inner_eq_of_proj hl]
    nlinarith [sq_nonneg (⟪(v : E 5), toE twoHor⟫ +
      2 * (⟪l, toE twoVert⟫ + f (twoPt 2 0) - f (twoPt 0 2)))]

/-- Odd `L`: one layer, speed `1 / 12`. -/
theorem odd_speed (v : twoSpan) :
    IsLeast (twoData.cellValues twoSpan twoH {twoPt 1 1} v)
      (1 / 12 * ⟪(v : E 5), toE twoHor⟫ ^ 2) := by
  have f1 : ({twoPt 1 1} : Finset (twoH → ℤ)).filter
      (fun y => y + restr twoH twoHor ∈ ({twoPt 1 1} : Finset (twoH → ℤ))) =
      {twoPt 1 1} := by decide
  have f2 : ({twoPt 1 1} : Finset (twoH → ℤ)).filter
      (fun y => y + restr twoH twoVert ∈ ({twoPt 1 1} : Finset (twoH → ℤ))) = ∅ := by decide
  have f3 : ({twoPt 1 1} : Finset (twoH → ℤ)).filter
      (fun y => y + restr twoH (twoHor + twoVert) ∈
        ({twoPt 1 1} : Finset (twoH → ℤ))) = ∅ := by decide
  have e0 : twoPt 1 1 + restr twoH twoHor = twoPt 1 1 := by decide
  have cost (l : E 5) (f : (twoH → ℤ) → ℝ) :
      twoData.cellCost twoH {twoPt 1 1} l f = ⟪l, toE twoHor⟫ ^ 2 := by
    rw [MoveData.cellCost, sum_twoMoves, f1, f2, f3, sum_singleton, sum_empty, e0]
    ring
  constructor
  · refine ⟨v, 0, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, ?_⟩
    rw [cost, two_prob, card_singleton]
    norm_num
  · rintro _ ⟨l, f, hl, rfl⟩
    rw [cost, two_prob, card_singleton, inner_eq_of_proj hl]
    norm_num

/-! ### The intermediate statements fit together

These are implications between statements. They show that the general theory of Neumann applies to
the body of a scaling limit, and they prove none of the statements. -/

open Contract in
theorem heatKernel_of_contracts {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}
    (S : ScalingLimit F) (Λ : BoundedLabels F) (hP : Polytope S)
    (hN : ∀ C, NeumannTheory S.body C) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) :
    (∃ β u, Body.IsSpectrum S.body C β u) ∧ ∃ q, Body.IsHeatKernel S.body C q ∧
      ∀ q', Body.IsHeatKernel S.body C q' → ∀ t > 0, ∀ x ∈ S.body, ∀ y ∈ S.body,
        q' t x y = q t x y := by
  obtain ⟨⟨s, hs⟩, hi⟩ := hP
  have hc : Convex ℝ S.body := by
    have h : Convex ℝ S.K := hs ▸ convex_convexHull ℝ _
    exact h.linear_preimage S.V.subtype
  have := Module.finrank_pos_iff.1 S.finrank_V_pos
  obtain ⟨-, -, -, hspec, q, hq, -⟩ := hN C this S.isCompact_body hc hi hC.toIsPosDef
  exact ⟨hspec, q, hq, fun q' hq' t ht x hx y hy =>
    hq'.eq S.isCompact_body hc hi hC.toIsPosDef hq ht hx hy⟩

/-- Theorem A provides the matrix over which Theorems B and C quantify. -/
example {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
    (Λ : BoundedLabels F) (hA : TheoremA S Λ) (hB : TheoremB S Λ) (hC : TheoremC S Λ) :
    ∃ C q, IsEffective S Λ C ∧ Body.IsHeatKernel S.body C q ∧ KernelLimit S q ∧
      PrecisionLimit S q ∧ PathLimit S q ∧ SpectralLimit S C := by
  obtain ⟨C, h, -⟩ := hA
  obtain ⟨⟨q, hq⟩, hB⟩ := hB C h
  exact ⟨C, q, h, hq, (hB q hq).1, (hB q hq).2, (hC C h).2 q hq, (hC C h).1⟩

end ReflectedFiber.Test
