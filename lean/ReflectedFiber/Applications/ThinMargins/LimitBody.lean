import ReflectedFiber.Applications.ThinMargins.TableData
import ReflectedFiber.Contracts
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Limiting transportation polytope, Hausdorff convergence, tangent space, and bounded labels

Implements Section 1 of Chapter 55 (`paper/transport.tex`, "The limiting face"):
* `ThinMarginData`: a family of `R × S` tables with `r` surviving rows and `s` surviving columns
  of order `L`, `M - r` and `N - s` sublinearly diverging margins, and `R - M` and `S - N`
  fixed (bounded) margins. No symmetry or equality of limiting margins is assumed.
* `transportPolytope`, `interiorPoint`, `limitBody`: the limiting transportation polytope and its
  translate by a strictly positive interior point.
* `scalingLimit`: constructs `ScalingLimit d.family` with Hausdorff convergence
  `(F_k - z_k⁰) / L_k → limitBody`.
* `scalingLimit_V_eq`: characterizes the tangent space `S.V` as matrices supported on the `r × s` block
  with zero row and column sums.
* `thinH`, `thinY`, `tailBoundedLabels`: identifies `H` (cells touching at least one
  bounded margin) and `Y` (all nonnegative configurations on `H` obeying the bounded margins),
  and constructs `BoundedLabels` on a tail subsequence.
-/

noncomputable section

namespace ReflectedFiber.ThinMargins

open Finset Filter Metric Set Topology

/-- Data for a thin-margin family of `R × S` tables:
- rows `0 .. r-1` and cols `0 .. s-1` have positive scaled limits `α, β` (`2 ≤ r, s`),
- rows `r .. M-1` and cols `s .. N-1` diverge sublinearly (`→ ∞`, `/ L → 0`),
- rows `M .. R-1` and cols `N .. S-1` are fixed (`rowBound`, `colBound`). -/
structure ThinMarginData (r M R s N S : ℕ) where
  hr : 2 ≤ r
  hrM : r ≤ M
  hMR : M ≤ R
  hs : 2 ≤ s
  hsN : s ≤ N
  hNS : N ≤ S
  scale : ℕ → ℕ
  scale_pos : ∀ k, 0 < scale k
  tendsto_scale : Tendsto scale atTop atTop
  rowSum : ℕ → Fin R → ℕ
  colSum : ℕ → Fin S → ℕ
  total_eq : ∀ k, ∑ j, colSum k j = ∑ i, rowSum k i
  α : Fin r → ℝ
  β : Fin s → ℝ
  α_pos : ∀ i, 0 < α i
  β_pos : ∀ j, 0 < β j
  row_lim : ∀ i : Fin R, Tendsto (fun k => (rowSum k i : ℝ) / scale k) atTop
    (𝓝 (if h : i.1 < r then α ⟨i.1, h⟩ else 0))
  col_lim : ∀ j : Fin S, Tendsto (fun k => (colSum k j : ℝ) / scale k) atTop
    (𝓝 (if h : j.1 < s then β ⟨j.1, h⟩ else 0))
  row_div : ∀ i : Fin R, i.1 < M → Tendsto (fun k => rowSum k i) atTop atTop
  col_div : ∀ j : Fin S, j.1 < N → Tendsto (fun k => colSum k j) atTop atTop
  rowBound : Fin R → ℕ
  colBound : Fin S → ℕ
  row_fixed : ∀ i : Fin R, M ≤ i.1 → ∀ k, rowSum k i = rowBound i
  col_fixed : ∀ j : Fin S, N ≤ j.1 → ∀ k, colSum k j = colBound j

private theorem tendsto_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (mem_insert_self x s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem sum_fin_dite {k n : ℕ} (hkn : k ≤ n) (f : Fin k → ℝ) :
    (∑ i : Fin n, if h : i.1 < k then f ⟨i.1, h⟩ else 0) = ∑ i : Fin k, f i := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun i _ => ⟨i.1.1, (mem_filter.1 i.2).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro a₁ _ a₂ _ h
    exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
  · intro b _
    refine ⟨⟨Fin.castLE hkn b, mem_filter.2 ⟨mem_univ _, b.2⟩⟩, mem_attach _ _, ?_⟩
    exact Fin.ext rfl
  · intro _ _; rfl

private theorem sum_fin_of_support {k n : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, ¬(i.1 < k) → f i = 0) :
    ∑ i : Fin n, f i = ∑ i : Fin k, f (Fin.castLE hkn i) := by
  have h1 : ∑ i : Fin n, f i = ∑ i : Fin n, if h : i.1 < k then f (Fin.castLE hkn ⟨i.1, h⟩) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact hf i h
  rw [h1, sum_fin_dite hkn (fun i : Fin k => f (Fin.castLE hkn i))]

namespace ThinMarginData

variable {r M R s N S : ℕ} (d : ThinMarginData r M R s N S)

theorem hR (d : ThinMarginData r M R s N S) : 2 ≤ R := le_trans d.hr (le_trans d.hrM d.hMR)
theorem hS (d : ThinMarginData r M R s N S) : 2 ≤ S := le_trans d.hs (le_trans d.hsN d.hNS)
theorem hrR (d : ThinMarginData r M R s N S) : r ≤ R := le_trans d.hrM d.hMR
theorem hsS (d : ThinMarginData r M R s N S) : s ≤ S := le_trans d.hsN d.hNS

/-- The `MoveData` for `R × S` tables. -/
def moveData : MoveData (R + S) (R * S) := tableMoveData R S d.hR d.hS

/-- The `FiberFamily` of `R × S` tables for `d`. -/
def family : FiberFamily d.moveData :=
  tableFamily d.hR d.hS d.scale d.scale_pos d.tendsto_scale d.rowSum d.colSum d.total_eq

/-- Limiting total mass `∑ α = ∑ β`. -/
def totalMass : ℝ := ∑ i : Fin r, d.α i

theorem totalMass_pos : 0 < d.totalMass := by
  have : Nonempty (Fin r) := ⟨⟨0, by have := d.hr; omega⟩⟩
  exact Finset.sum_pos (fun i _ => d.α_pos i) Finset.univ_nonempty

theorem sum_β_eq_totalMass : ∑ j : Fin s, d.β j = d.totalMass := by
  have hr_lim : Tendsto (fun k => ∑ i : Fin R, (d.rowSum k i : ℝ) / d.scale k) atTop
      (𝓝 d.totalMass) := by
    simpa [totalMass, sum_fin_dite d.hrR d.α] using
      tendsto_finset_sum (univ : Finset (Fin R)) (fun i _ => d.row_lim i)
  have hc_lim : Tendsto (fun k => ∑ j : Fin S, (d.colSum k j : ℝ) / d.scale k) atTop
      (𝓝 (∑ j : Fin s, d.β j)) := by
    simpa [sum_fin_dite d.hsS d.β] using
      tendsto_finset_sum (univ : Finset (Fin S)) (fun j _ => d.col_lim j)
  have heq : (fun k => ∑ j : Fin S, (d.colSum k j : ℝ) / d.scale k) =
      (fun k => ∑ i : Fin R, (d.rowSum k i : ℝ) / d.scale k) := by
    funext k
    rw [← Finset.sum_div, ← Finset.sum_div]
    congr 1
    exact_mod_cast d.total_eq k
  rw [heq] at hc_lim
  exact tendsto_nhds_unique hc_lim hr_lim

/-! ### Transportation polytope and shifted limit body -/

/-- The limiting transportation polytope on the `r × s` surviving block, embedded in `E (R * S)`. -/
def transportPolytope : Set (E (R * S)) :=
  {x | (∀ a, 0 ≤ x a) ∧
       (∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → x (cellEquiv R S (i, j)) = 0) ∧
       (∀ i : Fin r, ∑ j : Fin s,
         x (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = d.α i) ∧
       (∀ j : Fin s, ∑ i : Fin r,
         x (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = d.β j)}

theorem transportPolytope_rowSum_all {x : E (R * S)} (hx : x ∈ d.transportPolytope) (i : Fin R) :
    ∑ j : Fin S, x (cellEquiv R S (i, j)) = if h : i.1 < r then d.α ⟨i.1, h⟩ else 0 := by
  split_ifs with h
  · rw [sum_fin_of_support d.hsS (fun j => x (cellEquiv R S (i, j)))
      (fun j hj => hx.2.1 i j (fun hij => hj hij.2))]
    exact hx.2.2.1 ⟨i.1, h⟩
  · exact Finset.sum_eq_zero fun j _ => hx.2.1 i j (fun hij => h hij.1)

theorem transportPolytope_colSum_all {x : E (R * S)} (hx : x ∈ d.transportPolytope) (j : Fin S) :
    ∑ i : Fin R, x (cellEquiv R S (i, j)) = if h : j.1 < s then d.β ⟨j.1, h⟩ else 0 := by
  split_ifs with h
  · rw [sum_fin_of_support d.hrR (fun i => x (cellEquiv R S (i, j)))
      (fun i hi => hx.2.1 i j (fun hij => hi hij.1))]
    exact hx.2.2.2 ⟨j.1, h⟩
  · exact Finset.sum_eq_zero fun i _ => hx.2.1 i j (fun hij => h hij.2)

/-- The strictly positive product point `α_i β_j / T` in `transportPolytope`. -/
def interiorPoint : E (R * S) :=
  WithLp.toLp 2 fun a =>
    let p := (cellEquiv R S).symm a
    if hi : p.1.1 < r then
      if hj : p.2.1 < s then d.α ⟨p.1.1, hi⟩ * d.β ⟨p.2.1, hj⟩ / d.totalMass else 0
    else 0

@[simp] theorem interiorPoint_apply (i : Fin R) (j : Fin S) :
    d.interiorPoint (cellEquiv R S (i, j)) =
      if hi : i.1 < r then
        if hj : j.1 < s then d.α ⟨i.1, hi⟩ * d.β ⟨j.1, hj⟩ / d.totalMass else 0
      else 0 := by
  simp [interiorPoint]

theorem interiorPoint_pos (i : Fin r) (j : Fin s) :
    0 < d.interiorPoint (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) := by
  simp only [interiorPoint_apply, Fin.val_castLE, i.2, j.2, ↓reduceDIte]
  exact div_pos (mul_pos (d.α_pos i) (d.β_pos j)) d.totalMass_pos

theorem interiorPoint_mem : d.interiorPoint ∈ d.transportPolytope := by
  refine ⟨fun a => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    rw [interiorPoint_apply]
    split_ifs with hi hj
    · exact (div_pos (mul_pos (d.α_pos _) (d.β_pos _)) d.totalMass_pos).le
    · exact le_rfl
    · exact le_rfl
  · rw [interiorPoint_apply]
    split_ifs with hi hj
    · exact absurd ⟨hi, hj⟩ hij
    · rfl
    · rfl
  · simp only [interiorPoint_apply, Fin.val_castLE, i.2, Fin.is_lt, ↓reduceDIte]
    rw [← Finset.sum_div, ← Finset.mul_sum, d.sum_β_eq_totalMass,
      mul_div_cancel_right₀ _ d.totalMass_pos.ne']
  · simp only [interiorPoint_apply, Fin.val_castLE, j.2, Fin.is_lt, ↓reduceDIte]
    rw [← Finset.sum_div, ← Finset.sum_mul, show ∑ i : Fin r, d.α i = d.totalMass from rfl,
      mul_div_cancel_left₀ _ d.totalMass_pos.ne']

theorem convex_transportPolytope : Convex ℝ d.transportPolytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun u => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 u)) (mul_nonneg hb (hy.1 u))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2.1 i j hij, hy.2.1 i j hij,
      mul_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.2.1 i, hy.2.2.1 i]
    calc a * d.α i + b * d.α i = (a + b) * d.α i := by ring
      _ = d.α i := by rw [hab, one_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.2.2 j, hy.2.2.2 j]
    calc a * d.β j + b * d.β j = (a + b) * d.β j := by ring
      _ = d.β j := by rw [hab, one_mul]

theorem isClosed_transportPolytope : IsClosed d.transportPolytope := by
  have h1 : IsClosed {x : E (R * S) | ∀ a, 0 ≤ x a} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (PiLp.continuous_apply 2 _ a)
  have h2 : IsClosed {x : E (R * S) | ∀ (i : Fin R) (j : Fin S),
      ¬(i.1 < r ∧ j.1 < s) → x (cellEquiv R S (i, j)) = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (PiLp.continuous_apply 2 _ _) continuous_const
  have h3 : IsClosed {x : E (R * S) | ∀ i : Fin r,
      ∑ j : Fin s, x (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = d.α i} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have h4 : IsClosed {x : E (R * S) | ∀ j : Fin s,
      ∑ i : Fin r, x (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = d.β j} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem isCompact_transportPolytope : IsCompact d.transportPolytope := by
  refine Metric.isCompact_of_isClosed_isBounded d.isClosed_transportPolytope ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√(R * S : ℝ) * d.totalMass, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hcoord (a : Fin (R * S)) : ‖x a‖ ≤ d.totalMass := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 a)]
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    by_cases hij : i.1 < r ∧ j.1 < s
    · have hle : x (cellEquiv R S (i, j)) ≤ d.α ⟨i.1, hij.1⟩ := by
        have := Finset.single_le_sum (fun j' _ => hx.1 (cellEquiv R S (Fin.castLE d.hrR ⟨i.1, hij.1⟩, Fin.castLE d.hsS j')))
          (Finset.mem_univ (⟨j.1, hij.2⟩ : Fin s))
        rw [hx.2.2.1 ⟨i.1, hij.1⟩] at this
        exact this
      have hle2 : d.α ⟨i.1, hij.1⟩ ≤ d.totalMass :=
        Finset.single_le_sum (fun i' _ => (d.α_pos i').le) (Finset.mem_univ (⟨i.1, hij.1⟩ : Fin r))
      exact hle.trans hle2
    · rw [hx.2.1 i j hij]
      exact d.totalMass_pos.le
  calc √(∑ a : Fin (R * S), ‖x a‖ ^ 2)
      ≤ √(∑ _a : Fin (R * S), d.totalMass ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord a) 2
    _ = √((R * S : ℝ) * d.totalMass ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = √(R * S : ℝ) * d.totalMass := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq d.totalMass_pos.le]

/-- The shifted limiting body `K = transportPolytope - interiorPoint`. -/
def limitBody : Set (E (R * S)) :=
  (fun x => x - d.interiorPoint) '' d.transportPolytope

theorem isCompact_limitBody : IsCompact d.limitBody :=
  d.isCompact_transportPolytope.image (continuous_sub_right d.interiorPoint)

theorem zero_mem_limitBody : (0 : E (R * S)) ∈ d.limitBody :=
  ⟨d.interiorPoint, d.interiorPoint_mem, sub_self _⟩

/-- A matrix supported on `r × s` with zero row and column sums can be added with a small positive
scalar to `interiorPoint` while staying in `transportPolytope`. -/
theorem add_smul_mem_transportPolytope {v : E (R * S)}
    (hsupp : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → v (cellEquiv R S (i, j)) = 0)
    (hrow : ∀ i : Fin r, ∑ j : Fin s,
      v (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = 0)
    (hcol : ∀ j : Fin s, ∑ i : Fin r,
      v (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = 0) :
    ∃ t : ℝ, 0 < t ∧ d.interiorPoint + t • v ∈ d.transportPolytope := by
  have : Nonempty (Fin r × Fin s) := ⟨(⟨0, by have := d.hr; omega⟩, ⟨0, by have := d.hs; omega⟩)⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin r × Fin s =>
    d.interiorPoint (cellEquiv R S (Fin.castLE d.hrR p.1, Fin.castLE d.hsS p.2))
  have hm : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact d.interiorPoint_pos p.1 p.2
  let t : ℝ := m / (‖v‖ + 1)
  have ht : 0 < t := div_pos hm (by positivity)
  refine ⟨t, ht, fun a => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hij : i.1 < r ∧ j.1 < s
    · have hge : m ≤ d.interiorPoint (cellEquiv R S (i, j)) := by
        have h1 := Finset.inf'_le (f := fun p : Fin r × Fin s =>
          d.interiorPoint (cellEquiv R S (Fin.castLE d.hrR p.1, Fin.castLE d.hsS p.2)))
          (Finset.mem_univ (⟨i.1, hij.1⟩, ⟨j.1, hij.2⟩))
        have hi_eq : Fin.castLE d.hrR ⟨i.1, hij.1⟩ = i := Fin.ext rfl
        have hj_eq : Fin.castLE d.hsS ⟨j.1, hij.2⟩ = j := Fin.ext rfl
        rwa [hi_eq, hj_eq] at h1
      have hv : |v (cellEquiv R S (i, j))| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (cellEquiv R S (i, j))
      have htv : t * |v (cellEquiv R S (i, j))| ≤ m := by
        calc t * |v (cellEquiv R S (i, j))| ≤ t * ‖v‖ := mul_le_mul_of_nonneg_left hv ht.le
          _ = m * (‖v‖ / (‖v‖ + 1)) := by unfold t; ring
          _ ≤ m * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hm.le
          _ = m := mul_one m
      have hneg := neg_abs_le (v (cellEquiv R S (i, j)))
      nlinarith
    · rw [hsupp i j hij, mul_zero, add_zero]
      exact d.interiorPoint_mem.1 _
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d.interiorPoint_mem.2.1 i j hij,
      hsupp i j hij, mul_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, d.interiorPoint_mem.2.2.1 i, hrow i, mul_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, d.interiorPoint_mem.2.2.2 j, hcol j, mul_zero, add_zero]

theorem nontrivial_limitBody : d.limitBody.Nontrivial := by
  let i₀ : Fin R := ⟨0, by have := d.hR; omega⟩
  let i₁ : Fin R := ⟨1, by have := d.hR; omega⟩
  let j₀ : Fin S := ⟨0, by have := d.hS; omega⟩
  let j₁ : Fin S := ⟨1, by have := d.hS; omega⟩
  let i₀' : Fin r := ⟨0, by have := d.hr; omega⟩
  let i₁' : Fin r := ⟨1, by have := d.hr; omega⟩
  let j₀' : Fin s := ⟨0, by have := d.hs; omega⟩
  let j₁' : Fin s := ⟨1, by have := d.hs; omega⟩
  let v : E (R * S) := toE (rectVec i₀ i₁ j₀ j₁)
  have hsupp : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → v (cellEquiv R S (i, j)) = 0 := by
    intro i j hij
    have hr := d.hr
    have hs := d.hs
    simp only [v, toE_apply, rectVec, vecOfTable_apply, FiberMix.Rect.rect, FiberMix.Rect.ind]
    by_cases hi : i.1 < r
    · have hj : ¬(j.1 < s) := fun hj => hij ⟨hi, hj⟩
      have h1 : j ≠ j₀ := fun h => hj (by rw [h]; dsimp [j₀]; omega)
      have h2 : j ≠ j₁ := fun h => hj (by rw [h]; dsimp [j₁]; omega)
      simp [h1, h2]
    · have h1 : i ≠ i₀ := fun h => hi (by rw [h]; dsimp [i₀]; omega)
      have h2 : i ≠ i₁ := fun h => hi (by rw [h]; dsimp [i₁]; omega)
      simp [h1, h2]
  have hi01 : i₀' ≠ i₁' := fun h => by have := congrArg Fin.val h; simp [i₀', i₁'] at this
  have hj01 : j₀' ≠ j₁' := fun h => by have := congrArg Fin.val h; simp [j₀', j₁'] at this
  have hrow : ∀ i : Fin r, ∑ j : Fin s,
      v (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = 0 := by
    intro i
    have h0 : Fin.castLE d.hrR i₀' = i₀ := Fin.ext rfl
    have h1 : Fin.castLE d.hrR i₁' = i₁ := Fin.ext rfl
    have h2 : Fin.castLE d.hsS j₀' = j₀ := Fin.ext rfl
    have h3 : Fin.castLE d.hsS j₁' = j₁ := Fin.ext rfl
    simp only [v, toE_apply, rectVec, vecOfTable_apply, FiberMix.Rect.rect, FiberMix.Rect.ind,
      Int.cast_add, Int.cast_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Prod.mk.injEq, ← h0, ← h1, ← h2, ← h3, Fin.castLE_inj]
    by_cases ha : i = i₀'
    · subst ha; simp [hi01, Finset.sum_ite_eq', Finset.mem_univ]
    · by_cases hb : i = i₁'
      · subst hb; simp [hi01.symm, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [ha, hb]
  have hcol : ∀ j : Fin s, ∑ i : Fin r,
      v (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = 0 := by
    intro j
    have h0 : Fin.castLE d.hrR i₀' = i₀ := Fin.ext rfl
    have h1 : Fin.castLE d.hrR i₁' = i₁ := Fin.ext rfl
    have h2 : Fin.castLE d.hsS j₀' = j₀ := Fin.ext rfl
    have h3 : Fin.castLE d.hsS j₁' = j₁ := Fin.ext rfl
    simp only [v, toE_apply, rectVec, vecOfTable_apply, FiberMix.Rect.rect, FiberMix.Rect.ind,
      Int.cast_add, Int.cast_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Prod.mk.injEq, ← h0, ← h1, ← h2, ← h3, Fin.castLE_inj]
    by_cases ha : j = j₀'
    · subst ha; simp [hj01, Finset.sum_ite_eq', Finset.mem_univ]
    · by_cases hb : j = j₁'
      · subst hb; simp [hj01.symm, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [ha, hb]
  obtain ⟨t, ht, hmem⟩ := d.add_smul_mem_transportPolytope hsupp hrow hcol
  refine ⟨0, d.zero_mem_limitBody, t • v, ⟨d.interiorPoint + t • v, hmem, add_sub_cancel_left _ _⟩, ?_⟩
  intro h0
  have hval := congrArg (fun x : E (R * S) => x (cellEquiv R S (i₀, j₀))) h0
  simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, v, toE_apply, rectVec,
    vecOfTable_apply, FiberMix.Rect.rect, FiberMix.Rect.ind] at hval
  have : (0 : ℝ) = t := by
    simpa [i₀, i₁, j₀, j₁] using hval
  linarith

/-! ### Approximation of strictly positive points and Hausdorff convergence -/

/-- For any state `z ∈ F_k`, every entry `(i, j)` is bounded by `rowSum k i` and `colSum k j`. -/
theorem state_entry_le_row (k : ℕ) (z : d.family.State k) (i : Fin R) (j : Fin S) :
    z.1 (cellEquiv R S (i, j)) ≤ d.rowSum k i := by
  let t := tableFiberEquiv d.hR d.hS (d.rowSum k) (d.colSum k) z
  have h := FiberMix.Rect.cell_le_min t i j
  exact (show z.1 (cellEquiv R S (i, j)) = t.1 (i, j) from rfl) ▸
    h.trans (min_le_left _ _)

theorem state_entry_le_col (k : ℕ) (z : d.family.State k) (i : Fin R) (j : Fin S) :
    z.1 (cellEquiv R S (i, j)) ≤ d.colSum k j := by
  let t := tableFiberEquiv d.hR d.hS (d.rowSum k) (d.colSum k) z
  have h := FiberMix.Rect.cell_le_min t i j
  exact (show z.1 (cellEquiv R S (i, j)) = t.1 (i, j) from rfl) ▸
    h.trans (min_le_right _ _)

theorem mulVec_eq_rhs_of_sums (k : ℕ) (w : Fin (R * S) → ℤ)
    (hrow : ∀ i : Fin R, ∑ j : Fin S, w (cellEquiv R S (i, j)) = d.rowSum k i)
    (hcol : ∀ j : Fin S, ∑ i : Fin R, w (cellEquiv R S (i, j)) = d.colSum k j) :
    d.moveData.A.mulVec w = d.family.rhs k := by
  have hvec : w = vecOfTable (w ∘ cellEquiv R S) := by funext a; simp [vecOfTable]
  rw [hvec]
  change (tableMatrix R S).mulVec (vecOfTable (w ∘ cellEquiv R S)) =
    tableRhs (d.rowSum k) (d.colSum k)
  rw [tableMatrix_mulVec]
  funext u
  obtain ⟨u, rfl⟩ := (marginEquiv R S).surjective u
  simp only [Function.comp_apply, Equiv.symm_apply_apply, tableRhs]
  cases u with
  | inl i =>
    simp only [FiberMix.Rect.marginMat, FiberMix.Rect.margins, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    simpa [Finset.sum_ite_eq', Finset.mem_univ] using hrow i
  | inr j =>
    simp only [FiberMix.Rect.marginMat, FiberMix.Rect.margins, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite_eq', Finset.mem_univ] using hcol j

theorem state_rowSum_eq (k : ℕ) (z : d.family.State k) (i : Fin R) :
    ∑ j : Fin S, z.1 (cellEquiv R S (i, j)) = d.rowSum k i := by
  let t := tableFiberEquiv d.hR d.hS (d.rowSum k) (d.colSum k) z
  exact t.row i

theorem state_colSum_eq (k : ℕ) (z : d.family.State k) (j : Fin S) :
    ∑ i : Fin R, z.1 (cellEquiv R S (i, j)) = d.colSum k j := by
  let t := tableFiberEquiv d.hR d.hS (d.rowSum k) (d.colSum k) z
  exact t.col j

/-- Any strictly positive point in `transportPolytope` is a limit of scaled states. -/
theorem exists_approx_of_pos {y : E (R * S)} (hy : y ∈ d.transportPolytope)
    (hy_pos : ∀ (i : Fin r) (j : Fin s),
      0 < y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j))) :
    ∃ z : ∀ k, d.family.State k,
      Tendsto (fun k => (d.scale k : ℝ)⁻¹ • toE (z k).1) atTop (𝓝 y) := by
  have hr1 : 0 < r - 1 := by have := d.hr; omega
  have hs1 : 0 < s - 1 := by have := d.hs; omega
  let rLast : Fin r := ⟨r - 1, by have := d.hr; omega⟩
  let sLast : Fin s := ⟨s - 1, by have := d.hs; omega⟩
  -- Pick an arbitrary feasible table z₀ k for each k to fill outside the r × s block.
  let z₀ : ∀ k, d.family.State k := fun k => Classical.arbitrary (d.family.State k)
  -- Residual margins on the r × s block after keeping z₀ outside r × s.
  let r' : ℕ → Fin r → ℤ := fun k i =>
    (d.rowSum k (Fin.castLE d.hrR i) : ℤ) -
      ∑ j ∈ (univ : Finset (Fin S)).filter (fun j => ¬(j.1 < s)),
        (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j))
  let c' : ℕ → Fin s → ℤ := fun k j =>
    (d.colSum k (Fin.castLE d.hsS j) : ℤ) -
      ∑ i ∈ (univ : Finset (Fin R)).filter (fun i => ¬(i.1 < r)),
        (z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j))
  have hr'_eq (k : ℕ) (i : Fin r) :
      r' k i = ∑ j : Fin s, (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) := by
    have hrow := d.state_rowSum_eq k (z₀ k) (Fin.castLE d.hrR i)
    have hsplit : ∑ j : Fin S, (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j)) =
        (∑ j ∈ univ.filter (fun j : Fin S => j.1 < s),
          (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j))) +
        (∑ j ∈ univ.filter (fun j : Fin S => ¬(j.1 < s)),
          (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j))) :=
      (Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => j.1 < s) _).symm
    have hsub : (∑ j ∈ univ.filter (fun j : Fin S => j.1 < s),
        (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j))) =
        ∑ j : Fin s, (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) := by
      refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _; exact ⟨Fin.castLE d.hsS b, mem_filter.2 ⟨mem_univ _, b.2⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    dsimp only [r']
    linarith
  have hc'_eq (k : ℕ) (j : Fin s) :
      c' k j = ∑ i : Fin r, (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) := by
    have hcol := d.state_colSum_eq k (z₀ k) (Fin.castLE d.hsS j)
    have hsplit : ∑ i : Fin R, (z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j)) =
        (∑ i ∈ univ.filter (fun i : Fin R => i.1 < r),
          (z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j))) +
        (∑ i ∈ univ.filter (fun i : Fin R => ¬(i.1 < r)),
          (z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j))) :=
      (Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => i.1 < r) _).symm
    have hsub : (∑ i ∈ univ.filter (fun i : Fin R => i.1 < r),
        (z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j))) =
        ∑ i : Fin r, (z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) := by
      refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _; exact ⟨Fin.castLE d.hrR b, mem_filter.2 ⟨mem_univ _, b.2⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    dsimp only [c']
    linarith
  have hrc'_sum (k : ℕ) : ∑ i : Fin r, r' k i = ∑ j : Fin s, c' k j := by
    simp_rw [hr'_eq, hc'_eq]
    exact Finset.sum_comm
  -- Scaled limits of r' and c'
  have hscale_real : Tendsto (fun k => (d.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp d.tendsto_scale
  have hout_zero (i : Fin R) (j : Fin S) (hij : ¬(i.1 < r ∧ j.1 < s)) :
      Tendsto (fun k => ((z₀ k).1 (cellEquiv R S (i, j)) : ℝ) / d.scale k) atTop (𝓝 0) := by
    by_cases hi : i.1 < r
    · have hj : ¬(j.1 < s) := fun hj => hij ⟨hi, hj⟩
      refine squeeze_zero (fun k => div_nonneg (Int.cast_nonneg ((z₀ k).2.1 _))
        (Nat.cast_nonneg _)) (fun k => div_le_div_of_nonneg_right
          (by simpa using (Int.cast_le (R := ℝ)).2 (d.state_entry_le_col k (z₀ k) i j))
          (Nat.cast_nonneg _)) ?_
      simpa [hj] using d.col_lim j
    · refine squeeze_zero (fun k => div_nonneg (Int.cast_nonneg ((z₀ k).2.1 _))
        (Nat.cast_nonneg _)) (fun k => div_le_div_of_nonneg_right
          (by simpa using (Int.cast_le (R := ℝ)).2 (d.state_entry_le_row k (z₀ k) i j))
          (Nat.cast_nonneg _)) ?_
      simpa [hi] using d.row_lim i
  have hr'_lim (i : Fin r) : Tendsto (fun k => (r' k i : ℝ) / d.scale k) atTop (𝓝 (d.α i)) := by
    have h1 : Tendsto (fun k => (d.rowSum k (Fin.castLE d.hrR i) : ℝ) / d.scale k) atTop
        (𝓝 (d.α i)) := by
      simpa [i.2] using d.row_lim (Fin.castLE d.hrR i)
    have h2 : Tendsto (fun k => ∑ j ∈ (univ : Finset (Fin S)).filter (fun j => ¬(j.1 < s)),
        ((z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j)) : ℝ) / d.scale k) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum ((univ : Finset (Fin S)).filter (fun j => ¬(j.1 < s)))
        fun j hj => hout_zero (Fin.castLE d.hrR i) j (fun h => (mem_filter.1 hj).2 h.2)
    have heq : (fun k => (r' k i : ℝ) / d.scale k) =
        fun k => (d.rowSum k (Fin.castLE d.hrR i) : ℝ) / d.scale k -
          ∑ j ∈ (univ : Finset (Fin S)).filter (fun j => ¬(j.1 < s)),
            ((z₀ k).1 (cellEquiv R S (Fin.castLE d.hrR i, j)) : ℝ) / d.scale k := by
      funext k
      simp only [r', Int.cast_sub, Int.cast_natCast, Int.cast_sum, sub_div, Finset.sum_div]
    rw [heq]
    simpa using h1.sub h2
  have hc'_lim (j : Fin s) : Tendsto (fun k => (c' k j : ℝ) / d.scale k) atTop (𝓝 (d.β j)) := by
    have h1 : Tendsto (fun k => (d.colSum k (Fin.castLE d.hsS j) : ℝ) / d.scale k) atTop
        (𝓝 (d.β j)) := by
      simpa [j.2] using d.col_lim (Fin.castLE d.hsS j)
    have h2 : Tendsto (fun k => ∑ i ∈ (univ : Finset (Fin R)).filter (fun i => ¬(i.1 < r)),
        ((z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j)) : ℝ) / d.scale k) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum ((univ : Finset (Fin R)).filter (fun i => ¬(i.1 < r)))
        fun i hi => hout_zero i (Fin.castLE d.hsS j) (fun h => (mem_filter.1 hi).2 h.1)
    have heq : (fun k => (c' k j : ℝ) / d.scale k) =
        fun k => (d.colSum k (Fin.castLE d.hsS j) : ℝ) / d.scale k -
          ∑ i ∈ (univ : Finset (Fin R)).filter (fun i => ¬(i.1 < r)),
            ((z₀ k).1 (cellEquiv R S (i, Fin.castLE d.hsS j)) : ℝ) / d.scale k := by
      funext k
      simp only [c', Int.cast_sub, Int.cast_natCast, Int.cast_sum, sub_div, Finset.sum_div]
    rw [heq]
    simpa using h1.sub h2
  -- Define rounded entries on the r × s block.
  let fEntry : ℕ → Fin r → Fin s → ℤ := fun k i j =>
    ⌊(d.scale k : ℝ) * y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j))⌋
  let xBlk : ℕ → Fin r → Fin s → ℤ := fun k i j =>
    if i.1 < r - 1 then
      if j.1 < s - 1 then fEntry k i j
      else r' k i - ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1), fEntry k i j'
    else
      if j.1 < s - 1 then
        c' k j - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), fEntry k i' j
      else
        r' k rLast - ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1),
          (c' k j' - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), fEntry k i' j')
  -- Verify row and column sums of xBlk.
  have hxBlk_row (k : ℕ) (i : Fin r) : ∑ j : Fin s, xBlk k i j = r' k i := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin s => j.1 < s - 1)]
    have hnot : univ.filter (fun j : Fin s => ¬(j.1 < s - 1)) = {sLast} := by
      ext j; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, sLast]
      omega
    rw [hnot, Finset.sum_singleton]
    by_cases hi : i.1 < r - 1
    · have h1 : ∑ j ∈ univ.filter (fun j : Fin s => j.1 < s - 1), xBlk k i j =
          ∑ j ∈ univ.filter (fun j : Fin s => j.1 < s - 1), fEntry k i j :=
        Finset.sum_congr rfl fun j hj => by simp [xBlk, hi, (mem_filter.1 hj).2]
      have h2 : xBlk k i sLast =
          r' k i - ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1), fEntry k i j' := by
        simp [xBlk, hi, sLast]
      rw [h1, h2]; ring
    · have hir : i = rLast := Fin.ext (by dsimp [rLast]; omega)
      subst hir
      have h1 : ∑ j ∈ univ.filter (fun j : Fin s => j.1 < s - 1), xBlk k rLast j =
          ∑ j ∈ univ.filter (fun j : Fin s => j.1 < s - 1),
            (c' k j - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), fEntry k i' j) :=
        Finset.sum_congr rfl fun j hj => by simp [xBlk, hi, (mem_filter.1 hj).2]
      have h2 : xBlk k rLast sLast =
          r' k rLast - ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1),
            (c' k j' - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), fEntry k i' j') := by
        simp [xBlk, hi, sLast]
      rw [h1, h2]; ring
  have hxBlk_col (k : ℕ) (j : Fin s) : ∑ i : Fin r, xBlk k i j = c' k j := by
    by_cases hj : j.1 < s - 1
    · rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin r => i.1 < r - 1)]
      have hnot : univ.filter (fun i : Fin r => ¬(i.1 < r - 1)) = {rLast} := by
        ext i; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, rLast]
        omega
      rw [hnot, Finset.sum_singleton]
      have h1 : ∑ i ∈ univ.filter (fun i : Fin r => i.1 < r - 1), xBlk k i j =
          ∑ i ∈ univ.filter (fun i : Fin r => i.1 < r - 1), fEntry k i j :=
        Finset.sum_congr rfl fun i hi => by simp [xBlk, (mem_filter.1 hi).2, hj]
      have h2 : xBlk k rLast j =
          c' k j - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), fEntry k i' j := by
        simp [xBlk, rLast, hj]
      rw [h1, h2]; ring
    · have hjs : j = sLast := Fin.ext (by dsimp [sLast]; omega)
      subst hjs
      have htot : ∑ j' : Fin s, ∑ i : Fin r, xBlk k i j' = ∑ j' : Fin s, c' k j' := by
        rw [Finset.sum_comm]
        simp_rw [hxBlk_row]
        exact hrc'_sum k
      have hnot : univ.filter (fun j' : Fin s => ¬(j'.1 < s - 1)) = {sLast} := by
        ext j'; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, sLast]
        omega
      have htot1 := Finset.sum_filter_add_sum_filter_not univ (fun j' : Fin s => j'.1 < s - 1)
        (fun j' => ∑ i : Fin r, xBlk k i j')
      have htot2 := Finset.sum_filter_add_sum_filter_not univ (fun j' : Fin s => j'.1 < s - 1) (c' k)
      rw [hnot, Finset.sum_singleton] at htot1 htot2
      have hprev : ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1), ∑ i : Fin r, xBlk k i j' =
          ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1), c' k j' := by
        refine Finset.sum_congr rfl fun j' hj' => ?_
        have hj'' := (mem_filter.1 hj').2
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin r => i.1 < r - 1)]
        have hnotr : univ.filter (fun i : Fin r => ¬(i.1 < r - 1)) = {rLast} := by
          ext i; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, rLast]
          omega
        rw [hnotr, Finset.sum_singleton]
        have h1 : ∑ i ∈ univ.filter (fun i : Fin r => i.1 < r - 1), xBlk k i j' =
            ∑ i ∈ univ.filter (fun i : Fin r => i.1 < r - 1), fEntry k i j' :=
          Finset.sum_congr rfl fun i hi => by simp [xBlk, (mem_filter.1 hi).2, hj'']
        have h2 : xBlk k rLast j' =
            c' k j' - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), fEntry k i' j' := by
          simp [xBlk, rLast, hj'']
        rw [h1, h2]; ring
      linarith
  -- Limits of fEntry and xBlk divided by scale.
  have hfEntry_lim (i : Fin r) (j : Fin s) :
      Tendsto (fun k => (fEntry k i j : ℝ) / d.scale k) atTop
        (𝓝 (y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)))) := by
    have hinv : Tendsto (fun k => (d.scale k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hscale_real
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hinv
    have hL : (0 : ℝ) < d.scale k := Nat.cast_pos.2 (d.scale_pos k)
    have hfl1 := Int.floor_le ((d.scale k : ℝ) * y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)))
    have hfl2 := Int.lt_floor_add_one ((d.scale k : ℝ) * y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)))
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hL]
      have : -((d.scale k : ℝ)⁻¹) * d.scale k = -1 := by field_simp
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hL]
      have : (d.scale k : ℝ)⁻¹ * d.scale k = 1 := by field_simp
      linarith
  have hxBlk_lim (i : Fin r) (j : Fin s) :
      Tendsto (fun k => (xBlk k i j : ℝ) / d.scale k) atTop
        (𝓝 (y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)))) := by
    by_cases hi : i.1 < r - 1
    · by_cases hj : j.1 < s - 1
      · simpa [xBlk, hi, hj] using hfEntry_lim i j
      · have hjs : j = sLast := Fin.ext (by dsimp [sLast]; omega)
        subst hjs
        have heq : (fun k => (xBlk k i sLast : ℝ) / d.scale k) =
            fun k => (r' k i : ℝ) / d.scale k -
              ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1), (fEntry k i j' : ℝ) / d.scale k := by
          funext k; simp only [xBlk, hi, sLast, lt_irrefl, ↓reduceIte, Int.cast_sub, Int.cast_sum,
            sub_div, Finset.sum_div]
        rw [heq]
        have hlim := (hr'_lim i).sub
          (tendsto_finset_sum (univ.filter (fun j' : Fin s => j'.1 < s - 1)) fun j' _ => hfEntry_lim i j')
        have hval : d.α i - ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1),
            y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j')) =
            y (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS sLast)) := by
          have hrow := hy.2.2.1 i
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun j' : Fin s => j'.1 < s - 1)] at hrow
          have hnot : univ.filter (fun j' : Fin s => ¬(j'.1 < s - 1)) = {sLast} := by
            ext j'; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, sLast]
            omega
          rw [hnot, Finset.sum_singleton] at hrow
          linarith
        rwa [hval] at hlim
    · have hir : i = rLast := Fin.ext (by dsimp [rLast]; omega)
      subst hir
      by_cases hj : j.1 < s - 1
      · have heq : (fun k => (xBlk k rLast j : ℝ) / d.scale k) =
            fun k => (c' k j : ℝ) / d.scale k -
              ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), (fEntry k i' j : ℝ) / d.scale k := by
          funext k; simp only [xBlk, rLast, lt_irrefl, ↓reduceIte, hj, Int.cast_sub, Int.cast_sum,
            sub_div, Finset.sum_div]
        rw [heq]
        have hlim := (hc'_lim j).sub
          (tendsto_finset_sum (univ.filter (fun i' : Fin r => i'.1 < r - 1)) fun i' _ => hfEntry_lim i' j)
        have hval : d.β j - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1),
            y (cellEquiv R S (Fin.castLE d.hrR i', Fin.castLE d.hsS j)) =
            y (cellEquiv R S (Fin.castLE d.hrR rLast, Fin.castLE d.hsS j)) := by
          have hcol := hy.2.2.2 j
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun i' : Fin r => i'.1 < r - 1)] at hcol
          have hnot : univ.filter (fun i' : Fin r => ¬(i'.1 < r - 1)) = {rLast} := by
            ext i'; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, rLast]
            omega
          rw [hnot, Finset.sum_singleton] at hcol
          linarith
        rwa [hval] at hlim
      · have hjs : j = sLast := Fin.ext (by dsimp [sLast]; omega)
        subst hjs
        have heq : (fun k => (xBlk k rLast sLast : ℝ) / d.scale k) =
            fun k => (r' k rLast : ℝ) / d.scale k -
              ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1),
                ((c' k j' : ℝ) / d.scale k -
                  ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1), (fEntry k i' j' : ℝ) / d.scale k) := by
          funext k
          simp only [xBlk, rLast, sLast, lt_irrefl, ↓reduceIte, Int.cast_sub, Int.cast_sum,
            sub_div, Finset.sum_div]
        rw [heq]
        have hlim := (hr'_lim rLast).sub
          (tendsto_finset_sum (univ.filter (fun j' : Fin s => j'.1 < s - 1)) fun j' _ =>
            (hc'_lim j').sub
              (tendsto_finset_sum (univ.filter (fun i' : Fin r => i'.1 < r - 1)) fun i' _ => hfEntry_lim i' j'))
        have hval : d.α rLast - ∑ j' ∈ univ.filter (fun j' : Fin s => j'.1 < s - 1),
            (d.β j' - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1),
              y (cellEquiv R S (Fin.castLE d.hrR i', Fin.castLE d.hsS j'))) =
            y (cellEquiv R S (Fin.castLE d.hrR rLast, Fin.castLE d.hsS sLast)) := by
          have hterm (j' : Fin s) :
              d.β j' - ∑ i' ∈ univ.filter (fun i' : Fin r => i'.1 < r - 1),
                y (cellEquiv R S (Fin.castLE d.hrR i', Fin.castLE d.hsS j')) =
              y (cellEquiv R S (Fin.castLE d.hrR rLast, Fin.castLE d.hsS j')) := by
            have hcol := hy.2.2.2 j'
            rw [← Finset.sum_filter_add_sum_filter_not univ (fun i' : Fin r => i'.1 < r - 1)] at hcol
            have hnot : univ.filter (fun i' : Fin r => ¬(i'.1 < r - 1)) = {rLast} := by
              ext i'; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, rLast]
              omega
            rw [hnot, Finset.sum_singleton] at hcol
            linarith
          simp_rw [hterm]
          have hrow := hy.2.2.1 rLast
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun j' : Fin s => j'.1 < s - 1)] at hrow
          have hnot : univ.filter (fun j' : Fin s => ¬(j'.1 < s - 1)) = {sLast} := by
            ext j'; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, sLast]
            omega
          rw [hnot, Finset.sum_singleton] at hrow
          linarith
        rwa [hval] at hlim
  -- Combine xBlk on r × s with z₀ outside r × s.
  let w : ℕ → Fin (R * S) → ℤ := fun k a =>
    let p := (cellEquiv R S).symm a
    if hi : p.1.1 < r then
      if hj : p.2.1 < s then xBlk k ⟨p.1.1, hi⟩ ⟨p.2.1, hj⟩ else (z₀ k).1 a
    else (z₀ k).1 a
  have hw_nonneg : ∀ᶠ k in atTop, ∀ a : Fin (R * S), 0 ≤ w k a := by
    have hall : ∀ᶠ k in atTop, ∀ p : Fin r × Fin s, 0 < (xBlk k p.1 p.2 : ℝ) / d.scale k :=
      eventually_all.2 fun p => (hxBlk_lim p.1 p.2).eventually (Ioi_mem_nhds (hy_pos p.1 p.2))
    filter_upwards [hall] with k hk a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    simp only [w, Equiv.symm_apply_apply]
    split_ifs with hi hj
    · have hpos := hk (⟨i.1, hi⟩, ⟨j.1, hj⟩)
      have hL : (0 : ℝ) < d.scale k := Nat.cast_pos.2 (d.scale_pos k)
      have h0 : (0 : ℝ) < xBlk k ⟨i.1, hi⟩ ⟨j.1, hj⟩ := (div_pos_iff_of_pos_right hL).1 hpos
      exact_mod_cast h0.le
    · exact (z₀ k).2.1 _
    · exact (z₀ k).2.1 _
  have hw_mulVec (k : ℕ) : d.moveData.A.mulVec (w k) = d.family.rhs k := by
    refine d.mulVec_eq_rhs_of_sums k (w k) (fun i => ?_) (fun j => ?_)
    · by_cases hi : i.1 < r
      · rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => j.1 < s)]
        have h1 : ∑ j ∈ univ.filter (fun j : Fin S => j.1 < s), w k (cellEquiv R S (i, j)) =
            ∑ j : Fin s, xBlk k ⟨i.1, hi⟩ j := by
          refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b _; exact ⟨Fin.castLE d.hsS b, mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
          · intro j hj; simp [w, hi, (mem_filter.1 hj).2]
        have h2 : ∑ j ∈ univ.filter (fun j : Fin S => ¬(j.1 < s)), w k (cellEquiv R S (i, j)) =
            ∑ j ∈ univ.filter (fun j : Fin S => ¬(j.1 < s)), (z₀ k).1 (cellEquiv R S (i, j)) :=
          Finset.sum_congr rfl fun j hj => by simp [w, hi, (mem_filter.1 hj).2]
        rw [h1, h2, hxBlk_row]
        dsimp only [r']
        have hi_eq : Fin.castLE d.hrR ⟨i.1, hi⟩ = i := Fin.ext rfl
        rw [hi_eq]; ring
      · have h1 : ∑ j : Fin S, w k (cellEquiv R S (i, j)) =
            ∑ j : Fin S, (z₀ k).1 (cellEquiv R S (i, j)) :=
          Finset.sum_congr rfl fun j _ => by simp [w, hi]
        rw [h1]
        exact d.state_rowSum_eq k (z₀ k) i
    · by_cases hj : j.1 < s
      · rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => i.1 < r)]
        have h1 : ∑ i ∈ univ.filter (fun i : Fin R => i.1 < r), w k (cellEquiv R S (i, j)) =
            ∑ i : Fin r, xBlk k i ⟨j.1, hj⟩ := by
          refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b _; exact ⟨Fin.castLE d.hrR b, mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
          · intro i hi; simp [w, (mem_filter.1 hi).2, hj]
        have h2 : ∑ i ∈ univ.filter (fun i : Fin R => ¬(i.1 < r)), w k (cellEquiv R S (i, j)) =
            ∑ i ∈ univ.filter (fun i : Fin R => ¬(i.1 < r)), (z₀ k).1 (cellEquiv R S (i, j)) :=
          Finset.sum_congr rfl fun i hi => by simp [w, (mem_filter.1 hi).2]
        rw [h1, h2, hxBlk_col]
        dsimp only [c']
        have hj_eq : Fin.castLE d.hsS ⟨j.1, hj⟩ = j := Fin.ext rfl
        rw [hj_eq]; ring
      · have h1 : ∑ i : Fin R, w k (cellEquiv R S (i, j)) =
            ∑ i : Fin R, (z₀ k).1 (cellEquiv R S (i, j)) :=
          Finset.sum_congr rfl fun i _ => by simp [w, hj]
        rw [h1]
        exact d.state_colSum_eq k (z₀ k) j
  -- Build the sequence of valid states (falling back to z₀ on the finitely many early k).
  classical
  let z : ∀ k, d.family.State k := fun k =>
    if h : ∀ a, 0 ≤ w k a then ⟨w k, h, hw_mulVec k⟩ else z₀ k
  refine ⟨z, ?_⟩
  have hpi : Tendsto (fun k => ((d.scale k : ℝ)⁻¹ • toE (z k).1).ofLp) atTop (𝓝 y.ofLp) := by
    rw [tendsto_pi_nhds]
    intro a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    have hev : ∀ᶠ k in atTop, ((d.scale k : ℝ)⁻¹ • toE (z k).1) (cellEquiv R S (i, j)) =
        (w k (cellEquiv R S (i, j)) : ℝ) / d.scale k := by
      filter_upwards [hw_nonneg] with k hk
      simp only [z, dite_eq_left hk, PiLp.smul_apply, smul_eq_mul, toE_apply, div_eq_inv_mul]
    rw [tendsto_congr' hev]
    simp only [w, Equiv.symm_apply_apply]
    split_ifs with hi hj
    · exact hxBlk_lim ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have hij : ¬(i.1 < r ∧ j.1 < s) := fun h => hj h.2
      rw [hy.2.1 i j hij]
      exact hout_zero i j hij
    · have hij : ¬(i.1 < r ∧ j.1 < s) := fun h => hi h.1
      rw [hy.2.1 i j hij]
      exact hout_zero i j hij
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (R * S) => ℝ)).continuousAt.tendsto.comp hpi

/-- Base points `z_k⁰ ∈ F_k` whose scaled positions converge to `interiorPoint`. -/
def baseState : ∀ k, d.family.State k :=
  (d.exists_approx_of_pos d.interiorPoint_mem d.interiorPoint_pos).choose

theorem tendsto_baseState :
    Tendsto (fun k => (d.scale k : ℝ)⁻¹ • toE (d.baseState k).1) atTop (𝓝 d.interiorPoint) :=
  (d.exists_approx_of_pos d.interiorPoint_mem d.interiorPoint_pos).choose_spec

/-- Hausdorff convergence of `(F_k - z_k⁰) / L_k` to `limitBody`. -/
theorem tendsto_hausdorffEDist_limitBody :
    Tendsto (fun k => hausdorffEDist
      (range fun z : d.family.State k =>
        (d.scale k : ℝ)⁻¹ • (toE z.1 - toE (d.baseState k).1)) d.limitBody)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  -- Upper bound: eventually every scaled state is within δ of limitBody.
  have hupper : ∀ᶠ k in atTop, ∀ z : d.family.State k,
      infEDist ((d.scale k : ℝ)⁻¹ • (toE z.1 - toE (d.baseState k).1)) d.limitBody ≤ ENNReal.ofReal δ := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ k in atTop, ∃ z : d.family.State k,
        ENNReal.ofReal δ < infEDist ((d.scale k : ℝ)⁻¹ • (toE z.1 - toE (d.baseState k).1)) d.limitBody := by
      exact hnot.mono fun k hk => by push_neg at hk; exact hk
    -- Extract a strictly increasing subsequence φ and states z_m.
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose z hz using hφ
    -- Scaled unshifted states u m = L_{φ m}⁻¹ • toE (z m).1 are bounded.
    let u : ℕ → E (R * S) := fun m => (d.scale (φ m) : ℝ)⁻¹ • toE (z m).1
    have htot_lim : Tendsto (fun k => (∑ i : Fin R, (d.rowSum k i : ℝ)) / d.scale k) atTop
        (𝓝 d.totalMass) := by
      have := tendsto_finset_sum (univ : Finset (Fin R)) fun i _ => d.row_lim i
      simpa [Finset.sum_div, sum_fin_dite d.hrR d.α, totalMass] using this
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ m, ‖u m‖ ≤ B := by
      have hbdd : ∀ᶠ k in atTop, (∑ i : Fin R, (d.rowSum k i : ℝ)) / d.scale k ≤ d.totalMass + 1 :=
        htot_lim.eventually (Iic_mem_nhds (by linarith))
      rw [Filter.eventually_atTop] at hbdd
      obtain ⟨K, hK⟩ := hbdd
      let M₀ : ℝ := max (d.totalMass + 1)
        ((Finset.range (K + 1)).sup' (by simp) fun k => (∑ i : Fin R, (d.rowSum k i : ℝ)) / d.scale k)
      have hM₀ (k : ℕ) : (∑ i : Fin R, (d.rowSum k i : ℝ)) / d.scale k ≤ M₀ := by
        by_cases hk : K ≤ k
        · exact (hK k hk).trans (le_max_left _ _)
        · exact (Finset.le_sup' (fun k => (∑ i : Fin R, (d.rowSum k i : ℝ)) / d.scale k)
            (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
      have hM₀_nn : 0 ≤ M₀ := (by linarith [d.totalMass_pos] : (0 : ℝ) ≤ d.totalMass + 1).trans (le_max_left _ _)
      refine ⟨√(R * S : ℝ) * M₀, fun m => ?_⟩
      rw [EuclideanSpace.norm_eq]
      have hcoord (a : Fin (R * S)) : ‖u m a‖ ≤ M₀ := by
        obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
        have hnn : 0 ≤ u m (cellEquiv R S (i, j)) :=
          mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Int.cast_nonneg ((z m).2.1 _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle : u m (cellEquiv R S (i, j)) ≤ (d.rowSum (φ m) i : ℝ) / d.scale (φ m) := by
          simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast d.state_entry_le_row (φ m) (z m) i j)
            (inv_nonneg.2 (Nat.cast_nonneg _))
        have hle2 : (d.rowSum (φ m) i : ℝ) / d.scale (φ m) ≤
            (∑ i' : Fin R, (d.rowSum (φ m) i' : ℝ)) / d.scale (φ m) :=
          div_le_div_of_nonneg_right (Finset.single_le_sum (fun i' _ => Nat.cast_nonneg _) (mem_univ i))
            (Nat.cast_nonneg _)
        exact (hle.trans hle2).trans (hM₀ (φ m))
      calc √(∑ a : Fin (R * S), ‖u m a‖ ^ 2)
          ≤ √(∑ _a : Fin (R * S), M₀ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord a) 2)
        _ = √((R * S : ℝ) * M₀ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = √(R * S : ℝ) * M₀ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM₀_nn]
    -- Compact closed ball gives a convergent subsequence.
    have hcomp : IsCompact (Metric.closedBall (0 : E (R * S)) B) := isCompact_closedBall 0 B
    obtain ⟨y, _, ψ, hψ_mono, hy_lim⟩ :=
      hcomp.tendsto_subseq (fun m => by rw [Metric.mem_closedBall, dist_zero_right]; exact hB m)
    -- Show y ∈ transportPolytope.
    have hy_mem : y ∈ d.transportPolytope := by
      have hcoord (a : Fin (R * S)) : Tendsto (fun m => u (ψ m) a) atTop (𝓝 (y a)) :=
        (PiLp.continuous_apply 2 _ a).continuousAt.tendsto.comp hy_lim
      have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      refine ⟨fun a => ge_of_tendsto (hcoord a) (Eventually.of_forall fun m =>
          mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Int.cast_nonneg ((z (ψ m)).2.1 a))),
        fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
      · have hle : Tendsto (fun m => u (ψ m) (cellEquiv R S (i, j))) atTop (𝓝 0) := by
          by_cases hi : i.1 < r
          · have hj : ¬(j.1 < s) := fun hj => hij ⟨hi, hj⟩
            refine squeeze_zero (fun m => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
              (Int.cast_nonneg ((z (ψ m)).2.1 _))) (fun m => by
                simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_left
                  (by simpa using (Int.cast_le (R := ℝ)).2 (d.state_entry_le_col (φ (ψ m)) (z (ψ m)) i j))
                  (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
            simpa [Function.comp_def, hj, div_eq_inv_mul] using (d.col_lim j).comp hcomp_mono.tendsto_atTop
          · refine squeeze_zero (fun m => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
              (Int.cast_nonneg ((z (ψ m)).2.1 _))) (fun m => by
                simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_left
                  (by simpa using (Int.cast_le (R := ℝ)).2 (d.state_entry_le_row (φ (ψ m)) (z (ψ m)) i j))
                  (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
            simpa [Function.comp_def, hi, div_eq_inv_mul] using (d.row_lim i).comp hcomp_mono.tendsto_atTop
        exact tendsto_nhds_unique (hcoord (cellEquiv R S (i, j))) hle
      · have hsum_all : ∑ j : Fin S, y (cellEquiv R S (Fin.castLE d.hrR i, j)) = d.α i := by
          have h1 : Tendsto (fun m => ∑ j : Fin S, u (ψ m) (cellEquiv R S (Fin.castLE d.hrR i, j)))
              atTop (𝓝 (∑ j : Fin S, y (cellEquiv R S (Fin.castLE d.hrR i, j)))) :=
            tendsto_finset_sum _ fun j _ => hcoord _
          have h2 : (fun m => ∑ j : Fin S, u (ψ m) (cellEquiv R S (Fin.castLE d.hrR i, j))) =
              fun m => (d.rowSum (φ (ψ m)) (Fin.castLE d.hrR i) : ℝ) / d.scale (φ (ψ m)) := by
            funext m
            simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, ← Finset.mul_sum, div_eq_inv_mul]
            congr 1
            exact_mod_cast d.state_rowSum_eq (φ (ψ m)) (z (ψ m)) (Fin.castLE d.hrR i)
          rw [h2] at h1
          have h3 : Tendsto (fun m => (d.rowSum (φ (ψ m)) (Fin.castLE d.hrR i) : ℝ) / d.scale (φ (ψ m)))
              atTop (𝓝 (d.α i)) := by
            simpa [Function.comp_def, i.2] using
              (d.row_lim (Fin.castLE d.hrR i)).comp hcomp_mono.tendsto_atTop
          exact tendsto_nhds_unique h1 h3
        rw [← sum_fin_of_support d.hsS (fun j => y (cellEquiv R S (Fin.castLE d.hrR i, j)))
          (fun j hj => by
            have hle : Tendsto (fun m => u (ψ m) (cellEquiv R S (Fin.castLE d.hrR i, j))) atTop (𝓝 0) :=
              squeeze_zero (fun m => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
                (Int.cast_nonneg ((z (ψ m)).2.1 _)))
                (fun m => by
                  simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, div_eq_inv_mul]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa using (Int.cast_le (R := ℝ)).2 (d.state_entry_le_col (φ (ψ m)) (z (ψ m)) (Fin.castLE d.hrR i) j))
                    (inv_nonneg.2 (Nat.cast_nonneg _)))
                (by simpa [Function.comp_def, hj, div_eq_inv_mul] using
                  (d.col_lim j).comp hcomp_mono.tendsto_atTop)
            exact tendsto_nhds_unique (hcoord _) hle)]
        exact hsum_all
      · have hsum_all : ∑ i : Fin R, y (cellEquiv R S (i, Fin.castLE d.hsS j)) = d.β j := by
          have h1 : Tendsto (fun m => ∑ i : Fin R, u (ψ m) (cellEquiv R S (i, Fin.castLE d.hsS j)))
              atTop (𝓝 (∑ i : Fin R, y (cellEquiv R S (i, Fin.castLE d.hsS j)))) :=
            tendsto_finset_sum _ fun i _ => hcoord _
          have h2 : (fun m => ∑ i : Fin R, u (ψ m) (cellEquiv R S (i, Fin.castLE d.hsS j))) =
              fun m => (d.colSum (φ (ψ m)) (Fin.castLE d.hsS j) : ℝ) / d.scale (φ (ψ m)) := by
            funext m
            simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, ← Finset.mul_sum, div_eq_inv_mul]
            congr 1
            exact_mod_cast d.state_colSum_eq (φ (ψ m)) (z (ψ m)) (Fin.castLE d.hsS j)
          rw [h2] at h1
          have h3 : Tendsto (fun m => (d.colSum (φ (ψ m)) (Fin.castLE d.hsS j) : ℝ) / d.scale (φ (ψ m)))
              atTop (𝓝 (d.β j)) := by
            simpa [Function.comp_def, j.2] using
              (d.col_lim (Fin.castLE d.hsS j)).comp hcomp_mono.tendsto_atTop
          exact tendsto_nhds_unique h1 h3
        rw [← sum_fin_of_support d.hrR (fun i => y (cellEquiv R S (i, Fin.castLE d.hsS j)))
          (fun i hi => by
            have hle : Tendsto (fun m => u (ψ m) (cellEquiv R S (i, Fin.castLE d.hsS j))) atTop (𝓝 0) :=
              squeeze_zero (fun m => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
                (Int.cast_nonneg ((z (ψ m)).2.1 _)))
                (fun m => by
                  simp only [u, PiLp.smul_apply, smul_eq_mul, toE_apply, div_eq_inv_mul]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa using (Int.cast_le (R := ℝ)).2 (d.state_entry_le_row (φ (ψ m)) (z (ψ m)) i (Fin.castLE d.hsS j)))
                    (inv_nonneg.2 (Nat.cast_nonneg _)))
                (by simpa [Function.comp_def, hi, div_eq_inv_mul] using
                  (d.row_lim i).comp hcomp_mono.tendsto_atTop)
            exact tendsto_nhds_unique (hcoord _) hle)]
        exact hsum_all
    -- Contradiction: shifted subsequence converges to y - interiorPoint ∈ limitBody.
    have hshift : Tendsto (fun m => (d.scale (φ (ψ m)) : ℝ)⁻¹ •
        (toE (z (ψ m)).1 - toE (d.baseState (φ (ψ m))).1)) atTop (𝓝 (y - d.interiorPoint)) := by
      have hsub := hy_lim.sub (d.tendsto_baseState.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      simpa [u, smul_sub] using hsub
    have hlt := (tendsto_iff_dist_tendsto_zero.1 hshift).eventually (Iio_mem_nhds hδpos)
    obtain ⟨m, hm⟩ := hlt.exists
    have h1 := hz (ψ m)
    have h2 : infEDist ((d.scale (φ (ψ m)) : ℝ)⁻¹ •
        (toE (z (ψ m)).1 - toE (d.baseState (φ (ψ m))).1)) d.limitBody ≤
        edist ((d.scale (φ (ψ m)) : ℝ)⁻¹ •
          (toE (z (ψ m)).1 - toE (d.baseState (φ (ψ m))).1)) (y - d.interiorPoint) :=
      infEDist_le_edist_of_mem ⟨y, hy_mem, rfl⟩
    rw [edist_dist] at h2
    exact absurd (h1.trans_le (h2.trans (ENNReal.ofReal_le_ofReal hm.le))) (lt_irrefl _)
  -- Lower bound: finite net on compact limitBody + interpolation to strictly positive points.
  have hlower : ∀ᶠ k in atTop, ∀ x ∈ d.limitBody,
      infEDist x (range fun z : d.family.State k =>
        (d.scale k : ℝ)⁻¹ • (toE z.1 - toE (d.baseState k).1)) ≤ ENNReal.ofReal δ := by
    have hδ3 : 0 < δ / 3 := by linarith
    obtain ⟨F, hFsub, hFfin, hFcov⟩ := d.isCompact_limitBody.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball (x := x) (ε := δ / 3))
      (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ3))
    have : Finite F := hFfin.to_subtype
    -- For each net point x ∈ F, find a strictly positive point p ∈ transportPolytope with
    -- dist (p - interiorPoint) x < δ / 3, and approximate p by states.
    have hex_net (x : E (R * S)) (hx : x ∈ F) :
        ∃ z : ∀ k, d.family.State k, ∀ᶠ k in atTop,
          dist x ((d.scale k : ℝ)⁻¹ • (toE (z k).1 - toE (d.baseState k).1)) < 2 * (δ / 3) := by
      obtain ⟨w, hw, rfl⟩ := hFsub hx
      -- Interpolate (1 - t) • w + t • interiorPoint for small t ∈ (0, 1).
      let R₀ := ‖d.interiorPoint - w‖ + 1
      let t : ℝ := min (1 / 2) ((δ / 3) / R₀)
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ3 (by positivity))
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let p : E (R * S) := (1 - t) • w + t • d.interiorPoint
      have hp_mem : p ∈ d.transportPolytope :=
        d.convex_transportPolytope hw d.interiorPoint_mem (by linarith) ht0.le (by ring)
      have hp_pos : ∀ (i : Fin r) (j : Fin s),
          0 < p (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) := by
        intro i j
        simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ (1 - t) * w (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) :=
          mul_nonneg (by linarith) (hw.1 _)
        have h2 : 0 < t * d.interiorPoint (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) :=
          mul_pos ht0 (d.interiorPoint_pos i j)
        linarith
      obtain ⟨z, hz⟩ := d.exists_approx_of_pos hp_mem hp_pos
      refine ⟨z, ?_⟩
      have hshift : Tendsto (fun k => (d.scale k : ℝ)⁻¹ • (toE (z k).1 - toE (d.baseState k).1))
          atTop (𝓝 (p - d.interiorPoint)) := by
        simpa [smul_sub] using hz.sub d.tendsto_baseState
      have hclose : dist (w - d.interiorPoint) (p - d.interiorPoint) < δ / 3 := by
        rw [dist_eq_norm, sub_sub_sub_cancel_right]
        have heq : w - p = (-t) • (d.interiorPoint - w) := by
          dsimp only [p]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
        calc t * ‖d.interiorPoint - w‖ ≤ ((δ / 3) / R₀) * ‖d.interiorPoint - w‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < ((δ / 3) / R₀) * R₀ :=
              mul_lt_mul_of_pos_left (by dsimp [R₀]; linarith) (div_pos hδ3 (by positivity))
          _ = δ / 3 := div_mul_cancel₀ _ (by dsimp [R₀]; positivity)
      filter_upwards [(tendsto_iff_dist_tendsto_zero.1 hshift).eventually (Iio_mem_nhds hδ3)] with k hk
      calc dist (w - d.interiorPoint) ((d.scale k : ℝ)⁻¹ • (toE (z k).1 - toE (d.baseState k).1))
          ≤ dist (w - d.interiorPoint) (p - d.interiorPoint) +
            dist (p - d.interiorPoint) ((d.scale k : ℝ)⁻¹ • (toE (z k).1 - toE (d.baseState k).1)) :=
            dist_triangle _ _ _
        _ < δ / 3 + δ / 3 := by rw [dist_comm (p - d.interiorPoint)]; exact add_lt_add hclose hk
        _ = 2 * (δ / 3) := by ring
    choose zF hzF using fun x : F => hex_net x.1 x.2
    have hall : ∀ᶠ k in atTop, ∀ x : F,
        dist x.1 ((d.scale k : ℝ)⁻¹ • (toE (zF x k).1 - toE (d.baseState k).1)) < 2 * (δ / 3) :=
      eventually_all.2 hzF
    filter_upwards [hall] with k hk x hx
    have hx' := hFcov hx
    rw [Set.mem_iUnion₂] at hx'
    obtain ⟨y, hyF, hxy⟩ := hx'
    have hdist : dist x ((d.scale k : ℝ)⁻¹ • (toE (zF ⟨y, hyF⟩ k).1 - toE (d.baseState k).1)) < δ := by
      calc dist x ((d.scale k : ℝ)⁻¹ • (toE (zF ⟨y, hyF⟩ k).1 - toE (d.baseState k).1))
          ≤ dist x y + dist y ((d.scale k : ℝ)⁻¹ • (toE (zF ⟨y, hyF⟩ k).1 - toE (d.baseState k).1)) :=
            dist_triangle _ _ _
        _ < δ / 3 + 2 * (δ / 3) := add_lt_add (Metric.mem_ball.1 hxy) (hk ⟨y, hyF⟩)
        _ = δ := by ring
    refine (infEDist_le_edist_of_mem (Set.mem_range_self (zF ⟨y, hyF⟩ k))).trans ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist.le
  rw [← Filter.eventually_atTop]
  filter_upwards [hupper, hlower] with k hu hl
  refine (hausdorffEDist_le_of_infEDist ?_ hl).trans hδle
  rintro _ ⟨z, rfl⟩
  exact hu z

/-- The concrete `ScalingLimit` for a thin-margin family of `R × S` tables. -/
def scalingLimit : ScalingLimit d.family where
  base := d.baseState
  K := d.limitBody
  isCompact := d.isCompact_limitBody
  nontrivial := d.nontrivial_limitBody
  tendsto_hausdorffEDist := d.tendsto_hausdorffEDist_limitBody

/-! ### Characterization of the tangent space `S.V` -/

/-- The subspace of `E (R * S)` supported on the `r × s` block with zero row and column sums. -/
def blockZeroSubspace (r R s S : ℕ) : Submodule ℝ (E (R * S)) where
  carrier := {v | (∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → v (cellEquiv R S (i, j)) = 0) ∧
    (∀ i : Fin R, ∑ j : Fin S, v (cellEquiv R S (i, j)) = 0) ∧
    (∀ j : Fin S, ∑ i : Fin R, v (cellEquiv R S (i, j)) = 0)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv => ⟨fun i j hij => by simp [hu.1 i j hij, hv.1 i j hij],
    fun i => by simp [Finset.sum_add_distrib, hu.2.1 i, hv.2.1 i],
    fun j => by simp [Finset.sum_add_distrib, hu.2.2 j, hv.2.2 j]⟩
  smul_mem' := fun c {v} hv => ⟨fun i j hij => by simp [hv.1 i j hij],
    fun i => by simp [← Finset.mul_sum, hv.2.1 i],
    fun j => by simp [← Finset.mul_sum, hv.2.2 j]⟩

theorem scalingLimit_V_eq : d.scalingLimit.V = blockZeroSubspace r R s S := by
  apply le_antisymm
  · rw [ScalingLimit.V, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i j hij => by simp [hx.2.1 i j hij, d.interiorPoint_mem.2.1 i j hij],
      fun i => ?_, fun j => ?_⟩
    · simp only [PiLp.sub_apply, Finset.sum_sub_distrib, d.transportPolytope_rowSum_all hx i,
        d.transportPolytope_rowSum_all d.interiorPoint_mem i, sub_self]
    · simp only [PiLp.sub_apply, Finset.sum_sub_distrib, d.transportPolytope_colSum_all hx j,
        d.transportPolytope_colSum_all d.interiorPoint_mem j, sub_self]
  · intro v hv
    have hrow : ∀ i : Fin r, ∑ j : Fin s,
        v (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = 0 := fun i => by
      rw [← sum_fin_of_support d.hsS (fun j => v (cellEquiv R S (Fin.castLE d.hrR i, j)))
        (fun j hj => hv.1 _ j (fun h => hj h.2))]
      exact hv.2.1 (Fin.castLE d.hrR i)
    have hcol : ∀ j : Fin s, ∑ i : Fin r,
        v (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) = 0 := fun j => by
      rw [← sum_fin_of_support d.hrR (fun i => v (cellEquiv R S (i, Fin.castLE d.hsS j)))
        (fun i hi => hv.1 i _ (fun h => hi h.1))]
      exact hv.2.2 (Fin.castLE d.hsS j)
    obtain ⟨t, ht, hmem⟩ := d.add_smul_mem_transportPolytope hv.1 hrow hcol
    have htv : t • v ∈ d.scalingLimit.V :=
      Submodule.subset_span ⟨d.interiorPoint + t • v, hmem, add_sub_cancel_left _ _⟩
    have := d.scalingLimit.V.smul_mem t⁻¹ htv
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-! ### Bounded coordinates `H` and joint label set `Y` -/

/-- The cells touching at least one bounded margin (`M ≤ i` or `N ≤ j`). -/
def thinH (M R N S : ℕ) : Finset (Fin (R * S)) :=
  Finset.univ.filter fun a =>
    let p := (cellEquiv R S).symm a
    M ≤ p.1.1 ∨ N ≤ p.2.1

theorem mem_thinH_iff (M R N S : ℕ) (i : Fin R) (j : Fin S) :
    cellEquiv R S (i, j) ∈ thinH M R N S ↔ M ≤ i.1 ∨ N ≤ j.1 := by
  simp [thinH]

/-- Upper bound on every entry of a bounded label. -/
def labelBound : ℕ := (∑ i : Fin R, d.rowBound i) + (∑ j : Fin S, d.colBound j)

/-- All nonnegative integer configurations on `thinH` obeying the fixed bounded margins. -/
def thinY : Finset (thinH M R N S → ℤ) :=
  (Fintype.piFinset fun _ : thinH M R N S => Finset.Icc (0 : ℤ) (d.labelBound : ℤ)).filter fun y =>
    (∀ i : Fin R, (hi : M ≤ i.1) →
      ∑ j : Fin S, y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ =
        (d.rowBound i : ℤ)) ∧
    (∀ j : Fin S, (hj : N ≤ j.1) →
      ∑ i : Fin R, y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩ =
        (d.colBound j : ℤ))

theorem mem_thinY_iff (y : thinH M R N S → ℤ) :
    y ∈ d.thinY ↔
      (∀ a, 0 ≤ y a) ∧
      (∀ i : Fin R, (hi : M ≤ i.1) →
        ∑ j : Fin S, y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ =
          (d.rowBound i : ℤ)) ∧
      (∀ j : Fin S, (hj : N ≤ j.1) →
        ∑ i : Fin R, y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩ =
          (d.colBound j : ℤ)) := by
  simp only [thinY, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun a => (h1 a).1, h2, h3⟩
  · rintro ⟨hnn, hrow, hcol⟩
    refine ⟨fun a => ⟨hnn a, ?_⟩, hrow, hcol⟩
    obtain ⟨a, ha⟩ := a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    rw [mem_thinH_iff] at ha
    rcases ha with hi | hj
    · have hle : y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ ≤
          (d.rowBound i : ℤ) := by
        rw [← hrow i hi]
        exact Finset.single_le_sum (fun j' _ => hnn _) (mem_univ j)
      have hle2 : (d.rowBound i : ℤ) ≤ (d.labelBound : ℤ) := by
        dsimp only [labelBound]
        have : d.rowBound i ≤ ∑ i' : Fin R, d.rowBound i' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      exact hle.trans hle2
    · have hle : y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩ ≤
          (d.colBound j : ℤ) := by
        rw [← hcol j hj]
        exact Finset.single_le_sum (fun i' _ => hnn _) (mem_univ i)
      have hle2 : (d.colBound j : ℤ) ≤ (d.labelBound : ℤ) := by
        dsimp only [labelBound]
        have : d.colBound j ≤ ∑ j' : Fin S, d.colBound j' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
        omega
      exact hle.trans hle2

/-- Eventually every configuration in `thinY` extends to a state in `F_k`. -/
theorem eventually_image_restr_eq_thinY :
    ∀ᶠ k in atTop,
      (Finset.univ.image fun z : d.family.State k => restr (thinH M R N S) z.1) = d.thinY := by
  have hr_ge : ∀ᶠ k in atTop, ∀ i : Fin M, d.labelBound ≤ d.rowSum k (Fin.castLE d.hMR i) :=
    eventually_all.2 fun i => (d.row_div (Fin.castLE d.hMR i) i.2).eventually (eventually_ge_atTop d.labelBound)
  have hc_ge : ∀ᶠ k in atTop, ∀ j : Fin N, d.labelBound ≤ d.colSum k (Fin.castLE d.hNS j) :=
    eventually_all.2 fun j => (d.col_div (Fin.castLE d.hNS j) j.2).eventually (eventually_ge_atTop d.labelBound)
  filter_upwards [hr_ge, hc_ge] with k hkr hkc
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, _, rfl⟩
    rw [d.mem_thinY_iff]
    refine ⟨fun a => z.2.1 a.1, fun i hi => ?_, fun j hj => ?_⟩
    · simpa [restr, d.row_fixed i hi k] using d.state_rowSum_eq k z i
    · simpa [restr, d.col_fixed j hj k] using d.state_colSum_eq k z j
  · intro hy
    rw [d.mem_thinY_iff] at hy
    obtain ⟨hnn, hrow, hcol⟩ := hy
    -- Mass consumed by y from each diverging row i < M and diverging col j < N.
    let u' : Fin M → ℕ := fun i =>
      ∑ j : Fin S, if hj : N ≤ j.1 then
        (y ⟨cellEquiv R S (Fin.castLE d.hMR i, j), (mem_thinH_iff M R N S _ j).2 (Or.inr hj)⟩).toNat
      else 0
    let v' : Fin N → ℕ := fun j =>
      ∑ i : Fin R, if hi : M ≤ i.1 then
        (y ⟨cellEquiv R S (i, Fin.castLE d.hNS j), (mem_thinH_iff M R N S i _).2 (Or.inl hi)⟩).toNat
      else 0
    have hu'_le (i : Fin M) : u' i ≤ d.rowSum k (Fin.castLE d.hMR i) := by
      have h1 : (u' i : ℤ) ≤ (d.labelBound : ℤ) := by
        have h2 : (u' i : ℤ) ≤ ∑ j : Fin S, (d.colBound j : ℤ) := by
          push_cast [u']
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · rw [Int.toNat_of_nonneg (hnn _), ← hcol j hj]
            exact Finset.single_le_sum (fun i' _ => hnn _) (mem_univ _)
          · exact Nat.cast_nonneg _
        dsimp only [labelBound]
        push_cast
        linarith [Finset.sum_nonneg (s := (univ : Finset (Fin R))) (f := fun i' => (d.rowBound i' : ℤ))
          (fun _ _ => Nat.cast_nonneg _)]
      exact (Int.ofNat_le.1 h1).trans (hkr i)
    have hv'_le (j : Fin N) : v' j ≤ d.colSum k (Fin.castLE d.hNS j) := by
      have h1 : (v' j : ℤ) ≤ (d.labelBound : ℤ) := by
        have h2 : (v' j : ℤ) ≤ ∑ i : Fin R, (d.rowBound i : ℤ) := by
          push_cast [v']
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hi
          · rw [Int.toNat_of_nonneg (hnn _), ← hrow i hi]
            exact Finset.single_le_sum (fun j' _ => hnn _) (mem_univ _)
          · exact Nat.cast_nonneg _
        dsimp only [labelBound]
        push_cast
        linarith [Finset.sum_nonneg (s := (univ : Finset (Fin S))) (f := fun j' => (d.colBound j' : ℤ))
          (fun _ _ => Nat.cast_nonneg _)]
      exact (Int.ofNat_le.1 h1).trans (hkc j)
    -- Total residual row sum equals total residual col sum.
    have htot_res : (∑ j : Fin N, (d.colSum k (Fin.castLE d.hNS j) - v' j)) =
        ∑ i : Fin M, (d.rowSum k (Fin.castLE d.hMR i) - u' i) := by
      -- Prove in ℤ by comparing both sides to total - (sum of y on H).
      apply Int.ofNat_inj.1
      rw [Nat.cast_sum, Nat.cast_sum]
      simp_rw [Nat.cast_sub (hv'_le _), Nat.cast_sub (hu'_le _), Finset.sum_sub_distrib]
      have hr_split : (∑ i : Fin R, (d.rowSum k i : ℤ)) =
          (∑ i : Fin M, (d.rowSum k (Fin.castLE d.hMR i) : ℤ)) +
          (∑ i : Fin R, if M ≤ i.1 then (d.rowBound i : ℤ) else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => i.1 < M)]
        congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b _; exact ⟨Fin.castLE d.hMR b, mem_filter.2 ⟨mem_univ _, b.2⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr (by ext i; simp [Finset.mem_univ]) fun i hi => ?_
          rw [d.row_fixed i (by have := (mem_filter.1 hi).2; omega) k]
      have hc_split : (∑ j : Fin S, (d.colSum k j : ℤ)) =
          (∑ j : Fin N, (d.colSum k (Fin.castLE d.hNS j) : ℤ)) +
          (∑ j : Fin S, if N ≤ j.1 then (d.colBound j : ℤ) else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => j.1 < N)]
        congr 1
        · refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b _; exact ⟨Fin.castLE d.hNS b, mem_filter.2 ⟨mem_univ _, b.2⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr (by ext j; simp [Finset.mem_univ]) fun j hj => ?_
          rw [d.col_fixed j (by have := (mem_filter.1 hj).2; omega) k]
      -- Express ∑_{M ≤ i} rowBound i and ∑_{N ≤ j} colBound j in terms of u', v', and corner sum.
      have hcorner_r : (∑ i : Fin R, if M ≤ i.1 then (d.rowBound i : ℤ) else 0) =
          (∑ j : Fin N, (v' j : ℤ)) +
          (∑ i : Fin R, ∑ j : Fin S, if hi : M ≤ i.1 then if hj : N ≤ j.1 then
            y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ else 0 else 0) := by
        have hv_eq : (∑ j : Fin N, (v' j : ℤ)) =
            ∑ i : Fin R, ∑ j : Fin S, if hi : M ≤ i.1 then if j.1 < N then
              y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ else 0 else 0 := by
          simp only [v', Nat.cast_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : M ≤ i.1
          · simp only [hi, ↓reduceDIte]
            symm
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro b _; exact ⟨Fin.castLE d.hNS b, mem_filter.2 ⟨mem_univ _, b.2⟩, Fin.ext rfl⟩
            · intro j _; exact (Int.toNat_of_nonneg (hnn _)).symm
          · simp [hi]
        rw [hv_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : M ≤ i.1
        · simp only [hi, ↓reduceIte, ↓reduceDIte, ← Finset.sum_add_distrib]
          rw [← hrow i hi]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.1 < N
          · have hnj : ¬(N ≤ j.1) := by omega
            simp [hj, hnj]
          · have hnj : N ≤ j.1 := by omega
            simp [hj, hnj]
        · simp [hi]
      have hcorner_c : (∑ j : Fin S, if N ≤ j.1 then (d.colBound j : ℤ) else 0) =
          (∑ i : Fin M, (u' i : ℤ)) +
          (∑ i : Fin R, ∑ j : Fin S, if hi : M ≤ i.1 then if hj : N ≤ j.1 then
            y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ else 0 else 0) := by
        have hu_eq : (∑ i : Fin M, (u' i : ℤ)) =
            ∑ j : Fin S, ∑ i : Fin R, if hj : N ≤ j.1 then if i.1 < M then
              y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩ else 0 else 0 := by
          simp only [u', Nat.cast_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : N ≤ j.1
          · simp only [hj, ↓reduceDIte]
            symm
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro b _; exact ⟨Fin.castLE d.hMR b, mem_filter.2 ⟨mem_univ _, b.2⟩, Fin.ext rfl⟩
            · intro i _; exact (Int.toNat_of_nonneg (hnn _)).symm
          · simp [hj]
        rw [hu_eq, Finset.sum_comm (s := (univ : Finset (Fin R))), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : N ≤ j.1
        · simp only [hj, ↓reduceIte, ↓reduceDIte, ← Finset.sum_add_distrib]
          rw [← hcol j hj]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.1 < M
          · have hni : ¬(M ≤ i.1) := by omega
            simp [hi, hni]
          · have hni : M ≤ i.1 := by omega
            simp [hi, hni]
        · simp [hj]
      have htot_eq : (∑ j : Fin S, (d.colSum k j : ℤ)) = ∑ i : Fin R, (d.rowSum k i : ℤ) := by
        exact_mod_cast d.total_eq k
      linarith
    -- Fill the free M × N block using Rectangles.endpoints!
    have : Nonempty (Fin M) := ⟨⟨0, by have := d.hr; have := d.hrM; omega⟩⟩
    have : Nonempty (Fin N) := ⟨⟨0, by have := d.hs; have := d.hsN; omega⟩⟩
    obtain ⟨t, _⟩ := (Rectangles.endpoints
      (r := fun i : Fin M => d.rowSum k (Fin.castLE d.hMR i) - u' i)
      (c := fun j : Fin N => d.colSum k (Fin.castLE d.hNS j) - v' j)
      rfl htot_res (Classical.arbitrary (Fin M)) (Classical.arbitrary (Fin N))).2.2
    -- Combine t on M × N with y on H.
    let w : Fin (R * S) → ℤ := fun a =>
      if ha : a ∈ thinH M R N S then y ⟨a, ha⟩
      else
        let p := (cellEquiv R S).symm a
        have hp : ¬(M ≤ p.1.1 ∨ N ≤ p.2.1) := by simpa [thinH, p] using ha
        t.1 (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)
    have hw_nn : ∀ a, 0 ≤ w a := fun a => by
      dsimp only [w]
      split_ifs with ha
      · exact hnn _
      · exact t.nonneg _
    have hw_mulVec : d.moveData.A.mulVec w = d.family.rhs k := by
      refine d.mulVec_eq_rhs_of_sums k w (fun i => ?_) (fun j => ?_)
      · by_cases hi : M ≤ i.1
        · have h1 : ∑ j : Fin S, w (cellEquiv R S (i, j)) =
              ∑ j : Fin S, y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inl hi)⟩ :=
            Finset.sum_congr rfl fun j _ => by
              simp [w, (mem_thinH_iff M R N S i j).2 (Or.inl hi)]
          rw [h1, hrow i hi, d.row_fixed i hi k]
        · have hi' : i.1 < M := by omega
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => j.1 < N)]
          have h1 : ∑ j ∈ univ.filter (fun j : Fin S => j.1 < N), w (cellEquiv R S (i, j)) =
              ∑ j : Fin N, t.1 (⟨i.1, hi'⟩, j) := by
            refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro b _; exact ⟨Fin.castLE d.hNS b, mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
            · intro j hj
              have hj' := (mem_filter.1 hj).2
              have hnot : cellEquiv R S (i, j) ∉ thinH M R N S := by
                rw [mem_thinH_iff]; omega
              simp [w, hnot]
          have h2 : ∑ j ∈ univ.filter (fun j : Fin S => ¬(j.1 < N)), w (cellEquiv R S (i, j)) =
              (u' ⟨i.1, hi'⟩ : ℤ) := by
            simp only [u', Nat.cast_sum]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => ¬(j.1 < N))]
            have hz : ∑ j ∈ univ.filter (fun j : Fin S => ¬¬(j.1 < N)),
                (((if hj : N ≤ j.1 then
                  (y ⟨cellEquiv R S (Fin.castLE d.hMR ⟨i.1, hi'⟩, j),
                    (mem_thinH_iff M R N S _ j).2 (Or.inr hj)⟩).toNat else 0) : ℕ) : ℤ) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hj' : ¬(N ≤ j.1) := by have := (mem_filter.1 hj).2; omega
                simp [hj']
            rw [hz, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : N ≤ j.1 := by have := (mem_filter.1 hj).2; omega
            have hmem : cellEquiv R S (i, j) ∈ thinH M R N S := (mem_thinH_iff M R N S i j).2 (Or.inr hj')
            have hi_eq : Fin.castLE d.hMR ⟨i.1, hi'⟩ = i := Fin.ext rfl
            simp only [w, dif_pos hmem, dif_pos hj', hi_eq]
            exact Int.toNat_of_nonneg (hnn _)
          rw [h1, h2, t.row ⟨i.1, hi'⟩, Nat.cast_sub (hu'_le ⟨i.1, hi'⟩)]
          have hi_eq : Fin.castLE d.hMR ⟨i.1, hi'⟩ = i := Fin.ext rfl
          rw [hi_eq]; ring
      · by_cases hj : N ≤ j.1
        · have h1 : ∑ i : Fin R, w (cellEquiv R S (i, j)) =
              ∑ i : Fin R, y ⟨cellEquiv R S (i, j), (mem_thinH_iff M R N S i j).2 (Or.inr hj)⟩ :=
            Finset.sum_congr rfl fun i _ => by
              simp [w, (mem_thinH_iff M R N S i j).2 (Or.inr hj)]
          rw [h1, hcol j hj, d.col_fixed j hj k]
        · have hj' : j.1 < N := by omega
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => i.1 < M)]
          have h1 : ∑ i ∈ univ.filter (fun i : Fin R => i.1 < M), w (cellEquiv R S (i, j)) =
              ∑ i : Fin M, t.1 (i, ⟨j.1, hj'⟩) := by
            refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro b _; exact ⟨Fin.castLE d.hMR b, mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
            · intro i hi
              have hi' := (mem_filter.1 hi).2
              have hnot : cellEquiv R S (i, j) ∉ thinH M R N S := by
                rw [mem_thinH_iff]; omega
              simp [w, hnot]
          have h2 : ∑ i ∈ univ.filter (fun i : Fin R => ¬(i.1 < M)), w (cellEquiv R S (i, j)) =
              (v' ⟨j.1, hj'⟩ : ℤ) := by
            simp only [v', Nat.cast_sum]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => ¬(i.1 < M))]
            have hz : ∑ i ∈ univ.filter (fun i : Fin R => ¬¬(i.1 < M)),
                (((if hi : M ≤ i.1 then
                  (y ⟨cellEquiv R S (i, Fin.castLE d.hNS ⟨j.1, hj'⟩),
                    (mem_thinH_iff M R N S i _).2 (Or.inl hi)⟩).toNat else 0) : ℕ) : ℤ) = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hi' : ¬(M ≤ i.1) := by have := (mem_filter.1 hi).2; omega
                simp [hi']
            rw [hz, add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : M ≤ i.1 := by have := (mem_filter.1 hi).2; omega
            have hmem : cellEquiv R S (i, j) ∈ thinH M R N S := (mem_thinH_iff M R N S i j).2 (Or.inl hi')
            have hj_eq : Fin.castLE d.hNS ⟨j.1, hj'⟩ = j := Fin.ext rfl
            simp only [w, dif_pos hmem, dif_pos hi', hj_eq]
            exact Int.toNat_of_nonneg (hnn _)
          rw [h1, h2, t.col ⟨j.1, hj'⟩, Nat.cast_sub (hv'_le ⟨j.1, hj'⟩)]
          have hj_eq : Fin.castLE d.hNS ⟨j.1, hj'⟩ = j := Fin.ext rfl
          rw [hj_eq]; ring
    refine ⟨⟨w, hw_nn, hw_mulVec⟩, Finset.mem_univ _, ?_⟩
    funext ⟨a, ha⟩
    simp [restr, w, ha]

theorem add_right_strictMono (k₀ : ℕ) : StrictMono (· + k₀) :=
  fun _ _ h => Nat.add_lt_add_right h k₀

/-- The tail index `k₀` beyond which the joint label projection onto `thinH` equals `thinY`. -/
def tailIndex : ℕ :=
  (Filter.eventually_atTop.1 d.eventually_image_restr_eq_thinY).choose

theorem tailIndex_spec (k : ℕ) :
    (Finset.univ.image fun z : d.family.State (k + d.tailIndex) => restr (thinH M R N S) z.1) =
      d.thinY :=
  (Filter.eventually_atTop.1 d.eventually_image_restr_eq_thinY).choose_spec
    (k + d.tailIndex) (Nat.le_add_left d.tailIndex k)

/-- The tail `FiberFamily` starting at `d.tailIndex`. -/
def tailFamily : FiberFamily d.moveData :=
  d.family.subseq (· + d.tailIndex) (add_right_strictMono d.tailIndex)

/-- The concrete `BoundedLabels` on `d.tailFamily` with `H = thinH`, `Y = thinY`, `shift = 0`. -/
def tailBoundedLabels : BoundedLabels d.tailFamily where
  H := thinH M R N S
  bounded := fun a ha => by
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    rw [mem_thinH_iff] at ha
    rcases ha with hi | hj
    · refine ⟨(d.rowBound i : ℤ), fun k => ?_⟩
      rw [FiberFamily.coordMax, Finset.sup'_le_iff]
      intro z _
      simpa [d.row_fixed i hi (k + d.tailIndex)] using d.state_entry_le_row (k + d.tailIndex) z i j
    · refine ⟨(d.colBound j : ℤ), fun k => ?_⟩
      rw [FiberFamily.coordMax, Finset.sup'_le_iff]
      intro z _
      simpa [d.col_fixed j hj (k + d.tailIndex)] using d.state_entry_le_col (k + d.tailIndex) z i j
  diverging := fun a ha => by
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    rw [mem_thinH_iff] at ha
    have ha' : i.1 < M ∧ j.1 < N := by omega
    have hr_div : Tendsto (fun k => d.rowSum (k + d.tailIndex) i) atTop atTop :=
      (d.row_div i ha'.1).comp (add_right_strictMono d.tailIndex).tendsto_atTop
    have hc_div : Tendsto (fun k => d.colSum (k + d.tailIndex) j) atTop atTop :=
      (d.col_div j ha'.2).comp (add_right_strictMono d.tailIndex).tendsto_atTop
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hr_div.eventually (eventually_ge_atTop B.toNat),
      hc_div.eventually (eventually_ge_atTop B.toNat)] with k hkr hkc
    obtain ⟨t, ht⟩ := (Rectangles.endpoints rfl (d.total_eq (k + d.tailIndex)) i j).2.2
    let z : d.tailFamily.State k :=
      (tableFiberEquiv d.hR d.hS (d.rowSum (k + d.tailIndex)) (d.colSum (k + d.tailIndex))).symm t
    have hle : z.1 (cellEquiv R S (i, j)) ≤ d.tailFamily.coordMax k (cellEquiv R S (i, j)) :=
      Finset.le_sup' (fun z : d.tailFamily.State k => z.1 (cellEquiv R S (i, j))) (Finset.mem_univ z)
    have hval : z.1 (cellEquiv R S (i, j)) = ↑(min (d.rowSum (k + d.tailIndex) i) (d.colSum (k + d.tailIndex) j)) := by
      change t.1 ((cellEquiv R S).symm (cellEquiv R S (i, j))) = _
      rw [Equiv.symm_apply_apply]
      exact ht
    rw [hval] at hle
    exact (show B ≤ ↑(min (d.rowSum (k + d.tailIndex) i) (d.colSum (k + d.tailIndex) j)) by omega).trans hle
  Y := d.thinY
  shift := 0
  image_eq := fun k => by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Pi.zero_apply, add_zero, exists_eq_right]
    have hspec := Finset.ext_iff.1 (d.tailIndex_spec k) y
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hspec
    exact hspec

/-- The `ScalingLimit` on `d.tailFamily`, sharing the same `K` and `V` as `d.scalingLimit`. -/
def tailScalingLimit : ScalingLimit d.tailFamily where
  base k := d.baseState (k + d.tailIndex)
  K := d.limitBody
  isCompact := d.isCompact_limitBody
  nontrivial := d.nontrivial_limitBody
  tendsto_hausdorffEDist :=
    d.tendsto_hausdorffEDist_limitBody.comp (add_right_strictMono d.tailIndex).tendsto_atTop

theorem tailScalingLimit_V_eq :
    d.tailScalingLimit.V = blockZeroSubspace r R s S :=
  d.scalingLimit_V_eq

end ThinMarginData
end ReflectedFiber.ThinMargins
