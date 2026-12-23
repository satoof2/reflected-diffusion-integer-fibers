module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Compactness.Compact

/-!
# Eliminating diverging widths, in an abstract form

This file contains the limit argument of the sections "Eliminating diverging widths" and "The
reverse inequality by closed walks" of `paper/cells.tex`, stated for finite subsets `S k` of an
abelian group `G` and a homomorphism `π : G → Q` that keeps the bounded coordinates.

* `energy`: the sum over edge types of the squared corrected increments.
* `LabelSystem`: what is used about the label sets. Every layer of `Y` occurs, only a vanishing
  fraction of the labels loses a given displacement, and the increments along any displacement are
  controlled by those along the moves.
* `LabelSystem.tendsto_layer`: every layer has asymptotically the same number of labels.
* `LabelSystem.upper`, `LabelSystem.lower`: the two inequalities.

## Difference from the paper

The paper proves the lower bound with a finitely supported current on the lifted graph, obtained
from closed walks. Here the averaged increments of nearly optimal potentials converge along an
ultrafilter. The limit is a cocycle (`exists_potential`), hence the sum of a linear functional and
the gradient of a function on `Y`. No rational basis of conserved currents is needed.
-/

@[expose] public section

open Filter Finset Topology

namespace ReflectedFiber.Cell

variable {G Q ι : Type*} [AddCommGroup G] [AddCommGroup Q] [DecidableEq G] [DecidableEq Q]

/-- The sum of `(b_g + χ(a + σ_g) - χ(a))²` over the edge types `(a, g)`, that is over `g ∈ B` and
`a ∈ S` with `a + σ_g ∈ S`. Loops `σ_g = 0` are kept. -/
def energy (B : Finset ι) (σ : ι → G) (S : Finset G) (b : ι → ℝ) (χ : G → ℝ) : ℝ :=
  ∑ g ∈ B, ∑ a ∈ S with a + σ g ∈ S, (b g + χ (a + σ g) - χ a) ^ 2

theorem energy_nonneg (B : Finset ι) (σ : ι → G) (S : Finset G) (b : ι → ℝ) (χ : G → ℝ) :
    0 ≤ energy B σ S b χ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The energy of the increments along one displacement `δ`. -/
def shiftEnergy (S : Finset G) (δ : G) (χ : G → ℝ) : ℝ :=
  ∑ a ∈ S with a + δ ∈ S, (χ (a + δ) - χ a) ^ 2

omit [DecidableEq G] [DecidableEq Q] in
/-- A cocycle on the displacements between points of `Y` is the sum of a linear functional of the
displacement and the gradient of a function on `Y`. -/
theorem exists_potential (π : G →+ Q) (Y : Set Q)
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, ∃ δ, y + π δ = y') (Φ : Q → G → ℝ)
    (hΦ : ∀ y ∈ Y, ∀ δ δ', y + π δ ∈ Y → y + π (δ + δ') ∈ Y →
      Φ y (δ + δ') = Φ y δ + Φ (y + π δ) δ') :
    ∃ (μ : G →+ ℝ) (f : Q → ℝ), ∀ y ∈ Y, ∀ δ, y + π δ ∈ Y →
      Φ y δ = μ δ + f (y + π δ) - f y := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, h₀⟩
  · exact ⟨0, 0, fun _ h => h.elim⟩
  have hker (κ : π.ker) : y₀ + π (κ : G) = y₀ := by rw [π.mem_ker.1 κ.2, add_zero]
  let μ₀ : π.ker →+ ℝ := AddMonoidHom.mk' (fun κ => Φ y₀ κ) fun κ κ' => by
    have := hΦ y₀ h₀ κ κ' (by rwa [hker]) (by simpa [π.mem_ker.1 κ.2, π.mem_ker.1 κ'.2] using h₀)
    rwa [hker] at this
  obtain ⟨μ, hμ⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible ℝ) π.ker.subtype Subtype.val_injective μ₀
  have hμ' (κ : G) (hκ : π κ = 0) : μ κ = Φ y₀ κ :=
    DFunLike.congr_fun hμ (⟨κ, hκ⟩ : π.ker)
  choose! δ₀ hδ₀ using hY y₀ h₀
  refine ⟨μ, fun y => Φ y₀ (δ₀ y) - μ (δ₀ y), fun y hy δ hδ => ?_⟩
  set y' := y + π δ with hy'
  have e1 : y₀ + π (δ₀ y + δ) = y' := by rw [map_add, ← add_assoc, hδ₀ y hy]
  have h1 := hΦ y₀ h₀ (δ₀ y) δ (by rwa [hδ₀ y hy]) (by rwa [e1])
  rw [hδ₀ y hy] at h1
  have hκ : π (δ₀ y' - (δ₀ y + δ)) = 0 := by
    have := (hδ₀ y' hδ).trans e1.symm
    rw [map_sub, add_left_cancel this, sub_self]
  have h2 := hΦ y₀ h₀ (δ₀ y' - (δ₀ y + δ)) (δ₀ y + δ) (by rwa [hκ, add_zero])
    (by rw [sub_add_cancel, hδ₀ y' hδ]; exact hδ)
  rw [hκ, add_zero, sub_add_cancel, ← hμ' _ hκ, map_sub, map_add] at h2
  linarith

/-- Cauchy–Schwarz for a normalized sum of increments over part of the labels. -/
theorem abs_avg_le {S T : Finset G} {δ : G} (hT : ∀ a ∈ T, a ∈ S ∧ a + δ ∈ S) (χ : G → ℝ) {C : ℝ}
    (hC : shiftEnergy S δ χ ≤ C * #S) :
    |(#S : ℝ)⁻¹ * ∑ a ∈ T, (χ (a + δ) - χ a)| ≤ √((#T / #S : ℝ) * C) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h0 : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  refine Real.abs_le_sqrt ?_
  have h1 : (∑ a ∈ T, (χ (a + δ) - χ a)) ^ 2 ≤ #T * (C * #S) :=
    sq_sum_le_card_mul_sum_sq.trans <| mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (fun a ha => mem_filter.2 (hT a ha))
        fun _ _ _ => sq_nonneg _).trans hC) (Nat.cast_nonneg _)
  calc ((#S : ℝ)⁻¹ * ∑ a ∈ T, (χ (a + δ) - χ a)) ^ 2
      = (#S : ℝ)⁻¹ ^ 2 * (∑ a ∈ T, (χ (a + δ) - χ a)) ^ 2 := mul_pow _ _ _
    _ ≤ (#S : ℝ)⁻¹ ^ 2 * (#T * (C * #S)) := by gcongr
    _ = (#T / #S : ℝ) * C := by field_simp

/-- What the classification uses about the label sets `S k`. The point `a ∈ S k` lies in the layer
`π a + c k` of `Y`. -/
structure LabelSystem (π : G →+ Q) (B : Finset ι) (σ : ι → G) (S : ℕ → Finset G) (c : ℕ → Q)
    (Y : Finset Q) : Prop where
  image_eq : ∀ k, (S k).image (fun a => π a + c k) = Y
  /-- A displacement that is possible for the layers is possible for almost all labels. -/
  loss : ∀ δ, ∀ y ∈ Y, y + π δ ∈ Y →
    Tendsto (fun k => (#{a ∈ S k | π a + c k = y ∧ a + δ ∉ S k} / #(S k) : ℝ)) atTop (𝓝 0)
  /-- Increments along `δ` are controlled by the increments along the moves. -/
  local_energy : ∀ δ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ χ : G → ℝ,
    shiftEnergy (S k) δ χ ≤ C * energy B σ (S k) 0 χ

namespace LabelSystem

variable {π : G →+ Q} {B : Finset ι} {σ : ι → G} {S : ℕ → Finset G} {c : ℕ → Q} {Y : Finset Q}

section

variable (h : LabelSystem π B σ S c Y)
include h

theorem mem_Y {k : ℕ} {a : G} (ha : a ∈ S k) : π a + c k ∈ Y :=
  h.image_eq k ▸ mem_image_of_mem _ ha

theorem exists_shift {y y' : Q} (hy : y ∈ Y) (hy' : y' ∈ Y) : ∃ δ, y + π δ = y' := by
  rw [← h.image_eq 0] at hy hy'
  obtain ⟨a, -, rfl⟩ := mem_image.1 hy
  obtain ⟨a', -, rfl⟩ := mem_image.1 hy'
  exact ⟨a' - a, by rw [map_sub]; abel⟩

theorem cast_card_pos (hY : Y.Nonempty) (k : ℕ) : (0 : ℝ) < #(S k) :=
  Nat.cast_pos.2 (Finset.card_pos.2 (image_nonempty.1 (h.image_eq k ▸ hY)))

/-- Two layers have asymptotically the same number of labels. -/
theorem layer_le {y y' : Q} (hy : y ∈ Y) (hy' : y' ∈ Y) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    (#{a ∈ S k | π a + c k = y} / #(S k) : ℝ) ≤ #{a ∈ S k | π a + c k = y'} / #(S k) + ε := by
  obtain ⟨δ, rfl⟩ := h.exists_shift hy hy'
  filter_upwards [(h.loss δ y hy hy').eventually_lt_const hε] with k hk
  have h1 : #{a ∈ S k | π a + c k = y} ≤
      #{a ∈ S k | π a + c k = y + π δ} + #{a ∈ S k | π a + c k = y ∧ a + δ ∉ S k} := by
    rw [← card_filter_add_card_filter_not (s := {a ∈ S k | π a + c k = y}) (fun a => a + δ ∈ S k),
      filter_filter, filter_filter]
    refine Nat.add_le_add_right (card_le_card_of_injOn (· + δ) (fun a ha => ?_)
      (add_left_injective δ).injOn) _
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨ha.2.2, by rw [map_add, ← ha.2.1]; abel⟩
  have h2 : (#{a ∈ S k | π a + c k = y} : ℝ) / #(S k) ≤
      #{a ∈ S k | π a + c k = y + π δ} / #(S k) +
        #{a ∈ S k | π a + c k = y ∧ a + δ ∉ S k} / #(S k) := by
    rw [← add_div]
    gcongr
    exact_mod_cast h1
  linarith

/-- Every layer contains the fraction `1 / |Y|` of the labels in the limit. -/
theorem tendsto_layer {y : Q} (hy : y ∈ Y) :
    Tendsto (fun k => (#{a ∈ S k | π a + c k = y} / #(S k) : ℝ)) atTop (𝓝 (#Y : ℝ)⁻¹) := by
  have hY : (0 : ℝ) < #Y := Nat.cast_pos.2 (Finset.card_pos.2 ⟨y, hy⟩)
  have hsum (k : ℕ) : ∑ y' ∈ Y, (#{a ∈ S k | π a + c k = y'} / #(S k) : ℝ) = 1 := by
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun a ha => h.mem_Y ha,
      div_self (h.cast_card_pos ⟨y, hy⟩ k).ne']
  rw [Metric.tendsto_atTop']
  refine fun ε hε => eventually_atTop.1 ?_ |>.imp fun N hN k hk => hN k hk.le
  have h1 : ∀ᶠ k in atTop, ∀ y' ∈ Y,
      (#{a ∈ S k | π a + c k = y} / #(S k) : ℝ) ≤ #{a ∈ S k | π a + c k = y'} / #(S k) + ε / 2 :=
    (eventually_all_finset Y).2 fun y' hy' => h.layer_le hy hy' (half_pos hε)
  have h2 : ∀ᶠ k in atTop, ∀ y' ∈ Y,
      (#{a ∈ S k | π a + c k = y'} / #(S k) : ℝ) ≤ #{a ∈ S k | π a + c k = y} / #(S k) + ε / 2 :=
    (eventually_all_finset Y).2 fun y' hy' => h.layer_le hy' hy (half_pos hε)
  filter_upwards [h1, h2] with k h1 h2
  have a1 := card_nsmul_le_sum Y _ _ fun y' hy' => sub_le_iff_le_add.2 (h1 y' hy')
  have a2 := sum_le_card_nsmul Y _ _ h2
  rw [hsum, nsmul_eq_mul] at a1 a2
  rw [Real.dist_eq, abs_lt]
  have e : (#Y : ℝ)⁻¹ * #Y = 1 := inv_mul_cancel₀ hY.ne'
  constructor <;> nlinarith

/-- The initial labels of an edge type also have the fraction `1 / |Y|`. -/
theorem tendsto_edge {y : Q} {δ : G} (hy : y ∈ Y) (hδ : y + π δ ∈ Y) :
    Tendsto (fun k => (#{a ∈ S k | π a + c k = y ∧ a + δ ∈ S k} / #(S k) : ℝ)) atTop
      (𝓝 (#Y : ℝ)⁻¹) := by
  have := (h.tendsto_layer hy).sub (h.loss δ y hy hδ)
  rw [sub_zero] at this
  refine this.congr fun k => ?_
  rw [← sub_div, ← card_filter_add_card_filter_not (s := {a ∈ S k | π a + c k = y})
    (fun a => a + δ ∈ S k), filter_filter, filter_filter]
  push_cast
  ring

omit h in
/-- An edge sum, sorted by layers. -/
theorem sum_layers (h : LabelSystem π B σ S c Y) (k : ℕ) (δ : G) (F : G → ℝ) :
    ∑ a ∈ S k with a + δ ∈ S k, F a =
      ∑ y ∈ Y with y + π δ ∈ Y, ∑ a ∈ S k with π a + c k = y ∧ a + δ ∈ S k, F a := by
  rw [← sum_fiberwise_of_maps_to (t := {y ∈ Y | y + π δ ∈ Y}) (g := fun a => π a + c k)]
  · refine sum_congr rfl fun y _ => ?_
    rw [filter_filter]
    exact sum_congr (filter_congr fun a _ => and_comm) fun _ _ => rfl
  · intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨h.mem_Y ha.1, ?_⟩
    have := h.mem_Y ha.2
    rwa [map_add, add_right_comm] at this

/-- **Upper bound.** A linear functional of the label plus a function of the layer is an admissible
potential, and its normalized energy converges to the reduced energy. -/
theorem upper (b : ι → ℝ) (μ : G →+ ℝ) (f : Q → ℝ) :
    Tendsto (fun k => energy B σ (S k) b (fun a => μ a + f (π a + c k)) / #(S k)) atTop
      (𝓝 ((#Y : ℝ)⁻¹ * energy B (π ∘ σ) Y (fun g => b g + μ (σ g)) f)) := by
  have e (k : ℕ) : energy B σ (S k) b (fun a => μ a + f (π a + c k)) / #(S k) =
      ∑ g ∈ B, ∑ y ∈ Y with y + π (σ g) ∈ Y,
        (#{a ∈ S k | π a + c k = y ∧ a + σ g ∈ S k} / #(S k) : ℝ) *
          (b g + μ (σ g) + f (y + π (σ g)) - f y) ^ 2 := by
    rw [energy, sum_div]
    refine sum_congr rfl fun g _ => ?_
    rw [h.sum_layers, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun a ha => ?_, sum_const, nsmul_eq_mul, mul_div_right_comm]
    rw [(mem_filter.1 ha).2.1.symm, map_add, map_add, add_right_comm (π a)]
    ring
  rw [funext e, energy, mul_sum]
  simp only [mul_sum]
  refine tendsto_finsetSum _ fun g _ => tendsto_finsetSum _ fun y hy => ?_
  rw [mem_filter] at hy
  exact (h.tendsto_edge hy.1 hy.2).mul_const _

/-- The averaged increments of potentials of bounded energy converge, along an ultrafilter, to the
sum of a linear functional and a gradient on `Y`. -/
theorem exists_limit (𝓤 : Ultrafilter ℕ) (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop) (χ : ℕ → G → ℝ) {C : ℝ}
    (hC : ∀ᶠ k in 𝓤, energy B σ (S k) 0 (χ k) ≤ C * #(S k)) :
    ∃ (μ : G →+ ℝ) (f : Q → ℝ), ∀ y ∈ Y, ∀ δ, y + π δ ∈ Y →
      Tendsto (fun k => (#(S k) : ℝ)⁻¹ *
        ∑ a ∈ S k with π a + c k = y ∧ a + δ ∈ S k, (χ k (a + δ) - χ k a)) 𝓤
        (𝓝 ((#Y : ℝ)⁻¹ * (μ δ + f (y + π δ) - f y))) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact ⟨0, 0, by simp⟩
  have hY0 : (#Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hY).ne'
  -- the energy along every displacement is bounded
  have hE (δ : G) : ∃ C', ∀ᶠ k in 𝓤, shiftEnergy (S k) δ (χ k) ≤ C' * #(S k) := by
    obtain ⟨C₁, h1, h2⟩ := h.local_energy δ
    refine ⟨C₁ * C, ?_⟩
    filter_upwards [hC, h2.filter_mono h𝓤] with k hk hk'
    exact (hk' _).trans ((mul_le_mul_of_nonneg_left hk h1).trans_eq (mul_assoc _ _ _).symm)
  -- a vanishing fraction of the labels does not contribute to the averages
  have hsmall (δ : G) (T : ℕ → Finset G) (hT : ∀ k, ∀ a ∈ T k, a ∈ S k ∧ a + δ ∈ S k)
      (h0 : Tendsto (fun k => (#(T k) / #(S k) : ℝ)) atTop (𝓝 0)) :
      Tendsto (fun k => (#(S k) : ℝ)⁻¹ * ∑ a ∈ T k, (χ k (a + δ) - χ k a)) 𝓤 (𝓝 0) := by
    obtain ⟨C', hC'⟩ := hE δ
    have h1 : Tendsto (fun k => √((#(T k) / #(S k) : ℝ) * C')) 𝓤 (𝓝 0) := by
      have := ((h0.mono_left h𝓤).mul_const C').sqrt
      rwa [zero_mul, Real.sqrt_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hC'] with k hk
    exact abs_avg_le (hT k) _ hk
  have hlim (y : Q) (δ : G) : ∃ x, Tendsto (fun k => (#(S k) : ℝ)⁻¹ *
      ∑ a ∈ S k with π a + c k = y ∧ a + δ ∈ S k, (χ k (a + δ) - χ k a)) 𝓤 (𝓝 x) := by
    obtain ⟨C', hC'⟩ := hE δ
    have h1 : ∀ᶠ k in 𝓤, (#(S k) : ℝ)⁻¹ *
        ∑ a ∈ S k with π a + c k = y ∧ a + δ ∈ S k, (χ k (a + δ) - χ k a) ∈
          Set.Icc (-√|C'|) √|C'| := by
      filter_upwards [hC'] with k hk
      have hk' := hk.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (Nat.cast_nonneg _))
      refine abs_le.1 ((abs_avg_le (T := {a ∈ S k | π a + c k = y ∧ a + δ ∈ S k})
        (fun a ha => ?_) _ hk').trans (Real.sqrt_le_sqrt ?_))
      · exact ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.2⟩
      · refine mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _))
        exact_mod_cast card_filter_le _ _
    obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝓤.map _) (le_principal_iff.2 h1)
    exact ⟨x, hx⟩
  choose Φ hΦ using hlim
  obtain ⟨μ, f, hμf⟩ := exists_potential π (Y : Set Q)
    (fun y hy y' hy' => h.exists_shift hy hy') (fun y δ => #Y * Φ y δ) (by
      intro y hy δ δ' hδ hδ'
      rw [← mul_add]
      congr 1
      let T₁ (k : ℕ) := {a ∈ S k | (π a + c k = y ∧ a + (δ + δ') ∈ S k) ∧ a + δ ∉ S k}
      let T₂ (k : ℕ) := {a ∈ S k | (π a + c k = y ∧ a + δ ∈ S k) ∧ a + (δ + δ') ∉ S k}
      let T₃ (k : ℕ) := {a ∈ S k | (π a + c k = y + π δ ∧ a + δ' ∈ S k) ∧ a + -δ ∉ S k}
      have mono {k : ℕ} {p q : G → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ a, p a → q a) :
          (#{a ∈ S k | p a} / #(S k) : ℝ) ≤ #{a ∈ S k | q a} / #(S k) := by
        gcongr with a _
        exact hpq a
      have t1 := hsmall (δ + δ') T₁ (fun k a ha => by simp only [T₁, mem_filter] at ha; tauto)
        (squeeze_zero (fun _ => by positivity) (fun k => mono fun a ha => ⟨ha.1.1, ha.2⟩)
          (h.loss δ y hy hδ))
      have t2 := hsmall δ T₂ (fun k a ha => by simp only [T₂, mem_filter] at ha; tauto)
        (squeeze_zero (fun _ => by positivity) (fun k => mono fun a ha => ⟨ha.1.1, ha.2⟩)
          (h.loss (δ + δ') y hy hδ'))
      have t3 := hsmall δ' T₃ (fun k a ha => by simp only [T₃, mem_filter] at ha; tauto)
        (squeeze_zero (fun _ => by positivity) (fun k => mono fun a ha => ⟨ha.1.1, ha.2⟩)
          (h.loss (-δ) (y + π δ) hδ (by simpa using hy)))
      have key (k : ℕ) :
          (#(S k) : ℝ)⁻¹ * ∑ a ∈ S k with π a + c k = y ∧ a + (δ + δ') ∈ S k,
              (χ k (a + (δ + δ')) - χ k a) -
            (#(S k) : ℝ)⁻¹ * ∑ a ∈ T₁ k, (χ k (a + (δ + δ')) - χ k a) =
          ((#(S k) : ℝ)⁻¹ * ∑ a ∈ S k with π a + c k = y ∧ a + δ ∈ S k, (χ k (a + δ) - χ k a) -
            (#(S k) : ℝ)⁻¹ * ∑ a ∈ T₂ k, (χ k (a + δ) - χ k a)) +
          ((#(S k) : ℝ)⁻¹ * ∑ a ∈ S k with π a + c k = y + π δ ∧ a + δ' ∈ S k,
              (χ k (a + δ') - χ k a) -
            (#(S k) : ℝ)⁻¹ * ∑ a ∈ T₃ k, (χ k (a + δ') - χ k a)) := by
        rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_add]
        congr 1
        have split (p q : G → Prop) [DecidablePred p] [DecidablePred q] (F : G → ℝ) :
            ∑ a ∈ S k with p a, F a - ∑ a ∈ S k with p a ∧ ¬ q a, F a =
              ∑ a ∈ S k with p a ∧ q a, F a := by
          rw [← sum_filter_add_sum_filter_not {a ∈ S k | p a} q, filter_filter, filter_filter,
            add_sub_cancel_right]
        rw [split, split, split]
        have e3 : ∑ a ∈ S k with (π a + c k = y + π δ ∧ a + δ' ∈ S k) ∧ a + -δ ∈ S k,
            (χ k (a + δ') - χ k a) =
            ∑ a ∈ S k with (π a + c k = y ∧ a + δ ∈ S k) ∧ a + (δ + δ') ∈ S k,
              (χ k (a + (δ + δ')) - χ k (a + δ)) := by
          refine sum_nbij' (· + -δ) (· + δ) ?_ ?_ ?_ ?_ ?_
          · intro a ha
            simp only [mem_filter] at ha ⊢
            obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := ha
            refine ⟨h4, ⟨?_, by rwa [neg_add_cancel_right]⟩, ?_⟩
            · rw [map_add, map_neg, add_right_comm, h2, add_neg_cancel_right]
            · rwa [← add_assoc, neg_add_cancel_right]
          · intro a ha
            simp only [mem_filter] at ha ⊢
            obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := ha
            refine ⟨h3, ⟨?_, by rwa [add_assoc]⟩, by rwa [add_neg_cancel_right]⟩
            rw [map_add, add_right_comm, h2]
          · intro a _; exact neg_add_cancel_right a δ
          · intro a _; exact add_neg_cancel_right a δ
          · intro a _
            rw [← add_assoc, neg_add_cancel_right]
        have e1 : {a ∈ S k | (π a + c k = y ∧ a + (δ + δ') ∈ S k) ∧ a + δ ∈ S k} =
            {a ∈ S k | (π a + c k = y ∧ a + δ ∈ S k) ∧ a + (δ + δ') ∈ S k} :=
          filter_congr fun a _ => and_right_comm
        rw [e3, e1, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      have l1 := (hΦ y (δ + δ')).sub t1
      have l2 := ((hΦ y δ).sub t2).add ((hΦ (y + π δ) δ').sub t3)
      simp only [sub_zero] at l1 l2
      exact tendsto_nhds_unique l1 (l2.congr fun k => (key k).symm))
  refine ⟨μ, f, fun y hy δ hδ => ?_⟩
  rw [← hμf y hy δ hδ, inv_mul_cancel_left₀ hY0]
  exact hΦ y δ

/-- **Lower bound**, uniformly over all potentials on the labels. -/
theorem lower (b : ι → ℝ) {m : ℝ}
    (hm : ∀ (μ : G →+ ℝ) (f : Q → ℝ),
      m ≤ (#Y : ℝ)⁻¹ * energy B (π ∘ σ) Y (fun g => b g + μ (σ g)) f)
    (hY : Y.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ χ : G → ℝ, m - ε ≤ energy B σ (S k) b χ / #(S k) := by
  by_contra hcon
  rw [not_eventually] at hcon
  simp only [not_forall, not_le] at hcon
  have : NeBot (atTop ⊓ 𝓟 {k | ∃ χ : G → ℝ, energy B σ (S k) b χ / #(S k) < m - ε}) :=
    frequently_mem_iff_neBot.1 hcon
  obtain ⟨𝓤, h𝓤⟩ := Ultrafilter.exists_le
    (atTop ⊓ 𝓟 {k | ∃ χ : G → ℝ, energy B σ (S k) b χ / #(S k) < m - ε})
  have hT : (𝓤 : Filter ℕ) ≤ atTop := h𝓤.trans inf_le_left
  have hP : ∀ᶠ k in 𝓤, ∃ χ : G → ℝ, energy B σ (S k) b χ / #(S k) < m - ε :=
    le_principal_iff.1 (h𝓤.trans inf_le_right)
  choose! χ hχ using fun k (hk : ∃ χ : G → ℝ, energy B σ (S k) b χ / #(S k) < m - ε) => hk
  replace hχ : ∀ᶠ k in 𝓤, energy B σ (S k) b (χ k) / #(S k) < m - ε := hP.mono hχ
  -- the potentials have bounded energy
  have hbd : ∀ᶠ k in 𝓤, energy B σ (S k) 0 (χ k) ≤
      (2 * (m - ε) + 2 * ∑ g ∈ B, b g ^ 2) * #(S k) := by
    filter_upwards [hχ] with k hk
    rw [div_lt_iff₀ (h.cast_card_pos hY k)] at hk
    have h1 : energy B σ (S k) 0 (χ k) ≤
        2 * energy B σ (S k) b (χ k) + ∑ g ∈ B, 2 * (#(S k) * b g ^ 2) := by
      rw [energy, energy, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      have h2 : ∑ a ∈ S k with a + σ g ∈ S k, b g ^ 2 ≤ #(S k) * b g ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact filter_subset _ _
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h2 zero_le_two) _)
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun a _ => ?_
      simp only [Pi.zero_apply, zero_add]
      nlinarith [sq_nonneg (2 * b g + (χ k (a + σ g) - χ k a))]
    rw [← mul_sum, ← mul_sum] at h1
    linarith
  obtain ⟨μ, f, hμf⟩ := h.exists_limit 𝓤 hT χ hbd
  -- complete the square with the limiting residual
  let r (g : ι) (y : Q) : ℝ := b g + μ (σ g) + f (y + π (σ g)) - f y
  have hlow (k : ℕ) : ∑ g ∈ B, ∑ y ∈ Y with y + π (σ g) ∈ Y,
      ((2 * r g y * b g - r g y ^ 2) *
          (#{a ∈ S k | π a + c k = y ∧ a + σ g ∈ S k} / #(S k) : ℝ) +
        2 * r g y * ((#(S k) : ℝ)⁻¹ * ∑ a ∈ S k with π a + c k = y ∧ a + σ g ∈ S k,
          (χ k (a + σ g) - χ k a))) ≤ energy B σ (S k) b (χ k) / #(S k) := by
    rw [energy, sum_div]
    refine sum_le_sum fun g _ => ?_
    rw [h.sum_layers, sum_div]
    refine sum_le_sum fun y _ => ?_
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_left_comm, mul_left_comm (2 * r g y), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    rw [mul_comm _ (_ : ℝ), ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    nlinarith [sq_nonneg (b g + χ k (a + σ g) - χ k a - r g y)]
  have hlim : Tendsto (fun k => ∑ g ∈ B, ∑ y ∈ Y with y + π (σ g) ∈ Y,
      ((2 * r g y * b g - r g y ^ 2) *
          (#{a ∈ S k | π a + c k = y ∧ a + σ g ∈ S k} / #(S k) : ℝ) +
        2 * r g y * ((#(S k) : ℝ)⁻¹ * ∑ a ∈ S k with π a + c k = y ∧ a + σ g ∈ S k,
          (χ k (a + σ g) - χ k a)))) 𝓤
      (𝓝 ((#Y : ℝ)⁻¹ * energy B (π ∘ σ) Y (fun g => b g + μ (σ g)) f)) := by
    rw [energy, mul_sum]
    refine tendsto_finsetSum _ fun g _ => ?_
    rw [mul_sum]
    refine tendsto_finsetSum _ fun y hy => ?_
    replace hy : y ∈ Y ∧ y + π (σ g) ∈ Y := mem_filter.1 hy
    have l := (((h.tendsto_edge hy.1 hy.2).mono_left hT).const_mul
      (2 * r g y * b g - r g y ^ 2)).add ((hμf y hy.1 _ hy.2).const_mul (2 * r g y))
    convert l using 2
    simp only [r, Function.comp_apply]
    ring
  have h1 : (#Y : ℝ)⁻¹ * energy B (π ∘ σ) Y (fun g => b g + μ (σ g)) f ≤ m - ε :=
    le_of_tendsto hlim (hχ.mono fun k hk => (hlow k).trans hk.le)
  have h2 := hm μ f
  linarith

end

end LabelSystem

end ReflectedFiber.Cell
