module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Smooth faces and the generator on smooth functions

* `divergence`, `generator C f = div (C ∇ f)`: classical derivatives. No factor `1 / 2` occurs.
* `IsSmoothFace K x₀ n`: near `x₀` the body is the half-space `{y | 0 ≤ ⟪n, y - x₀⟫}`. The unit
  vector `n` points **into** the body and is unique (`IsSmoothFace.normal_unique`).
* `faceNhd K x₀ n`: the open set of points near which `K` is that half-space.
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Reflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Divergence and the generator on smooth functions -/

/-- The divergence of a vector field, the trace of its derivative. -/
noncomputable def divergence (W : V → V) (x : V) : ℝ :=
  LinearMap.trace ℝ V (fderiv ℝ W x : V →ₗ[ℝ] V)

/-- `div (C ∇ f)`, computed with classical derivatives. -/
noncomputable def generator (C : V →L[ℝ] V) (f : V → ℝ) : V → ℝ :=
  divergence fun y => C (∇ f y)

theorem divergence_eq_sum (W : V → V) (x : V) :
    divergence W x = ∑ i, ⟪stdOrthonormalBasis ℝ V i,
      fderiv ℝ W x (stdOrthonormalBasis ℝ V i)⟫ :=
  LinearMap.trace_eq_sum_inner _ _

omit [FiniteDimensional ℝ V] in
theorem divergence_congr {W W' : V → V} {x : V} (h : W =ᶠ[𝓝 x] W') :
    divergence W x = divergence W' x := by
  rw [divergence, divergence, h.fderiv_eq]

theorem divergence_sub {W W' : V → V} {x : V} (h : DifferentiableAt ℝ W x)
    (h' : DifferentiableAt ℝ W' x) :
    divergence (fun y => W y - W' y) x = divergence W x - divergence W' x := by
  simp only [divergence_eq_sum]
  rw [fderiv_fun_sub h h']
  simp [inner_sub_right]

/-- `div (f W) = f div W + ⟪∇ f, W⟫`. -/
theorem divergence_smul {f : V → ℝ} {W : V → V} {x : V} (hf : DifferentiableAt ℝ f x)
    (hW : DifferentiableAt ℝ W x) :
    divergence (fun y => f y • W y) x = f x * divergence W x + fderiv ℝ f x (W x) := by
  have e : fderiv ℝ f x (W x) = ∑ i, ⟪stdOrthonormalBasis ℝ V i, W x⟫ *
      fderiv ℝ f x (stdOrthonormalBasis ℝ V i) := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' (W x)]
    simp
  rw [divergence_eq_sum, divergence_eq_sum, fderiv_fun_smul hf hW, e, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [inner_add_right, inner_smul_right, mul_comm]

theorem continuous_divergence {W : V → V} (h : ContDiff ℝ 1 W) : Continuous (divergence W) := by
  have := h.continuous_fderiv one_ne_zero
  rw [funext (divergence_eq_sum W)]
  fun_prop

omit [FiniteDimensional ℝ V] in
theorem divergence_eq_zero {W : V → V} {x : V} (hx : x ∉ tsupport W) : divergence W x = 0 := by
  rw [divergence, image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)]
  simp

theorem contDiff_gradient {f : V → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (∇ f) :=
  (toDual ℝ V).symm.contDiff.comp (hf.fderiv_right (m := ∞) (by simp))

theorem contDiff_flux {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (C : V →L[ℝ] V) :
    ContDiff ℝ ∞ fun y => C (∇ f y) := C.contDiff.comp (contDiff_gradient hf)

theorem continuous_generator {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (C : V →L[ℝ] V) :
    Continuous (generator C f) := continuous_divergence ((contDiff_flux hf C).of_le (by simp))

theorem tsupport_flux_subset (f : V → ℝ) (C : V →L[ℝ] V) :
    tsupport (fun y => C (∇ f y)) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra h
  refine hx ?_
  have : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')
  simp [gradient, this]

theorem generator_congr {f g : V → ℝ} {x : V} (h : f =ᶠ[𝓝 x] g) (C : V →L[ℝ] V) :
    generator C f x = generator C g x := by
  refine divergence_congr ?_
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [gradient, gradient, hy.fderiv_eq]

/-- The conormal derivative is the derivative in the direction `C n`. -/
theorem inner_flux {C : V →L[ℝ] V} (hC : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) (f : V → ℝ) (x n : V) :
    ⟪n, C (∇ f x)⟫ = fderiv ℝ f x (C n) := by
  rw [real_inner_comm, hC]
  exact toDual_symm_apply

/-! ### Smooth faces -/

/-- `x₀` lies on a smooth face of `K` with inward unit normal `n`: near `x₀` the body `K` is the
half-space `{y | 0 ≤ ⟪n, y - x₀⟫}`. Points in the intersection of two faces are excluded. -/
structure IsSmoothFace (K : Set V) (x₀ n : V) : Prop where
  norm_eq_one : ‖n‖ = 1
  eventually_mem_iff : ∀ᶠ y in 𝓝 x₀, y ∈ K ↔ 0 ≤ ⟪n, y - x₀⟫

/-- The open set of points near which `K` agrees with the half-space `{y | 0 ≤ ⟪n, y - x₀⟫}`. -/
def faceNhd (K : Set V) (x₀ n : V) : Set V := interior {y | y ∈ K ↔ 0 ≤ ⟪n, y - x₀⟫}

omit [FiniteDimensional ℝ V] in
theorem isOpen_faceNhd (K : Set V) (x₀ n : V) : IsOpen (faceNhd K x₀ n) := isOpen_interior

omit [FiniteDimensional ℝ V] in
theorem mem_iff_of_mem_faceNhd {K : Set V} {x₀ n y : V} (h : y ∈ faceNhd K x₀ n) :
    y ∈ K ↔ 0 ≤ ⟪n, y - x₀⟫ := interior_subset (s := {y | y ∈ K ↔ 0 ≤ ⟪n, y - x₀⟫}) h

namespace IsSmoothFace

variable {K : Set V} {x₀ n : V} (h : IsSmoothFace K x₀ n)
include h

omit [FiniteDimensional ℝ V] in
theorem mem_faceNhd : x₀ ∈ faceNhd K x₀ n := mem_interior_iff_mem_nhds.2 h.eventually_mem_iff

omit [FiniteDimensional ℝ V] in
theorem mem : x₀ ∈ K := h.eventually_mem_iff.self_of_nhds.2 (by simp)

omit [FiniteDimensional ℝ V] in
theorem inner_self : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_eq_one, one_pow]

omit [FiniteDimensional ℝ V] in
/-- `n` points inwards: small multiples of a vector `w` with `0 < ⟪n, w⟫` lead into the interior,
and the opposite ones leave `K`. -/
theorem eventually_add_smul {w : V} (hw : 0 < ⟪n, w⟫) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x₀ + s • w ∈ interior K ∧ x₀ - s • w ∉ K := by
  have h1 : Tendsto (fun s : ℝ => x₀ + s • w) (𝓝[>] 0) (𝓝 x₀) := by
    have : Continuous fun s : ℝ => x₀ + s • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => x₀ - s • w) (𝓝[>] 0) (𝓝 x₀) := by
    have : Continuous fun s : ℝ => x₀ - s • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually h.eventually_mem_iff.eventually_nhds,
    h2.eventually h.eventually_mem_iff, self_mem_nhdsWithin] with s hs hs' hs0
  have hs0 : 0 < s := hs0
  constructor
  · have hpos : ∀ᶠ y in 𝓝 (x₀ + s • w), 0 < ⟪n, y - x₀⟫ := by
      have hc : Continuous fun y => ⟪n, y - x₀⟫ := by fun_prop
      refine hc.continuousAt.eventually (lt_mem_nhds ?_)
      simpa [inner_smul_right] using mul_pos hs0 hw
    exact mem_interior_iff_mem_nhds.2 ((hs.and hpos).mono fun y hy => hy.1.2 hy.2.le)
  · rw [hs']
    simpa [inner_smul_right] using mul_pos hs0 hw

omit [FiniteDimensional ℝ V] in
/-- The inward unit normal is determined by the body and the point. -/
theorem normal_unique {n' : V} (h' : IsSmoothFace K x₀ n') : n = n' := by
  have key : ∀ {a b : V}, IsSmoothFace K x₀ a → IsSmoothFace K x₀ b → ⟪a, b⟫ = 1 := by
    intro a b ha hb
    -- if `⟪a, w⟫ > 0` then `⟪b, w⟫ ≥ 0`
    have h1 (w : V) (hw : 0 < ⟪a, w⟫) : 0 ≤ ⟪b, w⟫ := by
      by_contra! hb'
      obtain ⟨s, h2, h3⟩ := ((ha.eventually_add_smul hw).and
        (hb.eventually_add_smul (w := -w) (by simpa using hb'))).exists
      exact h3.2 (by simpa using interior_subset h2.1)
    -- hence `b` is orthogonal to `a^⊥`
    let w := b - ⟪a, b⟫ • a
    have ha0 : ⟪a, w⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, ha.inner_self, mul_one, sub_self]
    have hbw : ⟪b, w⟫ = ‖w‖ ^ 2 := by
      have : b = w + ⟪a, b⟫ • a := by simp [w]
      conv_lhs => rw [this]
      rw [inner_add_left, real_inner_smul_left, ha0, real_inner_self_eq_norm_sq]
      ring
    have h2 (s : ℝ) (hs : 0 < s) : ‖w‖ ^ 2 ≤ s * ⟪b, a⟫ := by
      have := h1 (s • a - w) (by
        rwa [inner_sub_right, inner_smul_right, ha0, ha.inner_self, mul_one, sub_zero])
      rw [inner_sub_right, inner_smul_right, hbw] at this
      linarith
    have hw0 : ‖w‖ ^ 2 ≤ 0 := by
      have hc : Tendsto (fun s : ℝ => s * ⟪b, a⟫) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun s : ℝ => s * ⟪b, a⟫ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono h2)
    have hw : w = 0 := by simpa using le_antisymm hw0 (sq_nonneg _)
    have hb1 : b = ⟪a, b⟫ • a := sub_eq_zero.1 hw
    have hsq : ⟪a, b⟫ ^ 2 = 1 := by
      have := hb.inner_self
      rw [hb1, real_inner_smul_left, inner_smul_right, ha.inner_self] at this
      linarith
    have h0 : 0 ≤ ⟪a, b⟫ := by
      rw [real_inner_comm]; exact h1 a (by rw [ha.inner_self]; exact one_pos)
    nlinarith
  exact (inner_eq_one_iff_of_norm_eq_one h.norm_eq_one h'.norm_eq_one).1 (key h h')

omit [FiniteDimensional ℝ V] in
/-- A convex body lies on the inner side of its smooth faces. -/
theorem nonneg_of_mem (hc : Convex ℝ K) {y : V} (hy : y ∈ K) : 0 ≤ ⟪n, y - x₀⟫ := by
  by_contra! hlt
  obtain ⟨s, h1, h2, h3⟩ := ((h.eventually_add_smul (w := x₀ - y) (by
    rw [← neg_sub, inner_neg_right]; linarith)).and (Ioo_mem_nhdsGT one_pos)).exists
  refine h1.2 ?_
  have : x₀ - s • (x₀ - y) = (1 - s) • x₀ + s • y := by module
  rw [this]
  exact hc h.mem hy (by linarith) h2.le (by ring)

end IsSmoothFace

end ReflectedFiber.Reflection
