module

public import ReflectedFiber.Contracts
import ReflectedFiber.Columns
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.UniformSpace.Closeds
import Mathlib.Topology.Sequences

/-!
# Change of scale and compactness for the fibers

"Which scale should be used?" in `paper/consequences.tex`, for the fibers.

* `tendsto_hausdorffEDist_smul`: if `r k / L → a > 0` for real numbers `r k`, the fibers divided by
  `r k` with the same base points converge to `a⁻¹ K`.
* `rescaled`, `scaleChange`: the resulting `ScalingLimit` for a natural number scale. Its span is
  unchanged.
* `exists_scalingLimit`: when the scale is the largest coordinate range, every choice of base points
  has a subsequence along which the scaled fibers converge, to a body of diameter at least one.
* `maxRange`: this scale exists for every family with diverging range.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal Pointwise

namespace ReflectedFiber.Scaling

open Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-! ### An asymptotically proportional scale -/

section Change

variable (S : ScalingLimit F)

/-- Dividing by real numbers `r k` with `r k / L → a` instead of `L` gives the limit `a⁻¹ K`. -/
theorem tendsto_hausdorffEDist_smul {r : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun k => r k / F.scale k) atTop (𝓝 a)) :
    Tendsto (fun k => hausdorffEDist
      (range fun z : F.State k => (r k)⁻¹ • (toE z.1 - toE (S.base k).1)) (a⁻¹ • S.K))
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := S.isCompact.isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 S.zero_mem_K)
  -- the ratio of the two normalizations
  have hr : Tendsto (fun k => (F.scale k : ℝ) / r k) atTop (𝓝 a⁻¹) :=
    (h.inv₀ ha.ne').congr fun k => inv_div _ _
  have hs (k : ℕ) (z : F.State k) : (r k)⁻¹ • (toE z.1 - toE (S.base k).1) =
      ((F.scale k : ℝ) / r k) • S.scaled k z := by
    rw [ScalingLimit.scaled, smul_smul, div_mul_eq_mul_div,
      mul_inv_cancel₀ (F.scale_cast_pos k).ne', one_div]
  -- one estimate for both directions
  have key {c η : ℝ} {x y : E n} (hy : y ∈ S.K) (hxy : dist x y ≤ η) (hc : |c - a⁻¹| ≤ η)
      (hη : η ≤ 1) : dist (c • x) (a⁻¹ • y) ≤ (a⁻¹ + 1 + B) * η := by
    have h0 : 0 ≤ η := dist_nonneg.trans hxy
    have ha' : 0 < a⁻¹ := inv_pos.2 ha
    have hc' : |c| ≤ a⁻¹ + 1 := by
      have := abs_sub_abs_le_abs_sub c a⁻¹
      rw [abs_of_pos ha'] at this
      linarith
    have e : c • x - a⁻¹ • y = c • (x - y) + (c - a⁻¹) • y := by module
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← dist_eq_norm]
    calc |c| * dist x y + |c - a⁻¹| * ‖y‖ ≤ (a⁻¹ + 1) * η + η * B := by
          gcongr
          exact hB y hy
      _ = _ := by ring
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | h'
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h', ENNReal.ofReal_toReal_le⟩
  have hM : 0 < a⁻¹ + 1 + B := by positivity
  set η := min 1 (δ / (a⁻¹ + 1 + B)) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hδ hM)
  have hηδ : (a⁻¹ + 1 + B) * η ≤ δ := by
    calc (a⁻¹ + 1 + B) * η ≤ (a⁻¹ + 1 + B) * (δ / (a⁻¹ + 1 + B)) := by
          gcongr
          exact min_le_right _ _
      _ = δ := mul_div_cancel₀ _ hM.ne'
  filter_upwards [S.eventually_dist_scaled_X_lt hη0, Columns.eventually_exists_scaled_near S hη0,
    Metric.tendsto_nhds.1 hr η hη0] with k h1 h2 h3
  rw [Real.dist_eq] at h3
  refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal δ) ?_ ?_).trans hδε
  · rintro _ ⟨z, rfl⟩
    refine ⟨a⁻¹ • S.X k z, smul_mem_smul_set (S.X_mem_K k z), ?_⟩
    simp only [hs]
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((key (S.X_mem_K k z) (h1 z).le h3.le (min_le_left _ _)).trans hηδ)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := h2 y hy
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    simp only [hs]
    rw [edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal ((key hy hz.le h3.le (min_le_left _ _)).trans hηδ)

/-- The scaling limit of the same fibers with the same base points in the scale `s`. -/
noncomputable def rescaled (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop) {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun k => (s k : ℝ) / F.scale k) atTop (𝓝 a)) :
    ScalingLimit (rescale F s hs ht) where
  base := S.base
  K := a⁻¹ • S.K
  isCompact := S.isCompact.smul a⁻¹
  nontrivial := S.nontrivial.image (smul_right_injective _ (inv_ne_zero ha.ne'))
  tendsto_hausdorffEDist := tendsto_hausdorffEDist_smul S ha h

/-- The span does not change. -/
theorem rescaled_V (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop) {a : ℝ}
    (ha : 0 < a) (h : Tendsto (fun k => (s k : ℝ) / F.scale k) atTop (𝓝 a)) :
    (rescaled S s hs ht ha h).V = S.V :=
  Submodule.span_smul_eq_of_isUnit S.K a⁻¹ (inv_ne_zero ha.ne').isUnit

/-- **Change of scale for the fibers**: an asymptotically proportional scale may be used with the
same base points. The body is divided by `a` and its span does not change. -/
theorem scaleChange : ScaleChange S := fun s hs ht _ ha h =>
  ⟨rescaled S s hs ht ha h, fun _ => rfl, rfl, rescaled_V S s hs ht ha h⟩

/-- The labels of Theorem A do not involve the scale. -/
def rescaleLabels (Λ : BoundedLabels F) (s : ℕ → ℕ) (hs : ∀ k, 0 < s k)
    (ht : Tendsto s atTop atTop) : BoundedLabels (rescale F s hs ht) where
  H := Λ.H
  bounded := Λ.bounded
  diverging := Λ.diverging
  Y := Λ.Y
  shift := Λ.shift
  image_eq := Λ.image_eq

end Change

/-! ### The largest coordinate range -/

section Range

variable (F) in
/-- The scale is the largest range of a coordinate over the fiber, as in
`Contract.AccumulationValues`. -/
def IsMaxRange : Prop :=
  ∀ k, (∀ i, ∀ z w : F.State k, z.1 i - w.1 i ≤ F.scale k) ∧
    ∃ i, ∃ z w : F.State k, z.1 i - w.1 i = F.scale k

theorem IsMaxRange.subseq (h : IsMaxRange F) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    IsMaxRange (F.subseq φ hφ) := fun k => h (φ k)

/-- A sequence of nonempty subsets of a compact set has a subsequence converging in Hausdorff
distance to a nonempty compact set. -/
theorem exists_subseq_hausdorff {α : Type*} [MetricSpace α] [SecondCountableTopology α]
    {B : Set α} (hB : IsCompact B)
    (A : ℕ → Set α) (hA : ∀ k, A k ⊆ B) (hc : ∀ k, IsCompact (A k)) (hne : ∀ k, (A k).Nonempty) :
    ∃ (φ : ℕ → ℕ) (K : Set α), StrictMono φ ∧ IsCompact K ∧ K.Nonempty ∧
      Tendsto (fun k => hausdorffEDist (A (φ k)) K) atTop (𝓝 0) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let T (k : ℕ) : TopologicalSpace.NonemptyCompacts B :=
    ⟨⟨Subtype.val ⁻¹' A k, Topology.IsInducing.subtypeVal.isCompact_preimage' (hc k)
      (by rw [Subtype.range_coe]; exact hA k)⟩, by
      obtain ⟨x, hx⟩ := hne k
      exact ⟨⟨x, hA k hx⟩, hx⟩⟩
  obtain ⟨K, φ, hφ, h⟩ := CompactSpace.tendsto_subseq T
  refine ⟨φ, Subtype.val '' (K : Set B), hφ, K.isCompact.image continuous_subtype_val,
    K.nonempty.image _, ?_⟩
  have e (k : ℕ) : A (φ k) = Subtype.val '' (T (φ k) : Set B) := by
    change _ = Subtype.val '' (Subtype.val ⁻¹' A (φ k))
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (hA _)]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [Uniform.tendsto_nhds_left.1 h (uniformity_basis_edist_le
    |>.uniformity_nonemptyCompacts.mem_of_mem hε)] with k hk
  have hk' : ((T (φ k) : Set B), (K : Set B)) ∈
      hausdorffEntourage {p : B × B | edist p.1 p.2 ≤ ε} := hk
  rw [mem_hausdorffEntourage] at hk'
  rw [e, hausdorffEDist_image isometry_subtype_coe]
  refine hausdorffEDist_le_of_mem_edist (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨y, hy, hxy⟩ := hk'.1 hx
    exact ⟨y, hy, hxy⟩
  · obtain ⟨x, hx, hxy⟩ := hk'.2 hy
    exact ⟨x, hx, (edist_comm y x).trans_le hxy⟩

/-- **Compactness in the scale of the largest coordinate range.** For every choice of feasible base
points the scaled fibers converge along a subsequence. The limit has diameter at least one. -/
theorem exists_scalingLimit (h : IsMaxRange F) (base : ∀ k, F.State k) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (S : ScalingLimit (F.subseq φ hφ)),
      (∀ k, S.base k = base (φ k)) ∧ 1 ≤ Metric.diam S.K := by
  let f (k : ℕ) (z : F.State k) : E n := (F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)
  have hf (k : ℕ) (z : F.State k) (i : Fin n) :
      f k z i = ((z.1 i : ℝ) - (base k).1 i) / F.scale k := by
    simp [f, div_eq_inv_mul]
  -- the scaled fibers lie in a fixed ball
  have hbound (k : ℕ) : range (f k) ⊆ closedBall 0 (√n) := by
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖f k z i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (z.1 i : ℝ) - (base k).1 i ≤ F.scale k := by exact_mod_cast (h k).1 i z (base k)
          have h2 : ((base k).1 i : ℝ) - z.1 i ≤ F.scale k := by exact_mod_cast (h k).1 i (base k) z
          rw [hf, Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs, abs_div, Nat.abs_cast,
            div_le_one (F.scale_cast_pos k), abs_le]
          constructor <;> linarith
      _ = n := by simp
  obtain ⟨φ, K, hφ, hK, hne, hlim⟩ := exists_subseq_hausdorff (isCompact_closedBall (0 : E n) (√n))
    (fun k => range (f k)) hbound (fun k => (finite_range _).isCompact)
    fun k => ⟨_, mem_range_self (base k)⟩
  -- the limit has two points at distance almost one
  have hdiam (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ K, ∃ y ∈ K, 1 - ε < dist x y := by
    have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
    obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε2).exists
    obtain ⟨i, z, w, hzw⟩ := (h (φ k)).2
    obtain ⟨x, hx, hzx⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self z) hk
    obtain ⟨y, hy, hwy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self w) hk
    rw [edist_lt_ofReal] at hzx hwy
    refine ⟨x, hx, y, hy, ?_⟩
    have h1 : 1 ≤ dist (f (φ k) z) (f (φ k) w) := by
      refine le_trans ?_ (Columns.abs_apply_sub_le _ _ i)
      have h2 : (z.1 i : ℝ) - w.1 i = F.scale (φ k) := by exact_mod_cast hzw
      rw [hf, hf, ← sub_div, sub_sub_sub_cancel_right, h2, div_self (F.scale_cast_pos _).ne',
        abs_one]
    have := dist_triangle4 (f (φ k) z) x y (f (φ k) w)
    rw [dist_comm y] at this
    linarith
  refine ⟨φ, hφ, ⟨fun k => base (φ k), K, hK, ?_, hlim⟩, fun _ => rfl, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hdiam (1 / 2) (by norm_num)
    exact ⟨x, hx, y, hy, fun e => by rw [e, dist_self] at hxy; norm_num at hxy⟩
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := hdiam ε hε
    linarith [Metric.dist_le_diam_of_mem hK.isBounded hx hy]

variable (F) in
/-- The largest range of a coordinate over the fiber `F_L`, as a natural number. -/
noncomputable def maxRange (k : ℕ) : ℕ :=
  Finset.univ.sup fun p : Fin n × F.State k × F.State k => (p.2.1.1 p.1 - p.2.2.1 p.1).toNat

/-- If the largest coordinate range is positive and tends to infinity, it is a scale to which the
compactness theorem applies. -/
theorem isMaxRange_rescale (hp : ∀ k, 0 < maxRange F k) (ht : Tendsto (maxRange F) atTop atTop) :
    IsMaxRange (rescale F (maxRange F) hp ht) := by
  intro k
  change (∀ i, ∀ z w : F.State k, z.1 i - w.1 i ≤ (maxRange F k : ℤ)) ∧
    ∃ i, ∃ z w : F.State k, z.1 i - w.1 i = (maxRange F k : ℤ)
  refine ⟨fun i z w => (Int.self_le_toNat _).trans ?_, ?_⟩
  · exact_mod_cast Finset.le_sup (f := fun p : Fin n × F.State k × F.State k =>
      (p.2.1.1 p.1 - p.2.2.1 p.1).toNat) (Finset.mem_univ (i, z, w))
  · have hne : (Finset.univ : Finset (Fin n × F.State k × F.State k)).Nonempty := by
      by_contra h0
      have := hp k
      rw [maxRange, Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sup_empty] at this
      exact lt_irrefl _ this
    obtain ⟨⟨i, z, w⟩, -, h⟩ := Finset.exists_mem_eq_sup _ hne
      fun p : Fin n × F.State k × F.State k => (p.2.1.1 p.1 - p.2.2.1 p.1).toNat
    have h' : maxRange F k = (z.1 i - w.1 i).toNat := h
    refine ⟨i, z, w, ?_⟩
    have := hp k
    omega

end Range

end ReflectedFiber.Scaling
