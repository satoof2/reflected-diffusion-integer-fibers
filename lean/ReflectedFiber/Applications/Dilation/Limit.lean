import ReflectedFiber.Applications.Dilation.Segment
import ReflectedFiber.Applications.Clocks.Fiber

/-!
# Families with a one-dimensional limit body, and the scale of the width

* `line_limit`: if the limit body is the segment `a + x w`, `0 ≤ x ≤ 1`, and the effective matrix is
  `c ⟨v, w⟩²`, then `T_L(ε) / L² → H(ε) / c`.
* `line_density`: the normalized transition probabilities are close to `cosKernel (c t)`, uniformly
  over `t ≥ b` and all pairs of states, in any coordinate that is close to `x`.
* `width_limit`: for every scaling limit `D_L / L` converges to the sup-norm diameter of the body.
  The limit is positive and there is one limit for the whole family. The coefficient of the mixing
  time can still depend on the residue class.
-/

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Dilation

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-! ### One-dimensional bodies -/

section Line

variable {a w : S.V} (hK : S.body = (fun x : ℝ => a + x • w) '' Icc 0 1)

include hK

theorem exists_smul_of_body (v : S.V) : ∃ s : ℝ, s • w = v := by
  obtain ⟨t₀, -, h0⟩ := hK ▸ (show (0 : S.V) ∈ S.body from S.zero_mem_K)
  dsimp only at h0
  have h : S.V ≤ Submodule.span ℝ {(w : E n)} := Submodule.span_le.2 fun x hx => by
    obtain ⟨t, -, ht⟩ := hK ▸ (show (⟨x, S.K_subset_V hx⟩ : S.V) ∈ S.body from hx)
    dsimp only at ht
    refine Submodule.mem_span_singleton.2 ⟨t - t₀, ?_⟩
    have : (t - t₀) • w = (⟨x, S.K_subset_V hx⟩ : S.V) := by
      rw [← ht, ← sub_zero (a + t • w), ← h0]; module
    exact congrArg Subtype.val this
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (h v.2)
  exact ⟨s, Subtype.ext hs⟩

theorem ne_zero_of_body : w ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx, y, hy, hne⟩ := S.nontrivial
  obtain ⟨t, -, ht⟩ := hK ▸ (show (⟨x, S.K_subset_V hx⟩ : S.V) ∈ S.body from hx)
  obtain ⟨u, -, hu⟩ := hK ▸ (show (⟨y, S.K_subset_V hy⟩ : S.V) ∈ S.body from hy)
  simp only [smul_zero, add_zero] at ht hu
  exact hne (congrArg Subtype.val (ht.symm.trans hu))

variable (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) {c : ℝ} (hc : 0 < c)
  (hq2 : ∀ v, ⟪C v, v⟫ = c * ⟪v, w⟫ ^ 2)

include hC hc hq2

/-- **The mixing time** of a family whose limit body is a segment. -/
theorem line_limit : (∃ q, KernelLimit S q ∧ ∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      q t (a + x • w) (a + y • w) = cosKernel (c * t) x y) ∧
    ∀ ε, 0 < ε → ε < 1 → Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop
      (𝓝 (unitTime ε / c)) := by
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body
    (Profile.convex_body S) (Columns.interior_nonempty S) hC.toIsPosDef
  obtain ⟨κ, hκ⟩ := exists_unit_kernel
  obtain ⟨h1, h2⟩ := line_kernel (ne_zero_of_body S hK) (exists_smul_of_body S hK) hK
    hC.toIsPosDef hc hq2 hq hκ
  have hk := Kernel.kernelLimit S Λ hC hq
  refine ⟨⟨q, hk, fun t ht x hx y hy => ?_⟩, fun ε h0 h1' => ?_⟩
  · rw [h1 t ht x hx y hy, unit_kernel hκ (by positivity) hx hy]
  · rw [← unit_time hκ h0 h1', ← h2]
    exact NoCutoff.tendsto_mixTime hq (NoCutoff.kernelProperties hC hq) hk h0 h1'

/-- **The kernel** of a family whose limit body is a segment, uniformly over all pairs of states. The
coordinate `ξ` needs to agree with the parameter of the segment up to `o(1)` only. -/
theorem line_density {ξ : ∀ k, F.State k → ℝ}
    (hξ : ∀ η > 0, ∀ᶠ k in atTop, ∀ z, dist (S.scaled k z) ((a : E n) + ξ k z • (w : E n)) < η)
    {b : ℝ} (hb : 0 < b) {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ t ≥ b, ∀ z z',
      |F.density k (F.clock k t) z z' - cosKernel (c * t) (ξ k z) (ξ k z')| < η := by
  obtain ⟨⟨q, hk, hqc⟩, -⟩ := line_limit S hK Λ hC hc hq2
  obtain ⟨M, hM, hlip⟩ := cosKernel_lipschitz (mul_pos hc hb)
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_body S hK)
  set δ := η * ‖w‖ / (8 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hk b hb (η / 2) (half_pos hη), S.eventually_dist_scaled_X_lt hδ0, hξ δ hδ0] with
    k h1 h2 h3 t ht z z'
  have key (z : F.State k) : ∃ x ∈ Icc (0 : ℝ) 1, S.pos k z = a + x • w ∧
      |x - ξ k z| ≤ 2 * δ / ‖w‖ := by
    obtain ⟨x, hx, e⟩ := hK ▸ S.pos_mem_body k z
    refine ⟨x, hx, e.symm, ?_⟩
    rw [le_div_iff₀ hw, ← Real.norm_eq_abs, ← norm_smul]
    have e1 : ((x - ξ k z) • w : S.V) = S.pos k z - (a + ξ k z • w) := by rw [← e]; module
    rw [e1, ← dist_eq_norm]
    have e2 : dist (S.pos k z) (a + ξ k z • w) =
        dist (S.X k z) ((a : E n) + ξ k z • (w : E n)) := rfl
    have := dist_triangle_left (S.X k z) ((a : E n) + ξ k z • (w : E n)) (S.scaled k z)
    rw [e2]
    linarith [h2 z, h3 z]
  obtain ⟨x, hx, ex, dx⟩ := key z
  obtain ⟨y, hy, ey, dy⟩ := key z'
  have h4 := h1 t ht z z'
  rw [ex, ey, hqc t (hb.trans_le ht) x hx y hy] at h4
  have h5 := hlip (c * t) (mul_le_mul_of_nonneg_left ht hc.le) x y (ξ k z) (ξ k z')
  have h6 : M * (|x - ξ k z| + |y - ξ k z'|) ≤ η / 2 := by
    calc _ ≤ M * (2 * δ / ‖w‖ + 2 * δ / ‖w‖) := by gcongr
      _ = η / 2 := by rw [hδ]; field_simp; ring
  have h7 := abs_sub_le (F.density k (F.clock k t) z z') (cosKernel (c * t) x y)
    (cosKernel (c * t) (ξ k z) (ξ k z'))
  linarith

end Line

/-! ### The width -/

/-- The coordinate differences of the limit body. -/
def spreads : Set ℝ := {s | ∃ x ∈ S.K, ∃ y ∈ S.K, ∃ i, s = |x i - y i|}

/-- **The width has a single leading coefficient**, the sup-norm diameter of the limit body. -/
theorem width_limit : ∃ s, IsGreatest (spreads S) s ∧ 0 < s ∧
    Tendsto (fun k => ((F.single k).width : ℝ) / F.scale k) atTop (𝓝 s) := by
  obtain ⟨x, hx, y, hy, hne⟩ := S.nontrivial
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (PiLp.ext h)
  have hcomp : IsCompact (spreads S) := by
    have : spreads S = ⋃ i, (fun p : E n × E n => |p.1 i - p.2 i|) '' (S.K ×ˢ S.K) := by
      ext s
      simp only [spreads, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro ⟨x, hx, y, hy, i, rfl⟩; exact ⟨i, x, y, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨i, x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, i, rfl⟩
    rw [this]
    exact isCompact_iUnion fun i => (S.isCompact.prod S.isCompact).image (by fun_prop)
  obtain ⟨s, hs⟩ := hcomp.exists_isGreatest ⟨_, x, hx, y, hy, i₀, rfl⟩
  refine ⟨s, hs, (abs_pos.2 (sub_ne_zero.2 hi₀)).trans_le (hs.2 ⟨x, hx, y, hy, i₀, rfl⟩), ?_⟩
  have coord (u v : E n) (i : Fin n) : |u i - v i| ≤ dist u v := by
    rw [← Real.dist_eq]; exact PiLp.dist_apply_le u v i
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hη' : 0 < η / 3 := by positivity
  filter_upwards [S.eventually_dist_scaled_X_lt hη',
    S.tendsto_hausdorffDist.eventually_lt_const hη'] with k h1 h2
  have hL := F.scale_cast_pos k
  have hdiff (z z' : F.State k) (i : Fin n) :
      ((|(z.1 - z'.1) i| : ℤ) : ℝ) / F.scale k = |S.scaled k z i - S.scaled k z' i| := by
    rw [S.scaled_apply, S.scaled_apply, ← sub_div, abs_div, abs_of_pos hL]
    push_cast
    rw [Pi.sub_apply]
    push_cast
    congr 2
    ring
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨x, hx, y, hy, i, rfl⟩ := hs.1
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_dist_lt_of_hausdorffDist_lt' hx h2 (S.hausdorffEDist_ne_top k)
    obtain ⟨_, ⟨z', rfl⟩, hz'⟩ := exists_dist_lt_of_hausdorffDist_lt' hy h2
      (S.hausdorffEDist_ne_top k)
    have h3 : ((|(z.1 - z'.1) i| : ℤ) : ℝ) ≤ (F.single k).width := by
      exact_mod_cast (Geometry.abs_le_supAbs (z.1 - z'.1) i).trans
        (Nat.cast_le.2 ((F.single k).supAbs_le_width z z'))
    have h4 := div_le_div_of_nonneg_right h3 hL.le
    rw [hdiff] at h4
    have a1 := (coord _ _ i).trans_lt hz
    have a2 := (coord _ _ i).trans_lt hz'
    change |S.scaled k z i - x i| < _ at a1
    change |S.scaled k z' i - y i| < _ at a2
    have h5 := abs_sub_le (x i) (S.scaled k z i) (y i)
    have h6 := abs_sub_le (S.scaled k z i) (S.scaled k z' i) (y i)
    rw [abs_sub_comm (x i) (S.scaled k z i)] at h5
    linarith
  · obtain ⟨z, z', hw⟩ := (F.single k).exists_width_eq
    rcases Nat.eq_zero_or_pos (F.single k).width with h0 | h0
    · have : 0 ≤ s := (abs_nonneg _).trans (hs.2 ⟨x, hx, y, hy, i₀, rfl⟩)
      rw [h0, Nat.cast_zero, zero_div]
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, ((F.single k).width : ℤ) ≤ |(z.1 - z'.1) i| := by
        by_contra! hcon
        have : Geometry.supAbs (z.1 - z'.1) ≤ (F.single k).width - 1 :=
          Geometry.supAbs_le_iff.2 fun i => by have := hcon i; omega
        omega
      have h3 : ((F.single k).width : ℝ) ≤ ((|(z.1 - z'.1) i| : ℤ) : ℝ) := by exact_mod_cast hi
      have h4 := div_le_div_of_nonneg_right h3 hL.le
      rw [hdiff z z' i] at h4
      have h5 := hs.2 ⟨_, S.X_mem_K k z, _, S.X_mem_K k z', i, rfl⟩
      have a1 := (coord _ _ i).trans_lt (h1 z)
      have a2 := (coord _ _ i).trans_lt (h1 z')
      have h6 := abs_sub_le (S.scaled k z i) (S.X k z i) (S.scaled k z' i)
      have h7 := abs_sub_le (S.X k z i) (S.X k z' i) (S.scaled k z' i)
      rw [abs_sub_comm (S.X k z' i)] at h7
      linarith

end ReflectedFiber.Dilation
