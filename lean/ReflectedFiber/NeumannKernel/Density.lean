module

public import ReflectedFiber.NeumannKernel.Semigroup

/-!
# Neumann heat kernel: the continuous kernel of a smoothing semigroup

From an `L2Semigroup` that is `Smoothing` we obtain a kernel `kernel T t x y` for *all* `x y ∈ K`,
jointly continuous on `(0, ∞) × K × K`, symmetric, of mass one and satisfying the semigroup law.
For the reflected semigroup it is the heat kernel in the sense of `Body.IsHeatKernel`.

Neither positivity of the semigroup nor a lower bound is used here, and accordingly nothing is said
about the sign of the kernel. The discrete kernels of Kernel do not occur.

The construction follows `neumannDensity` in BirkhoffMix (`satoof2/sharp-mixing-birkhoff`, commit
23f9bca3, `lean/BirkhoffMix/Neumann.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {T : ℝ → L2 K →L[ℝ] L2 K}

/-! ### Evaluation at a point -/

open Classical in
variable (T) in
/-- The vector `k` with `⟪k, f⟫ = (T t f) x`, where `T t f` stands for its continuous
representative. It is `q t x ·` as an element of `L²(ν)`. -/
noncomputable def state (t : ℝ) (x : V) : L2 K :=
  if h : ∃ k : L2 K, ∀ f (g : V → ℝ), ContinuousOn g K → T t f =ᵐ[Body.vol K] g → ⟪k, f⟫ = g x then
    h.choose else 0

/-- Pointwise bound for continuous representatives. -/
theorem Smoothing.abs_rep_le (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t) :
    ∃ C, 0 ≤ C ∧ ∀ f (g : V → ℝ), ContinuousOn g K → T t f =ᵐ[Body.vol K] g →
      ∀ x ∈ K, |g x| ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hS.bound t ht
  refine ⟨max C 0, le_max_right _ _, fun f g hg h x hx => ?_⟩
  refine (hB.le_of_ae_le hg.abs continuousOn_const (g := fun _ => C * ‖f‖) ?_ hx).trans
    (by gcongr; exact le_max_left _ _)
  filter_upwards [hC f, h] with y h1 h2
  rwa [← h2]

theorem exists_state (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∃ k : L2 K, ‖k‖ ≤ C ∧
      ∀ f (g : V → ℝ), ContinuousOn g K → T t f =ᵐ[Body.vol K] g → ⟪k, f⟫ = g x := by
  obtain ⟨C, hC, hb⟩ := hS.abs_rep_le hB ht
  refine ⟨C, hC, fun x hx => ?_⟩
  choose r hr hr' using hS.rep t ht
  have uniq {f : L2 K} {g g' : V → ℝ} (hg : ContinuousOn g K) (hg' : ContinuousOn g' K)
      (h : T t f =ᵐ[Body.vol K] g) (h' : T t f =ᵐ[Body.vol K] g') : g x = g' x :=
    Body.eqOn_of_ae_eq_vol hB.isCompact hB.convex hB.nonempty_interior hg hg' (h.symm.trans h') hx
  let L : L2 K →ₗ[ℝ] ℝ :=
    { toFun := fun f => r f x
      map_add' := fun f g => by
        refine uniq (hr _) ((hr f).add (hr g)) (hr' _) ?_
        rw [map_add]
        filter_upwards [Lp.coeFn_add (T t f) (T t g), hr' f, hr' g] with y h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
        rfl
      map_smul' := fun c f => by
        refine uniq (hr _) (continuousOn_const.mul (hr f)) (hr' _) ?_
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (T t f), hr' f] with y h1 h2
        rw [h1, Pi.smul_apply, h2]
        rfl }
  have hL (f : L2 K) : ‖L f‖ ≤ C * ‖f‖ := hb f _ (hr f) (hr' f) x hx
  refine ⟨(InnerProductSpace.toDual ℝ (L2 K)).symm (L.mkContinuous C hL), ?_, fun f g hg h => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact L.mkContinuous_norm_le hC hL
  · rw [InnerProductSpace.toDual_symm_apply]
    exact uniq (hr f) hg (hr' f) h

theorem inner_state (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K)
    {f : L2 K} {g : V → ℝ} (hg : ContinuousOn g K) (h : T t f =ᵐ[Body.vol K] g) :
    ⟪state T t x, f⟫ = g x := by
  obtain ⟨C, -, hC⟩ := exists_state hS hB ht
  obtain ⟨k, -, hk⟩ := hC x hx
  have he : ∃ k : L2 K, ∀ f (g : V → ℝ), ContinuousOn g K → T t f =ᵐ[Body.vol K] g →
      ⟪k, f⟫ = g x := ⟨k, hk⟩
  rw [state, dite_eq_left he]
  exact he.choose_spec f g hg h

/-- `y ↦ ⟪state T t y, f⟫` is the continuous representative of `T t f`. -/
theorem state_ae (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t) (f : L2 K) :
    T t f =ᵐ[Body.vol K] fun y => ⟪state T t y, f⟫ := by
  obtain ⟨g, hg, h⟩ := hS.rep t ht f
  filter_upwards [h, hB.ae_mem] with y h1 h2
  rw [h1, inner_state hS hB ht h2 hg h]

theorem continuousOn_inner_state (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t)
    (f : L2 K) : ContinuousOn (fun y => ⟪state T t y, f⟫) K := by
  obtain ⟨g, hg, h⟩ := hS.rep t ht f
  exact hg.congr fun y hy => inner_state hS hB ht hy hg h

theorem norm_state_le (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ‖state T t x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_state hS hB ht
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h x hx
  have e : state T t x = k := by
    refine ext_inner_right ℝ fun f => ?_
    obtain ⟨g, hg, hfg⟩ := hS.rep t ht f
    rw [inner_state hS hB ht hx hg hfg, hk' f g hg hfg]
  rwa [e]

/-- The semigroup acts on the evaluation vectors. -/
theorem apply_state (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) {x : V} (hx : x ∈ K) : T t (state T s x) = state T (s + t) x := by
  refine ext_inner_right ℝ fun f => ?_
  obtain ⟨g, hg, h⟩ := hS.rep (s + t) (by positivity) f
  rw [hT.symm ht, inner_state hS hB (by positivity) hx hg h]
  exact inner_state hS hB hs hx hg (by rwa [← hT.add hs.le ht])

/-- The evaluation vectors depend continuously on the point in the norm of `L²(ν)`. -/
theorem continuousOn_state (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {t : ℝ}
    (ht : 0 < t) : ContinuousOn (state T t) K := by
  have := hB.isProbabilityMeasure
  intro x hx
  have h2 : 0 < t / 2 := by positivity
  obtain ⟨C, hC, hb⟩ := norm_state_le hS hB h2
  have key (y : V) (hy : y ∈ K) : ‖state T t y - state T t x‖ ^ 2 =
      ∫ z, ⟪state T (t / 2) z, state T (t / 2) y - state T (t / 2) x⟫ ^ 2 ∂Body.vol K := by
    rw [← norm_sq_eq_integral _ (state_ae hS hB h2 _), map_sub, apply_state hT hS hB h2 h2.le hy,
      apply_state hT hS hB h2 h2.le hx, add_halves]
  have hlim : Tendsto (fun y => ∫ z, ⟪state T (t / 2) z, state T (t / 2) y - state T (t / 2) x⟫ ^ 2
      ∂Body.vol K) (𝓝[K] x) (𝓝 (∫ _, 0 ∂Body.vol K)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C * (C + C)) ^ 2) ?_ ?_
      (integrable_const _) ?_
    · refine .of_forall fun y => ?_
      exact ((Lp.aestronglyMeasurable _).congr (state_ae hS hB h2 _)).pow 2
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [hB.ae_mem] with z hz
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_) 2
      exact mul_le_mul (hb z hz) ((norm_sub_le _ _).trans (add_le_add (hb y hy) (hb x hx)))
        (norm_nonneg _) hC
    · filter_upwards [hB.ae_mem] with z hz
      have h3 := (continuousOn_inner_state hS hB h2 (state T (t / 2) z) x hx).tendsto
      have h4 := (h3.sub_const ⟪state T (t / 2) x, state T (t / 2) z⟫).pow 2
      rw [sub_self, zero_pow two_ne_zero] at h4
      refine h4.congr fun y => ?_
      rw [inner_sub_right, real_inner_comm (state T (t / 2) z),
        real_inner_comm (state T (t / 2) z)]
  rw [integral_zero] at hlim
  have h5 : Tendsto (fun y => ‖state T t y - state T t x‖ ^ 2) (𝓝[K] x) (𝓝 0) :=
    hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (key y hy).symm)
  have h6 := h5.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h6
  exact tendsto_iff_norm_sub_tendsto_zero.2 h6

theorem continuousOn_state_uncurry (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) :
    ContinuousOn (fun p : ℝ × V => state T p.1 p.2) (Ioi 0 ×ˢ K) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht : 0 < t := ht
  have h2 : 0 < t / 2 := by positivity
  let U : Set (ℝ × V) := Ioi (t / 2) ×ˢ K
  have h1 : ContinuousOn (fun p : ℝ × V => T (p.1 - t / 2) (state T (t / 2) p.2)) U := by
    refine hT.continuousOn_uncurry.comp (f := fun p : ℝ × V => (p.1 - t / 2, state T (t / 2) p.2))
      ?_ fun p hp => ⟨sub_nonneg.2 (le_of_lt hp.1), mem_univ _⟩
    exact (continuousOn_fst.sub continuousOn_const).prodMk
      ((continuousOn_state hT hS hB h2).comp continuousOn_snd fun p hp => hp.2)
  have h3 : ContinuousOn (fun p : ℝ × V => state T p.1 p.2) U := h1.congr fun p hp => by
    have hp1 : t / 2 < p.1 := hp.1
    change state T p.1 p.2 = T (p.1 - t / 2) (state T (t / 2) p.2)
    rw [apply_state hT hS hB h2 (by linarith) hp.2, add_sub_cancel]
  have hU : (t, x) ∈ U := ⟨half_lt_self ht, hx⟩
  refine (h3 _ hU).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((continuous_fst.tendsto (t, x)).eventually (lt_mem_nhds (half_lt_self ht)))] with p h4 h5
    using ⟨h5, h4.2⟩

/-- `⟪state T a x, state T b y⟫` depends on the times only through `a + b`. -/
theorem inner_state_state (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (h : a + b = a' + b') {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    ⟪state T a x, state T b y⟫ = ⟪state T a' x, state T b' y⟫ := by
  wlog hle : a ≤ a' generalizing a b a' b'
  · exact (this ha' hb' ha hb h.symm (le_of_not_ge hle)).symm
  have h1 : 0 ≤ a' - a := sub_nonneg.2 hle
  rw [show b = b' + (a' - a) by linarith, ← apply_state hT hS hB hb' h1 hy, ← hT.symm h1,
    apply_state hT hS hB ha h1 hx, add_sub_cancel]

/-! ### The kernel -/

variable (T) in
/-- The kernel of `T t` relative to `ν`. -/
noncomputable def kernel (t : ℝ) (x y : V) : ℝ := ⟪state T (t / 2) x, state T (t / 2) y⟫

theorem kernel_symm (t : ℝ) (x y : V) : kernel T t x y = kernel T t y x := real_inner_comm _ _

/-- The kernel is continuous up to the boundary in both variables, jointly with time. -/
theorem continuousOn_kernel (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) :
    ContinuousOn (fun a : ℝ × V × V => kernel T a.1 a.2.1 a.2.2) (Ioi 0 ×ˢ K ×ˢ K) := by
  have h := continuousOn_state_uncurry hT hS hB
  refine ContinuousOn.inner (𝕜 := ℝ) ?_ ?_
  · exact h.comp (f := fun a : ℝ × V × V => (a.1 / 2, a.2.1)) (by fun_prop)
      fun a ha => ⟨half_pos (show (0 : ℝ) < a.1 from ha.1), ha.2.1⟩
  · exact h.comp (f := fun a : ℝ × V × V => (a.1 / 2, a.2.2)) (by fun_prop)
      fun a ha => ⟨half_pos (show (0 : ℝ) < a.1 from ha.1), ha.2.2⟩

theorem continuousOn_kernel_right (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {t : ℝ}
    (ht : 0 < t) {x : V} (hx : x ∈ K) : ContinuousOn (kernel T t x) K :=
  (continuousOn_kernel hT hS hB).comp (f := fun y => (t, x, y)) (by fun_prop)
    fun _ hy => ⟨ht, hx, hy⟩

theorem kernel_ae (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t)
    {x : V} (hx : x ∈ K) : state T t x =ᵐ[Body.vol K] kernel T t x := by
  have h2 : 0 < t / 2 := by positivity
  have h := state_ae hS hB h2 (state T (t / 2) x)
  rw [apply_state hT hS hB h2 h2.le hx, add_halves] at h
  exact h.trans (.of_forall fun y => real_inner_comm _ _)

/-- The kernel operator is evaluation of the semigroup, at every point of `K`. -/
theorem heatOp_kernel (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {t : ℝ} (ht : 0 < t)
    {x : V} (hx : x ∈ K) {f : L2 K} {f' : V → ℝ} (hf : f =ᵐ[Body.vol K] f') :
    Body.heatOp K (kernel T) t f' x = ⟪state T t x, f⟫ :=
  (inner_L2 (kernel_ae hT hS hB ht hx) hf).symm

theorem heatOp_kernel_ae (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {t : ℝ}
    (ht : 0 < t) {f : L2 K} {f' : V → ℝ} (hf : f =ᵐ[Body.vol K] f') :
    T t f =ᵐ[Body.vol K] Body.heatOp K (kernel T) t f' := by
  filter_upwards [state_ae hS hB ht f, hB.ae_mem] with x h1 h2
  rw [h1, heatOp_kernel hT hS hB ht h2 hf]

theorem integral_kernel (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K) {t : ℝ}
    (ht : 0 < t) {x : V} (hx : x ∈ K) : ∫ y, kernel T t x y ∂Body.vol K = 1 := by
  have h := heatOp_kernel hT hS hB ht hx (unit_ae (K := K))
  rw [inner_state hS hB ht hx continuousOn_const (g := fun _ => 1)
    (by rw [hT.unit ht.le]; exact unit_ae)] at h
  simpa [Body.heatOp] using h

theorem integral_kernel_mul_kernel (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    ∫ w, kernel T s x w * kernel T t w y ∂Body.vol K = kernel T (s + t) x y := by
  have h := inner_L2 (kernel_ae hT hS hB hs hx) (kernel_ae hT hS hB ht hy)
  simp only [kernel_symm (T := T) t y] at h
  rw [← h, kernel]
  exact inner_state_state hT hS hB hs ht (by positivity) (by positivity) (by ring) hx hy

/-- `Contract.KernelProperties` with strict positivity as a separate input. Weak positivity of the
semigroup is not enough for `hpos`. -/
theorem kernelProperties (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K)
    (hpos : ∀ t > 0, ∀ x ∈ K, ∀ y ∈ K, 0 < kernel T t x y) :
    Contract.KernelProperties K (kernel T) where
  symm t _ x _ y _ := kernel_symm t x y
  pos := hpos
  mass _ ht _ hx := integral_kernel hT hS hB ht hx
  comp _ hs _ ht _ hx _ hy := integral_kernel_mul_kernel hT hS hB hs ht hx hy

/-! ### The reflected semigroup -/

theorem hasWeakGrad_congr {f f' : V → ℝ} {G : V → V} (h : Body.HasWeakGrad K f G)
    (hf : f =ᵐ[Body.vol K] f') : Body.HasWeakGrad K f' G where
  memLp := (memLp_congr_ae hf).1 h.memLp
  memLp_grad := h.memLp_grad
  integral_eq φ h1 h2 h3 w := by
    rw [← h.integral_eq φ h1 h2 h3 w]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]

variable {C : V →L[ℝ] V}

/-- The reflected semigroup is an `L2Semigroup`. This part needs no regularity of functions. -/
theorem l2Semigroup_heat (hB : IsBody K) (hC : Body.IsPosDef C) :
    L2Semigroup (reflectedForm K hC.symm hC.pos).heat := by
  have hd := denseRange_incl hB.convex hB.measurableSet
  exact
    { zero := ClosedForm.heat_zero (Q := reflectedForm K hC.symm hC.pos) hd
      add := ClosedForm.heat_add (Q := reflectedForm K hC.symm hC.pos) hd
      symm := ClosedForm.heat_symm (Q := reflectedForm K hC.symm hC.pos) hd
      norm_le := ClosedForm.norm_heat_apply_le (Q := reflectedForm K hC.symm hC.pos) hd
      continuousOn := ClosedForm.continuousOn_heat (Q := reflectedForm K hC.symm hC.pos) hd
      unit := heat_one hC.symm hC.pos hB.convex hB.measurableSet }

/-- **The kernel of the reflected semigroup is the heat kernel**, once the semigroup is known to be
smoothing. -/
theorem isHeatKernel_of_smoothing (hB : IsBody K) (hC : Body.IsPosDef C)
    (hS : Smoothing (reflectedForm K hC.symm hC.pos).heat) :
    Body.IsHeatKernel K C (kernel (reflectedForm K hC.symm hC.pos).heat) := by
  have hT := l2Semigroup_heat hB hC
  refine ⟨continuousOn_kernel hT hS hB, fun f hf => ?_, fun f hf => ?_⟩
  · have hF := hB.toL2_ae hf
    choose! u hu hu' using fun t (ht : 0 < t) =>
      exists_reflected_flow hC.symm hC.pos hB.convex hB.measurableSet (hB.toL2 hf) ht
    refine ⟨fun t => grad K (u t), fun t ht => ?_, fun v Gv hv t ht => ?_⟩
    · refine hasWeakGrad_congr (hasWeakGrad_sobolev (u t)) ?_
      rw [hu t ht]
      exact heatOp_kernel_ae hT hS hB ht hF
    · obtain ⟨w, h1, h2⟩ := exists_sobolev hv
      refine ((hu' t ht w).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [Body.form]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [h2] with x hx
        rw [hx]
      · filter_upwards [lt_mem_nhds ht] with s hs
        exact (inner_L2 (heatOp_kernel_ae hT hS hB hs hF) h1).symm
  · have hF := hB.toL2_ae hf
    have h1 := (hT.continuousOn (hB.toL2 hf) 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rw [hT.zero] at h1
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).pow 2
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine norm_sq_eq_integral _ ?_
    filter_upwards [Lp.coeFn_sub ((reflectedForm K hC.symm hC.pos).heat t (hB.toL2 hf))
      (hB.toL2 hf), heatOp_kernel_ae hT hS hB ht hF, hF] with x h3 h4 h5
    change ((reflectedForm K hC.symm hC.pos).heat t (hB.toL2 hf) - hB.toL2 hf) x = _
    rw [h3, Pi.sub_apply, h4, h5]

end ReflectedFiber.NeumannKernel
