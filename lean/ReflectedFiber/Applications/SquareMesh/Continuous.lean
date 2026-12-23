import ReflectedFiber.Applications.SquareMesh.Regularity
import ReflectedFiber.NeumannKernel.Existence

/-! Passage to a continuous kernel (meshes.tex 289–302), in the coordinates of the Birkhoff
polytope. The whole sequence converges, so no subsequence is needed; `kernel_unique` identifies
every continuous limit along any sequence of margins. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open Filter Set MeasureTheory Topology
open SquareBridge (bodyUniform)

variable (k : ℕ)

/-- A continuous kernel on `(0,∞) × B × B` with the algebraic properties of the walk. -/
structure LimitKernel (h : ℝ → SquareBridge.E k → SquareBridge.E k → ℝ) : Prop where
  continuousOn : ContinuousOn
    (fun a : ℝ × SquareBridge.E k × SquareBridge.E k => h a.1 a.2.1 a.2.2)
    (Ioi 0 ×ˢ SquareBridge.Body k 1 ×ˢ SquareBridge.Body k 1)
  symm : ∀ t > 0, ∀ x ∈ SquareBridge.Body k 1, ∀ y ∈ SquareBridge.Body k 1, h t x y = h t y x
  pos : ∀ t > 0, ∀ x ∈ SquareBridge.Body k 1, ∀ y ∈ SquareBridge.Body k 1, 0 < h t x y
  mass : ∀ t > 0, ∀ x ∈ SquareBridge.Body k 1, ∫ y, h t x y ∂bodyUniform k 1 = 1
  comp : ∀ s > 0, ∀ t > 0, ∀ x ∈ SquareBridge.Body k 1, ∀ y ∈ SquareBridge.Body k 1,
    ∫ w, h s x w * h t w y ∂bodyUniform k 1 = h (s+t) x y

variable [Nontrivial (Fin k)]

section Sequence
variable {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop)

/-- Uniform convergence of the densities along the margins `N m`, on compact intervals of positive
scaled times and in both endpoints. -/
def Converges {N : ℕ → ℕ} (hN : ∀ m, 0 < N m)
    (h : ℝ → SquareBridge.E k → SquareBridge.E k → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t ∈ Icc a b, ∀ x y : Point k (N m),
    |density k (hN m) ⌊t*(N m : ℝ)^2⌋₊ x y - h t (scaled k x) (scaled k y)| < ε

/-- A kernel on the body of the scaling limit, read on the polytope. -/
def pull (q : ℝ → (limit k hN hlim).V → (limit k hN hlim).V → ℝ) :
    ℝ → SquareBridge.E k → SquareBridge.E k → ℝ :=
  fun t x y => q t (fwd k hN hlim x) (fwd k hN hlim y)

theorem integral_pull (f : (limit k hN hlim).V → ℝ) :
    ∫ x, f (fwd k hN hlim x) ∂bodyUniform k 1 = ∫ v, f v ∂Body.vol (limit k hN hlim).body := by
  rw [integral_body k hN hlim (fun x => f (fwd k hN hlim x)), Body.vol, ProbabilityTheory.cond,
    integral_smul_measure, integral_smul_measure]
  congr 1
  exact setIntegral_congr_fun (limit k hN hlim).isCompact_body.measurableSet fun v hv =>
    congrArg f (fwd_back k hN hlim hv)

/-- Every heat kernel of the limiting problem, read on the polytope, is a limit kernel. -/
theorem pull_properties {C : (limit k hN hlim).V →L[ℝ] (limit k hN hlim).V} (hC : Body.IsPosDef C)
    {q : ℝ → (limit k hN hlim).V → (limit k hN hlim).V → ℝ}
    (hq : Body.IsHeatKernel (limit k hN hlim).body C q) : LimitKernel k (pull k hN hlim q) := by
  have p := NeumannKernel.kernelProperties_heatKernel (limit k hN hlim).isCompact_body
    (Profile.convex_body _) (Columns.interior_nonempty _) hC hq
  have hm {x} (hx : x ∈ SquareBridge.Body k 1) := fwd_mem k hN hlim hx
  refine ⟨?_, fun t ht x hx y hy => p.symm t ht _ (hm hx) _ (hm hy),
    fun t ht x hx y hy => p.pos t ht _ (hm hx) _ (hm hy), fun t ht x hx => ?_,
    fun s hs t ht x hx y hy => ?_⟩
  · have hc : Continuous fun a : ℝ × SquareBridge.E k × SquareBridge.E k =>
        (a.1, fwd k hN hlim a.2.1, fwd k hN hlim a.2.2) :=
      continuous_fst.prodMk (((continuous_fwd k hN hlim).comp continuous_snd.fst).prodMk
        ((continuous_fwd k hN hlim).comp continuous_snd.snd))
    exact hq.continuousOn.comp hc.continuousOn fun a ha => ⟨ha.1, hm ha.2.1, hm ha.2.2⟩
  · exact (integral_pull k hN hlim fun v => q t (fwd k hN hlim x) v).trans (p.mass t ht _ (hm hx))
  · exact (integral_pull k hN hlim fun v => q s (fwd k hN hlim x) v * q t v (fwd k hN hlim y)).trans
      (p.comp s hs t ht _ (hm hx) _ (hm hy))

/-- For the effective matrix of Theorem A the densities converge to the heat kernel, uniformly in
both endpoints and in all scaled times `t ≥ a`. -/
theorem pull_tendsto {C : (limit k hN hlim).V →L[ℝ] (limit k hN hlim).V}
    (hC : IsEffective (limit k hN hlim) (labels k hN hlim) C)
    {q : ℝ → (limit k hN hlim).V → (limit k hN hlim).V → ℝ}
    (hq : Body.IsHeatKernel (limit k hN hlim).body C q) :
    ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t ≥ a, ∀ x y : Point k (N m),
      |density k (hN m) ⌊t*(N m : ℝ)^2⌋₊ x y -
        pull k hN hlim q t (scaled k x) (scaled k y)| < ε := by
  intro a ha ε hε
  filter_upwards [Kernel.kernelLimit (limit k hN hlim) (labels k hN hlim) hC hq a ha ε hε]
    with m hm t ht x y
  let e : (family k N N hN hlim).State m ≃ Point k (N m) := toPoint k m
  have h := hm t ht (e.symm x) (e.symm y)
  have h1 : (family k N N hN hlim).density m ((family k N N hN hlim).clock m t) (e.symm x)
      (e.symm y) = density k (hN m) ⌊t*(N m : ℝ)^2⌋₊ x y := by
    refine (toPoint_density k m (hN m) _ _ _).trans ?_
    change density k (hN m) _ (e (e.symm x)) (e (e.symm y)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have h2 (z : Point k (N m)) : (limit k hN hlim).pos m (e.symm z) = fwd k hN hlim (scaled k z) := by
    rw [pos_eq]
    change fwd k hN hlim (scaled k (e (e.symm z))) = _
    rw [Equiv.apply_symm_apply]
  rwa [h1, h2, h2] at h

include hN hlim in
private theorem approx {x : SquareBridge.E k}
    (hx : x ∈ SquareBridge.Body k 1) : ∃ z : ∀ m, Point k (N m),
      Tendsto (fun m => scaled k (z m)) atTop (𝓝 x) := by
  choose z hz using fun m => covering k (N m) (hN m) x hx
  refine ⟨z, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hz ?_)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hlim)

include hlim in
/-- Two continuous limits of the densities along the same margins agree. -/
theorem kernel_unique {h₁ h₂ : ℝ → SquareBridge.E k → SquareBridge.E k → ℝ}
    (c₁ : ContinuousOn (fun a : ℝ × SquareBridge.E k × SquareBridge.E k => h₁ a.1 a.2.1 a.2.2)
      (Ioi 0 ×ˢ SquareBridge.Body k 1 ×ˢ SquareBridge.Body k 1))
    (c₂ : ContinuousOn (fun a : ℝ × SquareBridge.E k × SquareBridge.E k => h₂ a.1 a.2.1 a.2.2)
      (Ioi 0 ×ˢ SquareBridge.Body k 1 ×ˢ SquareBridge.Body k 1))
    (l₁ : Converges k hN h₁) (l₂ : Converges k hN h₂) {t : ℝ} (ht : 0 < t)
    {x y : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) (hy : y ∈ SquareBridge.Body k 1) :
    h₁ t x y = h₂ t x y := by
  obtain ⟨z,hz⟩ := approx k hN hlim hx
  obtain ⟨w,hw⟩ := approx k hN hlim hy
  have hin : Tendsto (fun m => (t, scaled k (z m), scaled k (w m))) atTop
      (𝓝[Ioi 0 ×ˢ SquareBridge.Body k 1 ×ˢ SquareBridge.Body k 1] (t,x,y)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (hz.prodMk_nhds hw),
      .of_forall fun m => ⟨ht, scaled_mem k (hN m) _, scaled_mem k (hN m) _⟩⟩
  have lim {h : ℝ → SquareBridge.E k → SquareBridge.E k → ℝ}
      (c : ContinuousOn (fun a : ℝ × SquareBridge.E k × SquareBridge.E k => h a.1 a.2.1 a.2.2)
        (Ioi 0 ×ˢ SquareBridge.Body k 1 ×ˢ SquareBridge.Body k 1)) (l : Converges k hN h) :
      Tendsto (fun m => density k (hN m) ⌊t*(N m : ℝ)^2⌋₊ (z m) (w m)) atTop (𝓝 (h t x y)) := by
    have h1 : Tendsto (fun m => h t (scaled k (z m)) (scaled k (w m))) atTop (𝓝 (h t x y)) :=
      (c (t,x,y) ⟨ht,hx,hy⟩).tendsto.comp hin
    have h2 : Tendsto (fun m => density k (hN m) ⌊t*(N m : ℝ)^2⌋₊ (z m) (w m) -
        h t (scaled k (z m)) (scaled k (w m))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [l t ht t ε hε] with m hm
      rw [Real.dist_eq, sub_zero]
      exact hm t ⟨le_rfl,le_rfl⟩ _ _
    simpa using h2.add h1
  exact tendsto_nhds_unique (lim c₁ l₁) (lim c₂ l₂)
end Sequence

/-- **Passage to a continuous kernel.** One continuous kernel on `(0,∞) × B × B` is the limit of
the densities over all margins, uniformly in both endpoints and in all scaled times `t ≥ a`. The
index in `∀ᶠ n` depends on `k`, `a` and `ε`. -/
theorem kernel : ∃ h, LimitKernel k h ∧ ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n),
    ∀ t ≥ a, ∀ x y : Point k n,
      |density k hn ⌊t*(n:ℝ)^2⌋₊ x y - h t (scaled k x) (scaled k y)| < ε := by
  have hN (m : ℕ) : 0 < m+1 := m.succ_pos
  have hlim := tendsto_add_atTop_nat 1
  obtain ⟨C,hC,-⟩ := Cell.theoremA (limit k hN hlim) (labels k hN hlim)
  obtain ⟨q,hq,-⟩ := NeumannKernel.exists_heatKernel (limit k hN hlim).isCompact_body
    (Profile.convex_body _) (Columns.interior_nonempty _) hC.toIsPosDef
  refine ⟨pull k hN hlim q, pull_properties k hN hlim hC.toIsPosDef hq, fun a ha ε hε => ?_⟩
  obtain ⟨m₀,h⟩ := eventually_atTop.1 (pull_tendsto k hN hlim hC hq a ha ε hε)
  filter_upwards [eventually_ge_atTop (m₀+1)] with n hn' hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  exact h m (by omega)

/-- The form used in chapter 74: along every sequence of margins the densities converge to one and
the same kernel, and every continuous limit along a further subsequence is this kernel. -/
theorem kernel_seq : ∃ h, LimitKernel k h ∧ ∀ (N : ℕ → ℕ) (hN : ∀ m, 0 < N m),
    Tendsto N atTop atTop → Converges k hN h ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ h', LimitKernel k h' →
        Converges k (N := fun j => N (φ j)) (fun j => hN (φ j)) h' →
          ∀ t > 0, ∀ x ∈ SquareBridge.Body k 1, ∀ y ∈ SquareBridge.Body k 1, h' t x y = h t x y := by
  obtain ⟨h,hh,hc⟩ := kernel k
  have conv (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop) : Converges k hN h := by
    intro a ha b ε hε
    filter_upwards [hlim.eventually (hc a ha ε hε)] with m hm t ht x y
    exact hm (hN m) t ht.1 x y
  refine ⟨h,hh,fun N hN hlim => ⟨conv N hN hlim, fun φ hφ h' hh' hc' t ht x hx y hy => ?_⟩⟩
  have hl := hlim.comp hφ.tendsto_atTop
  exact kernel_unique k (fun j => hN (φ j)) hl hh'.continuousOn hh.continuousOn hc'
    (conv _ _ hl) ht hx hy

end ReflectedFiber.SquareMesh
