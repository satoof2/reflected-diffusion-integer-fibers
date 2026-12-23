module

public import ReflectedFiber.Contracts
public import ReflectedFiber.Spectrum.Cluster.Frame
public import ReflectedFiber.Spectrum.Cluster.Modes
public import ReflectedFiber.Spectrum.Cluster.Uniform
import ReflectedFiber.Columns
import ReflectedFiber.NeumannKernel
import ReflectedFiber.NeumannSobolev.Density
import ReflectedFiber.Profile
import ReflectedFiber.Spectrum

/-!
# Convergence of the projection kernels of whole clusters

The section "Multiplicity and cancellation" of `paper/spectra.tex`. For an interval `(a, b)` with
endpoints off the spectrum, the discrete projection kernel converges uniformly in both endpoints
(`ClusterLimit`). The eigenvalues in the interval may be multiple, and a multiple
eigenvalue may split at finite `L`.

* `exists_subseq_cluster`: convergence along some subsequence of every family.
* `clusterLimit`: convergence of the full sequence.
* `spectral_of_kernel`: the field `spectral` of `Main.Inputs`.

**The results are conditional** on two explicit arguments, `KernelLimit` and the
convergence of the eigenvalues.

## Difference from the paper

The eigenspace of a limit is identified by the semigroup at time one, `S₁ W = exp (-β) W`, which
comes with the uniform convergence. The resolvent limit and the energy inequalities are not used.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Spectrum

open Body

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} {β : ℕ → ℝ} {u : ℕ → S.V → ℝ}

/-- **Convergence on a subsequence.** The modes in the cluster are extracted together. Their limits
form a frame of the whole cluster of eigenspaces, whose projection kernel does not depend on the
extraction. -/
theorem exists_subseq_cluster (hC : IsPosDef C) (hq : IsHeatKernel S.body C q)
    (hk : KernelLimit S q) (hs : IsSpectrum S.body C β u)
    (he : ∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) {a b : ℝ}
    (hab : ∀ i, β i ≠ a ∧ β i ≠ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop, ∀ z w : F.State (φ k),
      |F.clusterKernel (φ k) a b z w -
        Body.clusterKernel β u a b (S.pos (φ k) z) (S.pos (φ k) w)| < ε := by
  classical
  have hK := S.isCompact_body
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  obtain ⟨N, hN, hrank⟩ := eventually_cluster_ranks (F := F) hs.tendsto
    (fun i => ⟨eventual_dimension S i, he i⟩) hab
  obtain ⟨φ, hφ, v, hv⟩ :=
    exists_strong_subseq S (fun i k => mode F k i) (fun i => exists_bound_mode (he i)) N
  have hφt := hφ.tendsto_atTop
  have hμ := Compact.measureLimit (S.subseq φ hφ)
  have hrank := hφt.eventually hrank
  have hkφ : KernelLimit (S.subseq φ hφ) q := fun b hb ε hε => hφt.eventually (hk b hb ε hε)
  let ι := {i : Fin N // a < β i ∧ β i < b}
  have hr : Function.Injective fun i : ι => (i.1 : ℕ) :=
    Fin.val_injective.comp Subtype.val_injective
  -- continuous representatives of the limits
  have hW (i : ι) : ∃ W : S.V → ℝ, Continuous W ∧ v i =ᵐ[vol S.body] W ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |mode F (φ k) i z - W (S.pos (φ k) z)| < ε) ∧
      ∀ x ∈ S.body, heatOp S.body q 1 W x = Real.exp (-β i) * W x :=
    eigenfunction_uniform (S := S.subseq φ hφ) hq hkφ
      (Compact.Strong.weak hμ (hv i i.1.2)) ((he i).comp hφt)
      (hrank.mono fun k hk => mulVec_mode (i.1.2.trans hk.1))
  choose W hWc hWv hWu hWe using hW
  -- they are orthonormal
  have ho (i j : ι) : ∫ x, W i x * W j x ∂vol S.body = if i = j then 1 else 0 := by
    have h1 := Compact.Strong.tendsto_inner hμ (hv i i.1.2) (hv j j.1.2)
    have h2 : Tendsto (fun k => F.inner (φ k) (mode F (φ k) i) (mode F (φ k) j)) atTop
        (𝓝 (if i = j then 1 else 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hrank] with k hk
      rw [inner_mode (i.1.2.trans hk.1) (j.1.2.trans hk.1)]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left (congrArg (fun i : ι => (i.1 : ℕ)) h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hr h')]
    rw [← tendsto_nhds_unique h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hWv i, hWv j] with x h3 h4
    rw [h3, h4]
  -- they are orthogonal to the eigenfunctions outside the cluster
  have h0 (i : ι) (l : ℕ) (hl : l ∉ range fun i : ι => (i.1 : ℕ)) :
      ∫ x, W i x * u l x ∂vol S.body = 0 := by
    refine coeff_eq_zero hK hi hC hq hs (hWc i).continuousOn (hWe i) fun h => hl ?_
    have hw : a < β l ∧ β l < b := h ▸ i.2
    exact ⟨⟨⟨l, hN l hw.1 hw.2⟩, hw⟩, rfl⟩
  have hframe {x y : S.V} (hx : x ∈ S.body) (hy : y ∈ S.body) :
      ∑ i, W i x * W i y = Body.clusterKernel β u a b x y := by
    rw [sum_mul_eq_of_frame hK hc hi hs hr (fun i => (hWc i).continuousOn) ho h0 hx hy,
      continuum_clusterKernel_eq_sum u hN, ← Finset.sum_filter,
      ← Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  -- a common bound of the finitely many limits
  choose R hR using fun i => hK.exists_bound_of_continuousOn (hWc i).continuousOn
  have hRM (i : ι) : R i ≤ ∑ j, |R j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |R j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hsum := eventually_projection_sum (Z := fun k => F.State (φ k))
    (fun k z => S.pos (φ k) z) W (fun k i z => mode F (φ k) i z)
    (Finset.sum_nonneg fun j _ => abs_nonneg (R j))
    (fun k i z => (hR i _ (S.pos_mem_body _ z)).trans (hRM i))
    (fun δ hδ => Filter.eventually_all.2 fun i => hWu i δ hδ) hε
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hsum, hrank] with k h1 h2 z w
  rw [discrete_clusterKernel_eq_sum_mode hN h2.1 h2.2,
    ← hframe (S.pos_mem_body _ z) (S.pos_mem_body _ w)]
  exact h1 z w

/-- **Theorem C, projections.** The kernels of the projections onto whole clusters converge
uniformly in both endpoints. The arguments are the kernel limit for one heat kernel and
the convergence of the eigenvalues. -/
theorem clusterLimit (hC : IsPosDef C) (hq : IsHeatKernel S.body C q) (hk : KernelLimit S q)
    (hs : IsSpectrum S.body C β u)
    (he : ∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) : ClusterLimit S β u := by
  intro a b hab ε hε
  by_contra hbad
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hbad)
  have hφt := hφ.tendsto_atTop
  obtain ⟨ψ, -, hψ⟩ := exists_subseq_cluster (S.subseq φ hφ) hC hq
    (fun b hb ε hε => hφt.eventually (hk b hb ε hε)) hs (fun i => (he i).comp hφt) hab hε
  obtain ⟨k, hk⟩ := hψ.exists
  exact h (ψ k) hk

/-- **The field `spectral` of `Main.Inputs`.** The heat kernel is supplied by Neumann, so only
the statements of Kernel and spectral convergence remain as arguments. -/
theorem spectral_of_kernel (hC : IsPosDef C)
    (hk : ∀ q, IsHeatKernel S.body C q → KernelLimit S q)
    (he : ∀ β u, IsSpectrum S.body C β u →
      ∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) :
    ∀ β u, IsSpectrum S.body C β u →
      (∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) ∧ ClusterLimit S β u := by
  intro β u hs
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel_of_smoothDense S.isCompact_body hc hi hC
    (Neumann.smoothDense S.isCompact_body hc hi)
  exact ⟨he β u hs, clusterLimit S hC hq (hk q hq) hs (he β u hs)⟩

end ReflectedFiber.Spectrum
