module

public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace ReflectedFiber.Kernel

/-- Uniform subsequence extraction on a compact metric space. The modulus is only required
eventually at each precision, so the individual functions may have jumps. -/
theorem extract_uniformly {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → X → ℝ) {B : ℝ} (hB : ∀ᶠ k in atTop, ∀ x, |f k x| ≤ B)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ x y, dist x y < δ →
      dist (f k x) (f k y) ≤ ε) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ), StrictMono φ ∧ Continuous g ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, dist (f (φ k) x) (g x) < ε := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨id, fun _ => 0, strictMono_id, continuous_const, fun _ _ => .of_forall fun _ x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨d, hd⟩ := exists_dense_seq X
    let : CompactSpace (Icc (-B) B) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hb : ∃ N : ℕ, ∀ k ≥ N, ∀ x, |f k x| ≤ B := eventually_atTop.mp hB
    obtain ⟨N, hN⟩ := hb
    let v (k i : ℕ) : Icc (-B) B :=
      ⟨f (N + k) (d i), abs_le.mp (hN _ (by omega) _)⟩
    obtain ⟨u, ψ, hψ, hu⟩ := CompactSpace.tendsto_subseq v
    let φ (k : ℕ) := N + ψ k
    have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_left (hψ hij) N
    have hpt (i : ℕ) : Tendsto (fun k => f (φ k) (d i)) atTop (𝓝 (u i : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hu i)
    have hc (ε : ℝ) (hε : 0 < ε) :
        ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K, ∀ x, dist (f (φ i) x) (f (φ j) x) < ε := by
      have hε' : 0 < ε / 4 := by positivity
      obtain ⟨δ, hδ, hm⟩ := hmod (ε / 4) hε'
      have cover : (univ : Set X) ⊆ ⋃ i, Metric.ball (d i) δ := by
        intro x _
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hd x) δ hδ
        exact mem_iUnion.mpr ⟨i, hi⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
        (fun i => Metric.ball (d i) δ) (fun _ => Metric.isOpen_ball) cover
      have hfin : ∀ᶠ k in atTop, ∀ i ∈ s, dist (f (φ k) (d i)) (u i : ℝ) < ε / 4 :=
        (eventually_all_finset s).mpr fun i _ => (Metric.tendsto_nhds.mp (hpt i)) _ hε'
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((hφ.tendsto_atTop.eventually hm).and hfin)
      refine ⟨K, fun i hi j hj x => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.mp (hs (mem_univ x))
      obtain ⟨hls, hx⟩ := mem_iUnion.mp hl
      have h1 := (hK i hi).1 x (d l) hx
      have h2 := (hK j hj).1 x (d l) hx
      have h3 := (hK i hi).2 l hls
      have h4 := (hK j hj).2 l hls
      have e₁ := dist_triangle4 (f (φ i) x) (f (φ i) (d l)) (f (φ j) (d l)) (f (φ j) x)
      have e₂ := dist_triangle (f (φ i) (d l)) (u l : ℝ) (f (φ j) (d l))
      rw [dist_comm (f (φ j) (d l)) (f (φ j) x)] at e₁
      rw [dist_comm (u l : ℝ) (f (φ j) (d l))] at e₂
      linarith
    have hlim (x : X) : ∃ g : ℝ, Tendsto (fun k => f (φ k) x) atTop (𝓝 g) :=
      cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨K, hK⟩ := hc ε hε
        exact ⟨K, fun i hi j hj => hK i hi j hj x⟩)
    choose g hg using hlim
    have huni (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k in atTop, ∀ x, dist (f (φ k) x) (g x) < ε := by
      obtain ⟨K, hK⟩ := hc (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop K] with k hk x
      have hh := ((continuous_const.dist continuous_id).continuousAt.tendsto.comp (hg x) :
        Tendsto (fun j => dist (f (φ k) x) (f (φ j) x)) atTop (𝓝 (dist (f (φ k) x) (g x))))
      exact (le_of_tendsto hh ((eventually_ge_atTop K).mono fun j hj => (hK k hk j hj x).le)).trans_lt
        (half_lt_self hε)
    refine ⟨φ, g, hφ, Metric.continuous_iff.mpr fun x ε hε => ?_, huni⟩
    have hε' : 0 < ε / 4 := by positivity
    obtain ⟨δ, hδ, hm⟩ := hmod (ε / 4) hε'
    obtain ⟨k, hmk, huk⟩ := ((hφ.tendsto_atTop.eventually hm).and (huni _ hε')).exists
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have e := dist_triangle4 (g y) (f (φ k) y) (f (φ k) x) (g x)
    rw [dist_comm (g y) (f (φ k) y)] at e
    linarith [hmk y x hy, huk x, huk y]

end ReflectedFiber.Kernel
