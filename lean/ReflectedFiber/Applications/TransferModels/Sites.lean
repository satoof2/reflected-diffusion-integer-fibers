import ReflectedFiber.Applications.TransferModels.LimitBody
import ReflectedFiber.Applications.Clocks.Poisson
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Particles transferred on a graph

Chapter 48 (`paper/special.tex`, "Particles transferred on a graph"). There are `r ≥ 2` sites and a
connected simple graph `G` on them. One particle is moved along an oriented edge, each oriented edge
being proposed with probability `p = 1 / (4 |E|)`.

* `siteData_prob`: the proposal probability.
* `reachable`: a particle is routed along a path of the graph; the fibers are connected.
* `exists_limit`: the limit body is the simplex, `V` is the space of vectors with sum zero, and the
  coefficient on `V` is `p` times the graph Laplacian. No hypothesis other than connectivity of `G`.
* `complete_apply`: on the complete graph the coefficient is `1 / (2 (r - 1))`.
* `exists_unequal_eigenvalues`: on every other connected graph there are two different eigenvalues;
  `path_ne_top` is the case of a path with `r ≥ 3`.
* `conormal_apply`, `conormal_neg_iff`: the push at the face `x_i = 0` is a positive multiple of
  `L_G e_i`. Its negative components are exactly the neighbors of `i`.
* `rateOne_eq`, `hasSum_rateOne`: the chain in which every oriented edge rings at rate one.
-/

noncomputable section

open Finset Filter Set Topology Matrix
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels.Sites

open ReflectedFiber.Columns ReflectedFiber.Consequences

section Transfer

variable {r : ℕ}

/-- One particle moves from `j` to `i`. -/
def transfer (i j : Fin r) : Fin r → ℤ := Pi.single i 1 - Pi.single j 1

theorem transfer_apply (i j k : Fin r) :
    transfer i j k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  simp [transfer, Pi.single_apply]

theorem transfer_self (i : Fin r) : transfer i i = 0 := sub_self _

theorem neg_transfer (i j : Fin r) : -transfer i j = transfer j i := neg_sub _ _

theorem transfer_eq {i j k l : Fin r} (h : i ≠ j) (e : transfer i j = transfer k l) :
    i = k ∧ j = l := by
  have h1 := congrFun e i
  have h2 := congrFun e j
  simp only [transfer_apply] at h1 h2
  constructor
  · by_contra hk
    simp only [h, hk, ite_true, ite_false] at h1
    split_ifs at h1 <;> omega
  · by_contra hl
    simp only [h.symm, hl, ite_true, ite_false] at h2
    split_ifs at h2 <;> omega

theorem sum_transfer (i j : Fin r) : ∑ k, transfer i j k = 0 := by
  simp [transfer, sum_sub_distrib]

variable (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]

/-- One orientation of every edge. -/
def pairs : Finset (Fin r × Fin r) := univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

theorem mem_pairs {e : Fin r × Fin r} : e ∈ pairs G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by simp [pairs]

theorem transfer_injOn : Set.InjOn (fun e : Fin r × Fin r => transfer e.1 e.2) (pairs G) := by
  intro e he f _ h
  obtain ⟨h1, h2⟩ := transfer_eq ((mem_pairs G).1 he).1.ne h
  exact Prod.ext h1 h2

theorem card_pairs : (pairs G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · intro e he
    simpa using ((mem_pairs G).1 he).2
  · rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h
    have h1 := ((mem_pairs G).1 h1).1
    have h2 := ((mem_pairs G).1 h2).1
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1 (not_lt.2 h2.le)
  · intro s
    induction s with
    | h a b =>
      intro h
      have h : G.Adj a b := by simpa using h
      rcases lt_or_gt_of_ne h.ne with hab | hab
      · exact ⟨(a, b), (mem_pairs G).2 ⟨hab, h⟩, rfl⟩
      · exact ⟨(b, a), (mem_pairs G).2 ⟨hab, h.symm⟩, Sym2.eq_swap⟩

omit [DecidableRel G.Adj] in
theorem exists_adj (hG : G.Connected) (hr : 2 ≤ r) (i : Fin r) : ∃ j, G.Adj i j := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨p⟩ := hG.preconnected i j
  cases p with
  | nil => exact absurd rfl hj
  | cons h _ => exact ⟨_, h⟩

/-- The combinatorial graph Laplacian: the degree matrix minus the adjacency matrix. This is
`SimpleGraph.lapMatrix` of mathlib, a module which is not part of the shared build. -/
def laplacian : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun i => (G.degree i : ℝ)) - Matrix.of fun i j => if G.Adj i j then 1 else 0

theorem laplacian_mulVec (v : Fin r → ℝ) (i : Fin r) :
    (laplacian G *ᵥ v) i = G.degree i * v i - ∑ j ∈ G.neighborFinset i, v j := by
  rw [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    SimpleGraph.neighborFinset_eq_filter, sum_filter]
  simp [Matrix.mulVec, dotProduct]

theorem laplacian_mulVec' (v : Fin r → ℝ) (i : Fin r) :
    (laplacian G *ᵥ v) i = ∑ j ∈ G.neighborFinset i, (v i - v j) := by
  rw [laplacian_mulVec, sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul]

/-- The quadratic form of the Laplacian. -/
theorem laplacian_quadratic (v : Fin r → ℝ) : v ⬝ᵥ (laplacian G *ᵥ v) =
    (∑ i, ∑ j, if G.Adj i j then (v i - v j) ^ 2 else 0) / 2 := by
  have h1 : v ⬝ᵥ (laplacian G *ᵥ v) =
      ∑ i, ∑ j, if G.Adj i j then v i * (v i - v j) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [laplacian_mulVec', SimpleGraph.neighborFinset_eq_filter, sum_filter, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have h2 : ∑ i, ∑ j, (if G.Adj i j then v i * (v i - v j) else 0) =
      ∑ i, ∑ j, if G.Adj i j then v j * (v j - v i) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm]
  rw [eq_div_iff two_ne_zero, mul_two, h1]
  nth_rewrite 2 [h2]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem pairs_nonempty (hG : G.Connected) (hr : 2 ≤ r) : (pairs G).Nonempty := by
  obtain ⟨j, h⟩ := exists_adj G hG hr ⟨0, by omega⟩
  rcases lt_or_gt_of_ne h.ne with hab | hab
  · exact ⟨(_, j), (mem_pairs G).2 ⟨hab, h⟩⟩
  · exact ⟨(j, _), (mem_pairs G).2 ⟨hab, h.symm⟩⟩

variable (hG : G.Connected) (hr : 2 ≤ r)

/-- The matrix is the total number of particles, the moves are the transfers along edges. -/
def siteData : MoveData 1 r where
  A := Matrix.of fun _ _ => 1
  moves := (pairs G).image fun e => transfer e.1 e.2
  moves_nonempty := (pairs_nonempty G hG hr).image _
  ne_zero := by
    intro g hg h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hg
    have := congrFun h e.1
    simp [transfer_apply, ((mem_pairs G).1 he).1.ne] at this
  mulVec_eq_zero := by
    intro g hg
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hg
    funext k
    simpa [Matrix.mulVec, dotProduct] using sum_transfer e.1 e.2
  neg_notMem := by
    intro g hg h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨f, hf, h⟩ := Finset.mem_image.1 h
    have he := ((mem_pairs G).1 he).1
    have hf := ((mem_pairs G).1 hf).1
    rw [neg_transfer] at h
    obtain ⟨h1, h2⟩ := transfer_eq hf.ne h
    rw [h1, h2] at hf
    exact absurd he (not_lt.2 hf.le)

theorem siteData_s : (siteData G hG hr).s = G.edgeFinset.card := by
  rw [MoveData.s, siteData, Finset.card_image_of_injOn (transfer_injOn G), card_pairs]

/-- Each signed transfer is proposed with probability `1 / (4 |E|)`. -/
theorem siteData_prob : (siteData G hG hr).prob = 1 / (4 * (G.edgeFinset.card : ℝ)) := by
  rw [MoveData.prob, siteData_s]

variable {G hG hr}

theorem mem_fiber {L : ℤ} {z : Fin r → ℤ} :
    z ∈ (siteData G hG hr).fiber (fun _ => L) ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i = L := by
  simp [MoveData.mem_fiber, siteData, funext_iff, Matrix.mulVec, dotProduct]

theorem move_mem {i j : Fin r} (h : G.Adj i j) :
    transfer i j ∈ (siteData G hG hr).moves ∨ transfer j i ∈ (siteData G hG hr).moves := by
  rcases lt_or_gt_of_ne h.ne with hij | hij
  · exact .inl (Finset.mem_image.2 ⟨(i, j), (mem_pairs G).2 ⟨hij, h⟩, rfl⟩)
  · exact .inr (Finset.mem_image.2 ⟨(j, i), (mem_pairs G).2 ⟨hij, h.symm⟩, rfl⟩)

theorem add_transfer_mem {L : ℤ} {z : Fin r → ℤ} (hz : z ∈ (siteData G hG hr).fiber fun _ => L)
    {i j : Fin r} (h : 1 ≤ z j) : z + transfer i j ∈ (siteData G hG hr).fiber fun _ => L := by
  rw [mem_fiber] at hz ⊢
  refine ⟨fun k => ?_, ?_⟩
  · have := hz.1 k
    simp only [Pi.add_apply, transfer_apply]
    split_ifs with h1 h2 h2 <;> subst_vars <;> omega
  · simp only [Pi.add_apply, sum_add_distrib, sum_transfer, hz.2, add_zero]

/-- A particle is routed along a path from a surplus site. No intermediate site has to be occupied
at the start. -/
theorem reachable_walk {L : ℤ} {i j : Fin r} (p : G.Walk i j) :
    ∀ (z : (siteData G hG hr).fiber fun _ => L) (hi : 1 ≤ z.1 i),
      ((siteData G hG hr).fiberGraph fun _ => L).Reachable z ⟨_, add_transfer_mem (i := j) z.2 hi⟩ := by
  induction p with
  | nil =>
    intro z hi
    convert SimpleGraph.Reachable.refl z using 1
    exact Subtype.ext (by simp [transfer_self])
  | @cons i k j h p ih =>
    intro z hi
    let z₁ : (siteData G hG hr).fiber fun _ => L := ⟨_, add_transfer_mem (i := k) z.2 hi⟩
    have h1 : ((siteData G hG hr).fiberGraph fun _ => L).Adj z z₁ := by
      rw [MoveData.fiberGraph_adj]
      have e1 : z₁.1 - z.1 = transfer k i := add_sub_cancel_left _ _
      have e2 : z.1 - z₁.1 = transfer i k := by rw [← neg_sub, e1, neg_transfer]
      rw [e1, e2]
      exact move_mem h.symm
    have h2 : 1 ≤ z₁.1 k := by
      have := (mem_fiber.1 z.2).1 k
      change 1 ≤ z.1 k + transfer k i k
      simp only [transfer_apply, ite_true, h.ne.symm, ite_false]
      omega
    have h3 := ih z₁ h2
    have h4 : (⟨_, add_transfer_mem (i := j) z₁.2 h2⟩ : (siteData G hG hr).fiber fun _ => L) =
        ⟨_, add_transfer_mem (i := j) z.2 hi⟩ := Subtype.ext (by
      change z.1 + transfer k i + transfer j k = z.1 + transfer j i
      simp only [transfer]
      abel)
    rw [h4] at h3
    exact h1.reachable.trans h3

/-- **Connectivity** of every simplex of occupations. -/
theorem reachable {L : ℤ} (z w : (siteData G hG hr).fiber fun _ => L) :
    ((siteData G hG hr).fiberGraph fun _ => L).Reachable z w := by
  let o : Fin r := ⟨0, by omega⟩
  have key : ∀ (N : ℕ) (z : (siteData G hG hr).fiber fun _ => L), (L - z.1 o).toNat = N →
      ∃ w : (siteData G hG hr).fiber fun _ => L, w.1 = Pi.single o L ∧
        ((siteData G hG hr).fiberGraph fun _ => L).Reachable z w := by
    intro N
    induction N with
    | zero =>
      intro z hz
      obtain ⟨h0, hs⟩ := mem_fiber.1 z.2
      have h1 := single_le_sum (f := z.1) (fun i _ => h0 i) (Finset.mem_univ o)
      have h2 : z.1 o = L := by omega
      refine ⟨z, funext fun i => ?_, .refl _⟩
      by_cases hi : i = o
      · subst hi; simpa using h2
      · have h3 : z.1 o + z.1 i ≤ ∑ i, z.1 i := by
          rw [← Finset.sum_pair (Ne.symm hi)]
          exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
        have := h0 i
        rw [Pi.single_eq_of_ne hi]
        omega
    | succ N ih =>
      intro z hz
      obtain ⟨h0, hs⟩ := mem_fiber.1 z.2
      obtain ⟨i, hi, hi1⟩ : ∃ i, i ≠ o ∧ 1 ≤ z.1 i := by
        by_contra! h
        have : ∑ i, z.1 i = z.1 o := Finset.sum_eq_single o
          (fun i _ hi => by have := h i hi; have := h0 i; omega) (by simp)
        omega
      obtain ⟨p⟩ := hG.preconnected i o
      have h1 := reachable_walk p z hi1
      obtain ⟨w, hw, h2⟩ := ih ⟨_, add_transfer_mem (i := o) z.2 hi1⟩ (by
        change (L - (z.1 o + transfer o i o)).toNat = N
        simp only [transfer_apply, ite_true, hi.symm, ite_false]
        omega)
      exact ⟨w, hw, h1.trans h2⟩
  obtain ⟨a, ha, h1⟩ := key _ z rfl
  obtain ⟨b, hb, h2⟩ := key _ w rfl
  have : a = b := Subtype.ext (ha.trans hb.symm)
  exact h1.trans (this ▸ h2.symm)

variable (G hG hr)

/-- The occupations of `r` sites by `L` particles, for every `L ≥ 1`. -/
def family : FiberFamily (siteData G hG hr) :=
  .ofAllScales (fun L _ => (L : ℤ))
    (fun L _ => (Set.finite_Icc (0 : Fin r → ℤ) fun _ => (L : ℤ)).subset fun z hz => by
      obtain ⟨h0, hs⟩ := mem_fiber.1 hz
      exact ⟨h0, fun i => (single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)).trans hs.le⟩)
    (fun L _ => ⟨Pi.single ⟨0, by omega⟩ (L : ℤ), mem_fiber.2 ⟨fun i => by
      by_cases h : i = ⟨0, by omega⟩
      · subst h; simp
      · rw [Pi.single_eq_of_ne h], by simp⟩⟩)
    fun _ _ => reachable

/-- The barycenter of the simplex. -/
def center (r : ℕ) : E r := WithLp.toLp 2 fun _ => 1 / (r : ℝ)

theorem rowSum_siteData (x : E r) (k : Fin 1) : rowSum (siteData G hG hr) x k = ∑ j, x j := by
  simp [rowSum, siteData]

theorem approx : Approx (family G hG hr) (fun _ => 1) (fun _ => center r) (center r) := by
  have h0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  refine ⟨fun j => by simp [siteData], fun j => by simp [center], fun j _ => ?_,
    tendsto_const_nhds, .of_forall fun k i => ?_⟩
  · change 0 < 1 / (r : ℝ)
    positivity
  · rw [rowSum_siteData]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ∑ j, center r j = 1 := by
      simp only [center, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h1]
    change 1 = (((k + 1 : ℕ) : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    rw [Int.cast_natCast, div_self hk]

/-- `∑ (v_i - v_j) (e_i - e_j)` over the edges is `L_G v`. -/
theorem sum_moves (v : Fin r → ℝ) (i : Fin r) :
    ∑ e ∈ pairs G, (v e.1 - v e.2) * (transfer e.1 e.2 i : ℝ) = (laplacian G *ᵥ v) i := by
  have hs (f : Fin r × Fin r → ℝ) : ∑ e ∈ pairs G, f e =
      ∑ a, ∑ b, if a < b ∧ G.Adj a b then f (a, b) else 0 := by
    rw [pairs, sum_filter, Fintype.sum_prod_type]
  rw [hs, laplacian_mulVec']
  have e1 : ∀ a b : Fin r, (if a < b ∧ G.Adj a b then (v a - v b) * (transfer a b i : ℝ) else 0) =
      (if i = a then (if a < b ∧ G.Adj a b then v a - v b else 0) else 0) +
        (if i = b then (if a < b ∧ G.Adj a b then v b - v a else 0) else 0) := by
    intro a b
    rw [transfer_apply]
    split_ifs <;> push_cast <;> ring
  simp only [e1, sum_add_distrib]
  rw [show (∑ a, ∑ b, if i = a then (if a < b ∧ G.Adj a b then v a - v b else 0) else 0) =
      ∑ b, if i < b ∧ G.Adj i b then v i - v b else 0 by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by simp]
  rw [show (∑ a, ∑ b, if i = b then (if a < b ∧ G.Adj a b then v b - v a else 0) else 0) =
      ∑ a, if a < i ∧ G.Adj a i then v i - v a else 0 from sum_congr rfl fun a _ => by simp]
  rw [← sum_add_distrib, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : G.Adj i b
  · rcases lt_or_gt_of_ne h.ne with hib | hib
    · simp [h, h.symm, hib, hib.le]
    · simp [h, h.symm, hib, hib.le]
  · simp [h, mt G.adj_symm h]

theorem inner_transfer (v : E r) (i j : Fin r) : ⟪v, toE (transfer i j)⟫ = v i - v j := by
  simp [PiLp.inner_apply, transfer_apply, sub_mul, sum_sub_distrib]

/-- The limiting problem of the transfer walk: the simplex, its space, the coefficient `C`, and the
statement that `C` is the matrix of Theorem A. -/
structure IsLimit (S : ScalingLimit (family G hG hr)) (C : S.V →L[ℝ] S.V) : Prop where
  body : S.K = {x | (∀ j, 0 ≤ 1 / (r : ℝ) + x j) ∧ ∑ j, x j = 0}
  mem_V : ∀ v : E r, v ∈ S.V ↔ ∑ j, v j = 0
  isPosDef : Body.IsPosDef C
  /-- **The coefficient is `p L_G`.** -/
  coefficient : ∀ (v : S.V) i, (C v : E r) i =
    1 / (4 * (G.edgeFinset.card : ℝ)) * (laplacian G *ᵥ (v : E r).ofLp) i
  effective : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Λ : BoundedLabels ((family G hG hr).subseq φ hφ)), IsEffective (S.subseq φ hφ) Λ C
  /-- Points with one empty site lie on smooth faces. -/
  face : ∀ (x₀ : S.V) (i : Fin r), 1 / (r : ℝ) + (x₀ : E r) i = 0 →
    (∀ j ≠ i, 0 < 1 / (r : ℝ) + (x₀ : E r) j) →
      Reflection.IsSmoothFace S.body x₀ (coordNormal S i)

theorem exists_limit : ∃ (S : ScalingLimit (family G hG hr)) (C : S.V →L[ℝ] S.V),
    IsLimit G hG hr S C := by
  have h := approx G hG hr
  obtain ⟨S, hK, hoff⟩ := h.exists_scalingLimit
  obtain ⟨C, hpos, hC, heff⟩ := h.exists_operator hK
  have hV (v : E r) : v ∈ S.V ↔ ∑ j, v j = 0 := by
    rw [h.mem_V_iff hK]
    exact ⟨fun hv => (rowSum_siteData G hG hr v 0).symm.trans (hv 0),
      fun hv k => (rowSum_siteData G hG hr v k).trans hv⟩
  refine ⟨S, C, ?_, hV, hpos, fun v i => ?_, heff, fun x₀ i h0 h1 => ?_⟩
  · ext x
    rw [Approx.mem_K_iff hK]
    have e (k : Fin 1) : rowSum (siteData G hG hr) (center r + x) k =
        rowSum (siteData G hG hr) (center r) k ↔ ∑ j, x j = 0 := by
      rw [rowSum_add, add_eq_left, rowSum_siteData]
    exact and_congr Iff.rfl ((forall_congr' e).trans (forall_const _))
  · rw [hC, siteData_prob, PiLp.smul_apply, smul_eq_mul, ← sum_moves]
    congr 1
    have hm : (siteData G hG hr).moves = (pairs G).image fun e => transfer e.1 e.2 := rfl
    rw [hm, Finset.sum_image (transfer_injOn G), WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_congr rfl fun e _ => by
      rw [PiLp.smul_apply, smul_eq_mul, inner_transfer, toE_apply]
  · refine h.isSmoothFace hK hoff (fun hf => ?_) h0 fun j _ hj => h1 j hj
    obtain ⟨j, hj⟩ := exists_adj G hG hr i
    have := hf (toE (transfer i j)) fun k => by
      rw [rowSum_siteData]
      simp only [toE_apply]
      exact_mod_cast sum_transfer i j
    simp [transfer_apply, hj.ne] at this

section Consequences

variable {G hG hr} {S : ScalingLimit (family G hG hr)} {C : S.V →L[ℝ] S.V}
  (h : IsLimit G hG hr S C)
include h

/-- The quadratic form is `p ∑ (v_i - v_j)²` over the edges. -/
theorem IsLimit.quadratic (v : S.V) : ⟪C v, v⟫ =
    1 / (4 * (G.edgeFinset.card : ℝ)) *
      ((∑ i, ∑ j, if G.Adj i j then ((v : E r) i - (v : E r) j) ^ 2 else 0) / 2) := by
  rw [← laplacian_quadratic, Submodule.coe_inner, PiLp.inner_apply, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h.coefficient]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The coefficient is a scalar only on the complete graph. -/
theorem IsLimit.eq_top_of_scalar {c : ℝ} (hc : ∀ v, C v = c • v) : G = ⊤ := by
  have hp : 0 < 1 / (4 * (G.edgeFinset.card : ℝ)) := by
    rw [← siteData_prob G hG hr]; exact MoveData.prob_pos _
  have key (i j k : Fin r) (hki : k ≠ i) (hkj : k ≠ j) : G.Adj k i ↔ G.Adj k j := by
    let v : S.V := ⟨toE (transfer i j), (h.mem_V _).2 (by
      simp only [toE_apply]; exact_mod_cast sum_transfer i j)⟩
    have h1 := h.coefficient v k
    rw [hc, Submodule.coe_smul, PiLp.smul_apply, laplacian_mulVec] at h1
    have h2 (a : Fin r) : (v : E r).ofLp a = (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
      change ((transfer i j a : ℤ) : ℝ) = _
      rw [transfer_apply]; push_cast; rfl
    simp only [h2, hki, hkj, ite_false, sub_zero, smul_zero, mul_zero, zero_sub, sum_sub_distrib,
      sum_ite_eq', SimpleGraph.mem_neighborFinset] at h1
    have h3 := (mul_eq_zero.1 h1.symm).resolve_left hp.ne'
    by_cases h4 : G.Adj k i <;> by_cases h5 : G.Adj k j <;> simp [h4, h5] at h3 ⊢
  ext i j
  rw [SimpleGraph.top_adj]
  refine ⟨fun h => h.ne, fun hij => ?_⟩
  obtain ⟨k, hk⟩ := exists_adj G hG hr i
  by_cases hkj : k = j
  · exact hkj ▸ hk
  · exact (key k j i hk.ne hij).1 hk

/-- **A different reflection law on the same simplex.** On a connected graph which is not complete the
coefficient has two different eigenvalues. -/
theorem IsLimit.exists_unequal_eigenvalues (hne : G ≠ ⊤) :
    ∃ (a b : ℝ) (v w : S.V), a ≠ b ∧ v ≠ 0 ∧ w ≠ 0 ∧ C v = a • v ∧ C w = b • w := by
  have hs : (C : S.V →ₗ[ℝ] S.V).IsSymmetric := fun v w => h.isPosDef.symm v w
  let B := hs.eigenvectorBasis rfl
  have hB (i) : C (B i) = hs.eigenvalues rfl i • B i := hs.apply_eigenvectorBasis rfl i
  by_contra hall
  have heq (i j) : hs.eigenvalues rfl i = hs.eigenvalues rfl j := by
    by_contra hij
    exact hall ⟨_, _, B i, B j, hij, B.orthonormal.ne_zero i, B.orthonormal.ne_zero j, hB i, hB j⟩
  let i₀ : Fin (Module.finrank ℝ S.V) := ⟨0, S.finrank_V_pos⟩
  refine hne (h.eq_top_of_scalar (c := hs.eigenvalues rfl i₀) fun v => ?_)
  have : (C : S.V →ₗ[ℝ] S.V) = hs.eigenvalues rfl i₀ • LinearMap.id :=
    B.toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis]
      exact (hB i).trans (by rw [heq i i₀]; rfl)
  exact LinearMap.congr_fun this v

/-! ### Reflection -/

omit h in
theorem laplacian_congr {x y : Fin r → ℝ} (hxy : ∀ a b, x a - y a = x b - y b) :
    laplacian G *ᵥ x = laplacian G *ᵥ y := by
  funext i
  rw [laplacian_mulVec', laplacian_mulVec']
  exact sum_congr rfl fun a _ => by linarith [hxy i a]

/-- **The push at the face `x_i = 0`** is a positive multiple of `L_G e_i`. -/
theorem IsLimit.conormal_apply (i : Fin r) : ∃ c : ℝ, 0 < c ∧
    ∀ j, (C (coordNormal S i) : E r) j = c * (laplacian G *ᵥ Pi.single i 1) j := by
  let u := S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ))
  have hconst (a b : Fin r) : (u : E r) a - (EuclideanSpace.single i (1 : ℝ) : E r) a =
      (u : E r) b - (EuclideanSpace.single i (1 : ℝ) : E r) b := by
    have hm : toE (transfer a b) ∈ S.V := (h.mem_V _).2 (by
      simp only [toE_apply]; exact_mod_cast sum_transfer a b)
    have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := S.V) ⟨_, hm⟩
      (EuclideanSpace.single i (1 : ℝ))
    have h2 : ⟪(u : E r), toE (transfer a b)⟫ =
        ⟪(EuclideanSpace.single i (1 : ℝ) : E r), toE (transfer a b)⟫ := h1
    rw [inner_transfer, inner_transfer] at h2
    linarith
  have hu : u ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := exists_adj G hG hr i
    have := hconst i j
    rw [h0] at this
    simp [hj.ne.symm] at this
  have hp : 0 < 1 / (4 * (G.edgeFinset.card : ℝ)) := by
    rw [← siteData_prob G hG hr]; exact MoveData.prob_pos _
  refine ⟨1 / (4 * (G.edgeFinset.card : ℝ)) * ‖u‖⁻¹,
    mul_pos hp (inv_pos.2 (norm_pos_iff.2 hu)), fun j => ?_⟩
  rw [h.coefficient, mul_assoc]
  congr 1
  have e : ((coordNormal S i : S.V) : E r).ofLp = ‖u‖⁻¹ • (u : E r).ofLp := rfl
  rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine congrFun (laplacian_congr (G := G) fun a b => ?_) j
  have := hconst a b
  simpa [Pi.single_apply] using this

/-- **The negative components of the push are exactly the neighbors of the empty site.** -/
theorem IsLimit.conormal_neg_iff (i j : Fin r) :
    (C (coordNormal S i) : E r) j < 0 ↔ G.Adj i j := by
  obtain ⟨c, hc, h1⟩ := h.conormal_apply i
  have h2 (t : ℝ) : c * t < 0 ↔ t < 0 := by
    rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hc]
  rw [h1, h2, laplacian_mulVec]
  simp only [Pi.single_apply, sum_ite_eq', SimpleGraph.mem_neighborFinset]
  by_cases hji : j = i
  · subst hji
    simp
  · by_cases ha : G.Adj j i
    · simp [hji, ha, ha.symm]
    · simp [hji, ha, mt G.adj_symm ha]

end Consequences

/-! ### Complete graphs and paths -/

/-- **On the complete graph** the eigenvalue on the tangent space is `r p = 1 / (2 (r - 1))`. -/
theorem complete_apply (hG : (⊤ : SimpleGraph (Fin r)).Connected) (hr : 2 ≤ r)
    {S : ScalingLimit (family ⊤ hG hr)} {C : S.V →L[ℝ] S.V} (h : IsLimit ⊤ hG hr S C) (v : S.V) :
    C v = (1 / (2 * ((r : ℝ) - 1))) • v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hcard : ((⊤ : SimpleGraph (Fin r)).edgeFinset.card : ℝ) = r * (r - 1) / 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
  have hsum := (h.mem_V v).1 v.2
  have hlap : (laplacian (⊤ : SimpleGraph (Fin r)) *ᵥ (v : E r).ofLp) i = r * (v : E r) i := by
    rw [laplacian_mulVec', SimpleGraph.neighborFinset_eq_filter, sum_filter]
    have : ∀ a, (if (⊤ : SimpleGraph (Fin r)).Adj i a then (v : E r) i - (v : E r) a else 0) =
        (v : E r) i - (v : E r) a := by
      intro a
      by_cases ha : i = a
      · subst ha; simp
      · simp [ha]
    simp only [this, sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_zero]
  rw [h.coefficient, hlap, hcard, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
  have h3 : (r : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (r : ℝ) ≠ 0 := by linarith
  field_simp
  ring

end Transfer

section Path

/-- The path on `r` sites: consecutive sites are adjacent. -/
def path (r : ℕ) : SimpleGraph (Fin r) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance (r : ℕ) : DecidableRel (path r).Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

theorem path_connected {r : ℕ} (hr : 2 ≤ r) : (path r).Connected := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have key : ∀ (k : ℕ) (hk : k < r), (path r).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => .refl _
    | succ k ih =>
      intro hk
      have h : (path r).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := .inl rfl
      exact (ih (by omega)).trans h.reachable
  exact ⟨fun i j => (key i i.2).symm.trans (key j j.2)⟩

/-- A path with at least three sites is not complete. -/
theorem path_ne_top {r : ℕ} (hr : 3 ≤ r) : path r ≠ ⊤ := by
  intro h
  have h1 : (path r).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    rw [h, SimpleGraph.top_adj]
    simp
  change 0 + 1 = 2 ∨ 2 + 1 = 0 at h1
  omega

end Path

/-! ### Oriented edges ringing at rate one -/

section Rate

variable {m n : ℕ} (D : MoveData m n) {b : Fin m → ℤ}

open Classical in
/-- The generator of the continuous-time chain in which every signed move rings at rate one. A
transfer from an empty site is attempted and rejected. -/
def rateOne (b : Fin m → ℤ) : Matrix (D.fiber b) (D.fiber b) ℝ := fun z w =>
  ∑ g ∈ D.moves, (((if D.step z g = w then 1 else 0) - (if z = w then 1 else 0)) +
    ((if D.step z (-g) = w then 1 else 0) - (if z = w then 1 else 0)))

open Classical in
/-- The generator of the rate-one chain is `(P - I) / p`. -/
theorem rateOne_eq : rateOne D b = D.prob⁻¹ • (D.P b - 1) := by
  have hp := D.prob_pos
  have hs : (D.moves.card : ℝ) * D.prob = 1 / 4 := by
    have : (D.moves.card : ℝ) ≠ 0 := by exact_mod_cast D.moves_nonempty.card_pos.ne'
    rw [MoveData.prob, MoveData.s]
    field_simp
  ext z w
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hp.ne', rateOne,
    MoveData.P, Matrix.one_apply, ← mul_sum]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  by_cases h : z = w
  · simp only [h, ite_true]
    linear_combination -2 * hs
  · simp only [h, ite_false]
    ring

/-- At time `t` the rate-one chain has made a Poisson number of proposals of `P` with mean `t / p`.
Thus `m` proposals correspond to the time `p m`. -/
theorem hasSum_rateOne [Fintype (D.fiber b)] [DecidableEq (D.fiber b)] (t : ℝ) :
    HasSum (fun j : ℕ => (Real.exp (-(t / D.prob)) * (t / D.prob) ^ j / j.factorial) • D.P b ^ j)
      (NormedSpace.exp (t • rateOne D b)) := by
  have h := Clocks.hasSum_poisson (D.P b) (t / D.prob)
  have e : (-(t / D.prob)) • (1 - D.P b) = t • rateOne D b := by
    rw [rateOne_eq, smul_smul, ← neg_sub (D.P b) 1, smul_neg, neg_smul, neg_neg, div_eq_mul_inv]
    congr!
  rwa [e] at h

end Rate

end ReflectedFiber.TransferModels.Sites
