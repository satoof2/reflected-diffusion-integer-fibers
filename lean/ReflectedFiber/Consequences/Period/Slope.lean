module

public import ReflectedFiber.Columns
public import ReflectedFiber.Contracts
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Pi.Interval

/-!
# Fibers with right-hand side `L b + c`: limit body and stable labels

The first two sections of `paper/arithmetic.tex`. Let `P = {x ≥ 0 : A x = b}` be bounded.

* `exists_generators`: by Dickson's lemma every state is `z = z₁ + w` with `w ≥ 0`, where `(L₁, z₁)`
  runs through a finite set. This replaces the argument of the paper with supports of vertices.
* `exists_bound`: hence `z / L` is within `O(1 / L)` of `P`, and coordinates that vanish on `P` are
  bounded.
* `Shifts`: a set `T ⊆ P` with `P` in its closed convex hull and `N v` integral for `v ∈ T`. Adding
  `N v` maps `F_L` into `F_{L + N}`.
* `exists_scalingLimit`: the whole family has the limit body `P - p₀`; no residue is fixed here.
* `exists_labels`: on each residue class modulo `N` the bounded labels are eventually constant.
-/

public section

open Filter Metric Set Topology

namespace ReflectedFiber.Period

open Contract Columns

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {b c : Fin m → ℤ} {L₀ N : ℕ}

/-! ### The slope body -/

theorem toE_nsmul (j : ℕ) (z : Fin n → ℤ) : toE (j • z) = (j : ℝ) • toE z := by ext; simp

theorem isClosed_slopeBody : IsClosed (slopeBody D b) := by
  simp only [slopeBody, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))

theorem isCompact_slopeBody (h : Bornology.IsBounded (slopeBody D b)) :
    IsCompact (slopeBody D b) := isCompact_of_isClosed_isBounded isClosed_slopeBody h

theorem convex_slopeBody : Convex ℝ (slopeBody D b) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa using add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))
  · calc ∑ j, (D.A i j : ℝ) * (s • x + t • y) j
        = s * ∑ j, (D.A i j : ℝ) * x j + t * ∑ j, (D.A i j : ℝ) * y j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp; ring
      _ = b i := by rw [hx' i, hy' i, ← add_mul, hst, one_mul]

/-- An integer solution of `A w = a b` gives the point `w / a` of the slope body. -/
theorem smul_mem_slopeBody {w : Fin n → ℤ} (h0 : 0 ≤ w) {a : ℤ} (ha : 0 < a)
    (h : ∀ i, D.A.mulVec w i = a * b i) : (a : ℝ)⁻¹ • toE w ∈ slopeBody D b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have : (0 : ℝ) ≤ w i := by exact_mod_cast h0 i
    simpa using mul_nonneg (inv_nonneg.2 ha'.le) this
  · have h1 : ∑ j, (D.A i j : ℝ) * w j = a * b i := by
      have := h i
      simp only [Matrix.mulVec, dotProduct] at this
      exact_mod_cast this
    calc ∑ j, (D.A i j : ℝ) * ((a : ℝ)⁻¹ • toE w) j = (a : ℝ)⁻¹ * ∑ j, (D.A i j : ℝ) * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp; ring
      _ = b i := by rw [h1, inv_mul_cancel_left₀ ha'.ne']

/-! ### Finitely many generators -/

/-- **Dickson's lemma** for the states of all sizes. -/
theorem exists_generators (D : MoveData m n) (b c : Fin m → ℤ) : ∃ M : ℕ, ∀ (L : ℕ) (z : Fin n → ℤ),
    0 ≤ z → (∀ i, D.A.mulVec z i = L * b i + c i) → ∃ (L₁ : ℕ) (z₁ : Fin n → ℤ),
      L₁ ≤ M ∧ L₁ ≤ L ∧ z₁ ≤ z ∧ ‖toE z₁‖ ≤ M ∧ ∀ i, D.A.mulVec z₁ i = L₁ * b i + c i := by
  have : WellQuasiOrderedLE (Fin n → ℕ) := ⟨WellQuasiOrdered.pi fun _ => wellQuasiOrdered_le⟩
  let Z : Set (ℕ × (Fin n → ℕ)) :=
    {p | ∀ i, D.A.mulVec (fun j => (p.2 j : ℤ)) i = p.1 * b i + c i}
  have hfin : {p | Minimal (· ∈ Z) p}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  obtain ⟨M, hM⟩ := (hfin.image fun p => p.1 + ⌈‖toE fun j => (p.2 j : ℤ)‖⌉₊).bddAbove
  refine ⟨M, fun L z hz h => ?_⟩
  have hcast : (fun j => ((z j).toNat : ℤ)) = z := funext fun j => Int.toNat_of_nonneg (hz j)
  have hmem : (L, fun j => (z j).toNat) ∈ Z := fun i => by
    change D.A.mulVec (fun j => ((z j).toNat : ℤ)) i = _
    rw [hcast, h i]
  obtain ⟨p, hp, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE Z).exists_le_minimal hmem
  have hb := hM (mem_image_of_mem _ hmin)
  refine ⟨p.1, fun j => (p.2 j : ℤ), by omega, hp.1, fun j => ?_, ?_, hmin.1⟩
  · have := hp.2 j
    have := hz j
    simp only [Pi.zero_apply] at *
    omega
  · refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈‖toE fun j => (p.2 j : ℤ)‖⌉₊ ≤ M)

theorem mulVec_state (aff : IsAffine F b c L₀) {k : ℕ} (z : F.State k) (i : Fin m) :
    D.A.mulVec z.1 i = F.scale k * b i + c i := by rw [z.2.2, aff.rhs_eq]

/-- States are within `O(1 / L)` of the slope body after scaling, and coordinates that vanish on it
are bounded. -/
theorem exists_bound (aff : IsAffine F b c L₀) (hb : Bornology.IsBounded (slopeBody D b)) :
    ∃ (M : ℕ) (B : ℝ), ∀ k, M < F.scale k → ∀ z : F.State k,
      (∀ i, (∀ x ∈ slopeBody D b, x i = 0) → z.1 i ≤ M) ∧
      ∃ x ∈ slopeBody D b, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x ≤ B / F.scale k := by
  obtain ⟨M, hM⟩ := exists_generators D b c
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨M, M + M * R, fun k hk z => ?_⟩
  obtain ⟨L₁, z₁, h1, h2, h3, h4, h5⟩ := hM (F.scale k) z.1 z.2.1 (mulVec_state aff z)
  set L := F.scale k
  have ha : (0 : ℤ) < (L : ℤ) - L₁ := by omega
  have hx := smul_mem_slopeBody (D := D) (b := b) (w := z.1 - z₁) (sub_nonneg.2 h3) ha fun i => by
    rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_state aff, h5]
    ring
  set a : ℝ := (((L : ℤ) - L₁ : ℤ) : ℝ) with hadef
  have ha' : 0 < a := Int.cast_pos.2 ha
  have hL : (0 : ℝ) < L := F.scale_cast_pos k
  refine ⟨fun i hi => ?_, _, hx, ?_⟩
  · have h6 := hi _ hx
    simp only [PiLp.smul_apply, toE_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, ha'.ne',
      false_or, Pi.sub_apply, Int.cast_eq_zero] at h6
    have h7 := (PiLp.norm_apply_le (toE z₁) i).trans h4
    rw [toE_apply, Real.norm_eq_abs] at h7
    have h8 : z₁ i ≤ M := by exact_mod_cast (le_abs_self _).trans h7
    omega
  · have e : (L : ℝ)⁻¹ • toE z.1 - a⁻¹ • toE (z.1 - z₁) =
        (L : ℝ)⁻¹ • (toE z₁ - (L₁ : ℝ) • (a⁻¹ • toE (z.1 - z₁))) := by
      have haL : a = L - L₁ := by simp [hadef]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, toE_apply, smul_eq_mul, Pi.sub_apply,
        Int.cast_sub]
      field_simp
      rw [haL]
      ring
    rw [dist_eq_norm, e, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_eq_div]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add h4 ?_)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (by exact_mod_cast h1) (hR _ hx) (norm_nonneg _) (Nat.cast_nonneg _)

/-! ### Integral shifts -/

/-- Points `v` of the slope body with `N v` integral whose closed convex hull is the slope body. -/
structure Shifts (D : MoveData m n) (b : Fin m → ℤ) (N : ℕ) (T : Set (E n)) : Prop where
  pos : 0 < N
  subset : T ⊆ slopeBody D b
  dense : slopeBody D b ⊆ closure (convexHull ℝ T)
  integral : ∀ v ∈ T, ∀ i, ∃ z : ℤ, N * v i = z

/-- The vertices of the slope body with a common denominator `N`. -/
theorem Shifts.of_extremePoints (hb : Bornology.IsBounded (slopeBody D b)) (hN : 0 < N)
    (h : ∀ v ∈ extremePoints ℝ (slopeBody D b), ∀ i, ∃ z : ℤ, N * v i = z) :
    Shifts D b N (extremePoints ℝ (slopeBody D b)) where
  pos := hN
  subset := extremePoints_subset
  dense := (closure_convexHull_extremePoints (isCompact_slopeBody hb) convex_slopeBody).ge
  integral := h

variable {T : Set (E n)}

theorem Shifts.nonempty (h : Shifts D b N T) (hP : (slopeBody D b).Nonempty) : T.Nonempty := by
  obtain ⟨x, hx⟩ := hP
  exact convexHull_nonempty_iff.1 (closure_nonempty_iff.1 ⟨x, h.dense hx⟩)

theorem Shifts.exists_int (h : Shifts D b N T) {v : E n} (hv : v ∈ T) : ∃ w : Fin n → ℤ,
    toE w = (N : ℝ) • v ∧ 0 ≤ w ∧ ∀ i, D.A.mulVec w i = N * b i := by
  choose w hw using h.integral v hv
  obtain ⟨h1, h2⟩ := h.subset hv
  refine ⟨w, by ext i; simp [hw], fun i => ?_, fun i => ?_⟩
  · have : (0 : ℝ) ≤ w i := hw i ▸ mul_nonneg (Nat.cast_nonneg _) (h1 i)
    exact_mod_cast this
  · have : (∑ j, (D.A i j : ℝ) * w j) = N * b i := by
      rw [← h2 i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hw j]; ring
    simp only [Matrix.mulVec, dotProduct]
    exact_mod_cast this

/-- Adding a nonnegative solution of `A w = a b` moves states from size `L` to size `L + a`. -/
theorem add_mem (aff : IsAffine F b c L₀) {k a : ℕ} {z w : Fin n → ℤ} (hz : z ∈ D.fiber (F.rhs k))
    (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = a * b i) : z + w ∈ D.fiber (F.rhs (k + a)) := by
  refine ⟨add_nonneg hz.1 h0, funext fun i => ?_⟩
  rw [Matrix.mulVec_add, Pi.add_apply, hz.2, h, aff.rhs_eq, aff.rhs_eq, aff.scale_eq, aff.scale_eq]
  push_cast
  ring

theorem mulVec_nsmul {w : Fin n → ℤ} (h : ∀ i, D.A.mulVec w i = N * b i) (j : ℕ) (i : Fin m) :
    D.A.mulVec (j • w) i = (j * N : ℕ) * b i := by
  rw [Matrix.mulVec_smul, Pi.smul_apply, h, nsmul_eq_mul]
  push_cast
  ring

/-- A property holds eventually if it does so along each residue class. -/
theorem eventually_of_residues (hN : 0 < N) {p : ℕ → Prop}
    (h : ∀ r < N, ∀ᶠ j in atTop, p (r + j * N)) : ∀ᶠ k in atTop, p k := by
  have h1 : ∀ᶠ j in atTop, ∀ r < N, p (r + j * N) := (Set.finite_lt_nat N).eventually_all.2 h
  filter_upwards [(Nat.tendsto_div_const_atTop hN.ne').eventually h1] with k hk
  have := hk _ (Nat.mod_lt k hN)
  rwa [Nat.mod_add_div'] at this

/-! ### Convergence to the slope body -/

/-- A convex combination of points of `T` is approximated along each residue class, by distributing
the available shifts among these points. -/
theorem eventually_near_hull (aff : IsAffine F b c L₀) (sh : Shifts D b N T) {p : E n}
    (hp : p ∈ convexHull ℝ T) {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∀ᶠ j in atTop, ∃ z : F.State (r + j * N),
      dist ((F.scale (r + j * N) : ℝ)⁻¹ • toE z.1) p < ε := by
  rw [convexHull_eq] at hp
  obtain ⟨ι, t, a, v, ha, hsum, hv, rfl⟩ := hp
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
  obtain ⟨i₀, hi₀⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hsum
  have hw : ∀ i, ∃ w : Fin n → ℤ, i ∈ t →
      toE w = (N : ℝ) • v i ∧ 0 ≤ w ∧ ∀ l, D.A.mulVec w l = N * b l := fun i => by
    by_cases hi : i ∈ t
    · obtain ⟨w, hw⟩ := sh.exists_int (hv i hi)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose w hw using hw
  obtain ⟨z₀, hz₀⟩ := F.nonempty r
  let f (j : ℕ) (i : ι) : ℕ := ⌊a i * j⌋₊
  have hf (j : ℕ) : ∑ i ∈ t, f j i ≤ j := by
    have : (∑ i ∈ t, (f j i : ℝ)) ≤ j := by
      calc _ ≤ ∑ i ∈ t, a i * j :=
            Finset.sum_le_sum fun i hi => Nat.floor_le (mul_nonneg (ha i hi) (Nat.cast_nonneg _))
        _ = j := by rw [← Finset.sum_mul, hsum, one_mul]
    exact_mod_cast this
  let u (j : ℕ) : Fin n → ℤ := ∑ i ∈ t, f j i • w i + (j - ∑ i ∈ t, f j i) • w i₀
  have hu0 (j : ℕ) : 0 ≤ u j :=
    add_nonneg (Finset.sum_nonneg fun i hi => nsmul_nonneg (hw i hi).2.1 _)
      (nsmul_nonneg (hw i₀ hi₀).2.1 _)
  have huA (j : ℕ) (l : Fin m) : D.A.mulVec (u j) l = (j * N : ℕ) * b l := by
    have h1 : D.A.mulVec (∑ i ∈ t, f j i • w i) l = ((∑ i ∈ t, f j i) * N : ℕ) * b l := by
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_mul, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => mulVec_nsmul (hw i hi).2.2 _ _
    rw [Matrix.mulVec_add, Pi.add_apply, h1, mulVec_nsmul (hw i₀ hi₀).2.2, ← add_mul,
      ← Nat.cast_add, ← add_mul, Nat.add_sub_cancel' (hf j)]
  have hlim : Tendsto (fun j : ℕ => (F.scale (r + j * N) : ℝ)⁻¹ • toE (z₀ + u j)) atTop
      (𝓝 (∑ i ∈ t, a i • v i)) := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 sh.pos
    have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : ∀ i ∈ t, Tendsto (fun j : ℕ => (f j i : ℝ) / j) atTop (𝓝 (a i)) := fun i hi =>
      (tendsto_nat_floor_mul_div_atTop (ha i hi)).comp hj
    have h2 : Tendsto (fun j : ℕ => 1 - ∑ i ∈ t, (f j i : ℝ) / j) atTop (𝓝 0) := by
      have := (tendsto_finsetSum t h1).const_sub 1
      rwa [hsum, sub_self] at this
    have h3 : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * (r + L₀) + N) atTop (𝓝 N) := by
      simpa using (hj.inv_tendsto_atTop.mul_const ((r : ℝ) + L₀)).add_const (N : ℝ)
    have h4 : Tendsto (fun j : ℕ => ((j : ℝ)⁻¹ * (r + L₀) + N)⁻¹ • ((j : ℝ)⁻¹ • toE z₀ +
        (∑ i ∈ t, ((f j i : ℝ) / j) • toE (w i) +
          (1 - ∑ i ∈ t, (f j i : ℝ) / j) • toE (w i₀)))) atTop
        (𝓝 ((N : ℝ)⁻¹ • ((0 : ℝ) • toE z₀ + (∑ i ∈ t, a i • toE (w i) + (0 : ℝ) • toE (w i₀))))) :=
      (h3.inv₀ hN.ne').smul ((hj.inv_tendsto_atTop.smul_const _).add
        ((tendsto_finsetSum t fun i hi => (h1 i hi).smul_const _).add (h2.smul_const _)))
    have e : (N : ℝ)⁻¹ • ((0 : ℝ) • toE z₀ + (∑ i ∈ t, a i • toE (w i) + (0 : ℝ) • toE (w i₀))) =
        ∑ i ∈ t, a i • v i := by
      rw [zero_smul, zero_smul, zero_add, add_zero, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(hw i hi).1, smul_comm, inv_smul_smul₀ hN.ne']
    rw [e] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj0
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hj0
    have hs : (F.scale (r + j * N) : ℝ) = j * ((j : ℝ)⁻¹ * (r + L₀) + N) := by
      rw [aff.scale_eq]; push_cast; field_simp; ring
    have hc : ((j - ∑ i ∈ t, f j i : ℕ) : ℝ) = j * (1 - ∑ i ∈ t, (f j i : ℝ) / j) := by
      rw [Nat.cast_sub (hf j), ← Finset.sum_div, Nat.cast_sum]; field_simp
    have hsumE : toE (∑ i ∈ t, f j i • w i) = ∑ i ∈ t, (f j i : ℝ) • toE (w i) := by
      ext l; simp [Finset.sum_apply]
    rw [hs, mul_inv_rev, mul_smul]
    congr 1
    rw [toE_add, toE_add, toE_nsmul, hc, hsumE, smul_add, smul_add, Finset.smul_sum]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
    · rw [smul_smul, inv_mul_cancel_left₀ hj0.ne']
  filter_upwards [hlim.eventually (ball_mem_nhds _ hε)] with j hj
  exact ⟨⟨z₀ + u j, add_mem aff hz₀ (hu0 j) (huA j)⟩, hj⟩

/-- The scaled fibers converge to the slope body, along all sizes. -/
theorem eventually_near (aff : IsAffine F b c L₀) (hb : Bornology.IsBounded (slopeBody D b))
    (sh : Shifts D b N T) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∀ z : F.State k, ∃ x ∈ slopeBody D b, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε) ∧
      ∀ x ∈ slopeBody D b, ∃ z : F.State k, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε := by
  refine .and ?_ ?_
  · obtain ⟨M, B, h⟩ := exists_bound aff hb
    filter_upwards [F.tendsto_scale.eventually_gt_atTop M,
      ((tendsto_scale_real (F := F)).const_div_atTop B).eventually_lt_const hε] with k hk hk' z
    obtain ⟨x, hx, hd⟩ := (h k hk z).2
    exact ⟨x, hx, hd.trans_lt hk'⟩
  · have hsub : convexHull ℝ T ⊆ slopeBody D b := convexHull_min sh.subset convex_slopeBody
    obtain ⟨s, hs, hsf, hcov⟩ := finite_approx_of_totallyBounded
      ((isCompact_slopeBody hb).totallyBounded.subset hsub) (ε / 3) (by positivity)
    have h1 : ∀ᶠ k in atTop, ∀ p ∈ s, ∃ z : F.State k,
        dist ((F.scale k : ℝ)⁻¹ • toE z.1) p < ε / 3 :=
      hsf.eventually_all.2 fun p hp => eventually_of_residues sh.pos fun r _ =>
        eventually_near_hull aff sh (hs hp) (by positivity) r
    filter_upwards [h1] with k hk x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (sh.dense hx) (ε / 3) (by positivity)
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hcov hy)
    obtain ⟨z, hz⟩ := hk p hp
    refine ⟨z, ?_⟩
    have h2 := dist_triangle ((F.scale k : ℝ)⁻¹ • toE z.1) p x
    have h3 := dist_triangle p y x
    rw [mem_ball, dist_comm] at hyp
    rw [dist_comm] at hxy
    linarith

/-- **The limit body.** The family itself satisfies the hypotheses of Chapter 4, with limit body
`P - p₀` for a point `p₀` of the slope body `P`. -/
theorem exists_scalingLimit (aff : IsAffine F b c L₀) (hb : Bornology.IsBounded (slopeBody D b))
    (hP : (slopeBody D b).Nontrivial) (sh : Shifts D b N T) :
    ∃ S : ScalingLimit F, ∃ p₀ ∈ slopeBody D b, S.K = (fun x => x - p₀) '' slopeBody D b := by
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  choose base hbase using fun k =>
    Finite.exists_min fun z : F.State k => dist ((F.scale k : ℝ)⁻¹ • toE z.1) p₀
  refine ⟨⟨base, (fun x => x - p₀) '' slopeBody D b, (isCompact_slopeBody hb).image (by fun_prop),
    hP.image sub_left_injective, ?_⟩, p₀, hp₀, rfl⟩
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨ε, hε0, hεe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hε : 0 < ε := by simpa using hεe.1
  filter_upwards [eventually_near aff hb sh (half_pos hε)] with k ⟨h1, h2⟩
  have h0 : dist ((F.scale k : ℝ)⁻¹ • toE (base k).1) p₀ < ε / 2 := by
    obtain ⟨z, hz⟩ := h2 p₀ hp₀
    exact (hbase k z).trans_lt hz
  have key (z : F.State k) (x : E n) (h : dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε / 2) :
      edist ((F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)) (x - p₀) ≤ ENNReal.ofReal ε := by
    rw [edist_dist, smul_sub]
    refine ENNReal.ofReal_le_ofReal ((dist_sub_sub_le _ _ _ _).trans ?_)
    linarith
  refine le_trans (hausdorffEDist_le_of_mem_edist ?_ ?_) hεe.2.le
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, hd⟩ := h1 z
    exact ⟨_, mem_image_of_mem _ hx, key z x hd⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hd⟩ := h2 x hx
    exact ⟨_, ⟨z, rfl⟩, by rw [edist_comm]; exact key z x hd⟩

/-! ### Stabilization of the labels -/

theorem strictMono_residue (hN : 0 < N) (r s : ℕ) : StrictMono fun j => r + (s + j) * N :=
  fun i j hij => by
    have := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hij s) hN
    dsimp only
    omega

theorem le_coordMax {k : ℕ} (z : F.State k) (i : Fin n) : z.1 i ≤ F.coordMax k i :=
  Finset.le_sup' (fun z : F.State k => z.1 i) (Finset.mem_univ z)

/-- **Stabilization.** From some index on, the family along a residue class modulo `N` has the
bounded labels of Theorem A. The bounded coordinates are those vanishing on the slope body. -/
theorem exists_labels (aff : IsAffine F b c L₀) (hb : Bornology.IsBounded (slopeBody D b))
    (hP : (slopeBody D b).Nonempty) (sh : Shifts D b N T) (r : ℕ) :
    ∃ s, Nonempty (BoundedLabels (F.subseq _ (strictMono_residue sh.pos r s))) := by
  classical
  obtain ⟨M, B, hM⟩ := exists_bound aff hb
  let H : Finset (Fin n) := {i | ∀ x ∈ slopeBody D b, x i = 0}
  have hH (i : Fin n) : i ∈ H ↔ ∀ x ∈ slopeBody D b, x i = 0 := by simp [H]
  have hscale (j : ℕ) : j ≤ F.scale (r + j * N) := by
    rw [aff.scale_eq]
    have := Nat.le_mul_of_pos_right j sh.pos
    omega
  have hbd (j : ℕ) (hj : M < j) (z : F.State (r + j * N)) (i) (hi : i ∈ H) : z.1 i ≤ M :=
    (hM _ (hj.trans_le (hscale j)) z).1 i ((hH i).1 hi)
  -- the projections increase
  let Y (j : ℕ) : Finset (H → ℤ) :=
    Finset.univ.image fun z : F.State (r + (M + 1 + j) * N) => restr H z.1
  obtain ⟨v₀, hv₀⟩ := sh.nonempty hP
  obtain ⟨w₀, hw₀, hw₀', hw₀A⟩ := sh.exists_int hv₀
  have hwH : restr H w₀ = 0 := funext fun i => by
    have h1 := (hH i).1 i.2 v₀ (sh.subset hv₀)
    have h2 : toE w₀ i = 0 := by rw [hw₀]; simp [h1]
    rw [toE_apply] at h2
    exact_mod_cast h2
  have hmono : Monotone Y := monotone_nat_of_le_succ fun j y hy => by
    simp only [Y, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨z, rfl⟩ := hy
    have hmem := add_mem aff z.2 hw₀' hw₀A
    rw [show r + (M + 1 + j) * N + N = r + (M + 1 + (j + 1)) * N by ring] at hmem
    refine ⟨⟨_, hmem⟩, funext fun i => ?_⟩
    have := congrFun hwH i
    simp only [restr, Pi.zero_apply] at this
    simp [restr, this]
  have hbox (j : ℕ) : Y j ⊆ Finset.Icc 0 fun _ => (M : ℤ) := fun y hy => by
    simp only [Y, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨z, rfl⟩ := hy
    exact Finset.mem_Icc.2 ⟨fun i => z.2.1 i, fun i => hbd _ (by omega) z i.1 i.2⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ j, s ≤ j → Y s = Y j := by
    have : Finite (Set.Iic (Finset.Icc (0 : H → ℤ) fun _ => (M : ℤ))) :=
      ((Finset.powerset _).finite_toSet.subset fun t ht =>
        Finset.mem_coe.2 (Finset.mem_powerset.2 ht)).to_subtype
    obtain ⟨s, hs⟩ := WellFoundedGT.monotone_chain_condition
      (⟨fun j => ⟨Y j, hbox j⟩, fun i j h => hmono h⟩ :
        ℕ →o Set.Iic (Finset.Icc (0 : H → ℤ) fun _ => (M : ℤ)))
    exact ⟨s, fun j hj => congrArg Subtype.val (hs j hj)⟩
  refine ⟨M + 1 + s, ⟨{
    H := H
    bounded := fun i hi => ⟨M, fun j => Finset.sup'_le _ _ fun z _ => hbd _ (by omega) z i hi⟩
    diverging := fun i hi => ?_
    Y := Y s
    shift := 0
    image_eq := fun j => ?_ }⟩⟩
  · -- some point of `T` is positive at `i`
    obtain ⟨v, hv, hvi⟩ : ∃ v ∈ T, v i ≠ 0 := by
      by_contra! hcon
      refine hi ((hH i).2 fun x hx => ?_)
      have hcl : IsClosed {x : E n | x i = 0} := isClosed_eq (by fun_prop) (by fun_prop)
      have hcv : Convex ℝ {x : E n | x i = 0} := by
        intro x hx y hy s t _ _ _
        simp only [mem_ofPred_eq] at hx hy ⊢
        simp [hx, hy]
      exact closure_minimal (convexHull_min (fun v hv => hcon v hv) hcv) hcl (sh.dense hx)
    obtain ⟨w, hw, hw0, hwA⟩ := sh.exists_int hv
    have hwi : 1 ≤ w i := by
      refine Int.add_one_le_iff.2 (lt_of_le_of_ne (hw0 i) fun h => ?_)
      have h2 : toE w i = 0 := by rw [toE_apply, ← h]; simp
      rw [hw] at h2
      simp [hvi, sh.pos.ne'] at h2
    obtain ⟨z₀, hz₀⟩ := F.nonempty r
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    have h1 := add_mem aff hz₀ (nsmul_nonneg hw0 (M + 1 + s + j)) (mulVec_nsmul hwA _)
    refine le_trans ?_ (le_coordMax (F := F) ⟨_, h1⟩ i)
    have h2 := hz₀.1 i
    have h3 : (z₀ + (M + 1 + s + j) • w) i = z₀ i + (M + 1 + s + j : ℕ) * w i := by simp
    simp only [Pi.zero_apply] at h2
    change (j : ℤ) ≤ (z₀ + (M + 1 + s + j) • w) i
    rw [h3]
    push_cast
    nlinarith
  · have h1 := hs (s + j) (by omega)
    simp only [Pi.zero_apply, add_zero, Finset.image_id']
    rw [h1]
    ext y
    simp only [Y, Finset.mem_image, Finset.mem_univ, true_and]
    rw [← add_assoc]
    rfl

end ReflectedFiber.Period
