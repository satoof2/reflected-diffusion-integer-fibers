import ReflectedFiber.Applications.Dilation.Affine
import ReflectedFiber.Applications.Dilation.Rays

/-!
# The fibers along `L b + c`

`paper/arithmetic.tex`, "An integral shift along a ray" and "Stabilization". Let `F_L` be the fiber
at `L b + c`, let `P = {x ≥ 0 : A x = b}` be the slope body, and let `w ≥ 0` be an integral solution
of `A w = q b` with `q ≥ 1`. The paper takes `q = 1`. The point `w / q` of `P` need not be a vertex.
Connectivity of the fibers is not used in this file.

* `finite_fiber`: one finite nonempty fiber makes all fibers finite.
* `slopeBody_nonempty`: `P` is nonempty if arbitrarily large fibers are nonempty.
* `zeros`: the coordinates vanishing on `P`. By `le_of_mem_zeros` and `exists_ge_of_notMem_zeros`
  these are the coordinates with bounded maximum.
* `projection_stable`: the projections of `F_L` and `F_{L+q}` to `zeros` agree for large `L`.
  `projection_constant`: for `q = 1` there is one projection.
-/

noncomputable section

open Filter Set Topology
open ReflectedFiber.Contract (slopeBody IsAffine)
open ReflectedFiber.Dilation (minors minors_pos exists_denominator sum_le_of_finite)

namespace ReflectedFiber.SlopeCases

variable {m n : ℕ} {D : MoveData m n} {b c : Fin m → ℤ} {L₀ q : ℕ} {w : Fin n → ℤ}

/-! ### The fibers along a ray -/

variable (D b c) in
/-- The fiber `F_L` at the right hand side `L b + c`, without connectivity. -/
def ray (L : ℕ) : Set (Fin n → ℤ) := D.fiber fun i => L * b i + c i

theorem mem_ray {L : ℕ} {z : Fin n → ℤ} :
    z ∈ ray D b c L ↔ 0 ≤ z ∧ ∀ i, D.A.mulVec z i = L * b i + c i :=
  and_congr_right fun _ => funext_iff

/-- The states of an affine family are the points of the ray. -/
theorem fiber_eq_ray {F : FiberFamily D} (aff : IsAffine F b c L₀) (k : ℕ) :
    D.fiber (F.rhs k) = ray D b c (F.scale k) := congrArg D.fiber (funext (aff.rhs_eq k))

/-- One finite nonempty fiber makes all fibers of `A` finite. -/
theorem finite_fiber {b' : Fin m → ℤ} (hne : (D.fiber b').Nonempty) (hfin : (D.fiber b').Finite)
    (b : Fin m → ℤ) : (D.fiber b).Finite := by
  obtain ⟨C, -, h⟩ := sum_le_of_finite hne hfin
  refine (Set.finite_Icc (0 : Fin n → ℤ) fun _ => ⌈C * ∑ i, |(b i : ℝ)|⌉).subset fun z hz =>
    ⟨hz.1, fun j => ?_⟩
  have h0 : 0 ≤ fun j => (z j : ℝ) := fun j => Int.cast_nonneg (hz.1 j)
  have h1 := h _ h0
  have h2 (i) : ∑ j, (D.A i j : ℝ) * z j = b i := by
    have := congrFun hz.2 i
    simp only [Matrix.mulVec, dotProduct] at this
    exact_mod_cast this
  simp only [h2] at h1
  have h3 := (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j)).trans h1
  exact_mod_cast h3.trans (Int.le_ceil _)

/-- The slope body is nonempty if fibers of arbitrarily large size are nonempty. -/
theorem slopeBody_nonempty (h : ∃ᶠ L in atTop, (ray D b c L).Nonempty) :
    (slopeBody D b).Nonempty := by
  obtain ⟨M, hM⟩ := Period.exists_generators D b c
  obtain ⟨L, ⟨z, hz⟩, hL⟩ := (h.and_eventually (eventually_gt_atTop M)).exists
  rw [mem_ray] at hz
  obtain ⟨L₁, z₁, h1, h2, h3, -, h5⟩ := hM L z hz.1 hz.2
  refine ⟨_, Period.smul_mem_slopeBody (w := z - z₁) (sub_nonneg.2 h3)
    (show (0 : ℤ) < (L : ℤ) - L₁ by omega) fun i => ?_⟩
  rw [Matrix.mulVec_sub, Pi.sub_apply, hz.2, h5]
  ring

theorem add_mem_ray {L a : ℕ} {z : Fin n → ℤ} (hz : z ∈ ray D b c L) (h0 : 0 ≤ w)
    (h : ∀ i, D.A.mulVec w i = a * b i) : z + w ∈ ray D b c (L + a) := by
  rw [mem_ray] at hz ⊢
  refine ⟨add_nonneg hz.1 h0, fun i => ?_⟩
  rw [Matrix.mulVec_add, Pi.add_apply, hz.2, h]
  push_cast
  ring

/-! ### Bounded coordinates -/

open Classical in
variable (D b) in
/-- The coordinates vanishing on the slope body. -/
def zeros : Finset (Fin n) := {i | ∀ x ∈ slopeBody D b, x i = 0}

theorem mem_zeros {i : Fin n} : i ∈ zeros D b ↔ ∀ x ∈ slopeBody D b, x i = 0 := by simp [zeros]

variable (D b c) in
/-- Coordinates vanishing on the slope body are bounded along the ray. -/
theorem le_of_mem_zeros : ∃ M : ℕ, ∀ L, M < L → ∀ z ∈ ray D b c L, ∀ i ∈ zeros D b, z i ≤ M := by
  obtain ⟨M, hM⟩ := Period.exists_generators D b c
  refine ⟨M, fun L hL z hz i hi => ?_⟩
  rw [mem_ray] at hz
  obtain ⟨L₁, z₁, h1, h2, h3, h4, h5⟩ := hM L z hz.1 hz.2
  have ha : (0 : ℤ) < (L : ℤ) - L₁ := by omega
  have hx := Period.smul_mem_slopeBody (D := D) (b := b) (w := z - z₁) (sub_nonneg.2 h3) ha
    fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hz.2, h5]
      ring
  have h6 := mem_zeros.1 hi _ hx
  have ha' : (((L : ℤ) - L₁ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha.ne'
  simp only [PiLp.smul_apply, toE_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, ha',
    false_or, Pi.sub_apply, Int.cast_eq_zero] at h6
  have h7 := (PiLp.norm_apply_le (toE z₁) i).trans h4
  rw [toE_apply, Real.norm_eq_abs] at h7
  have h8 : z₁ i ≤ M := by exact_mod_cast (le_abs_self _).trans h7
  omega

/-- An integral solution of `A w = q b` with `w ≥ 0` vanishes where `P` does. -/
theorem eq_zero_of_mem_zeros (hq : 0 < q) (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = q * b i)
    {i : Fin n} (hi : i ∈ zeros D b) : w i = 0 := by
  have h1 := mem_zeros.1 hi _
    (Period.smul_mem_slopeBody (a := (q : ℤ)) h0 (by exact_mod_cast hq) h)
  simpa [hq.ne'] using h1

/-- The vertices supply shifts, with the common denominator `minors D`. -/
theorem vertex_shifts (hb : Bornology.IsBounded (slopeBody D b)) :
    Period.Shifts D b (minors D) (extremePoints ℝ (slopeBody D b)) :=
  .of_extremePoints hb (minors_pos D) fun _ hv i => exists_denominator hv i

/-- The maximum of every other coordinate tends to infinity along the ray. -/
theorem exists_ge_of_notMem_zeros (hb : Bornology.IsBounded (slopeBody D b))
    (hne : ∀ L ≥ L₀, (ray D b c L).Nonempty) {i : Fin n} (hi : i ∉ zeros D b) (B : ℤ) :
    ∀ᶠ L in atTop, ∃ z ∈ ray D b c L, B ≤ z i := by
  have sh := vertex_shifts (D := D) (b := b) hb
  obtain ⟨v, hv, hvi⟩ : ∃ v ∈ extremePoints ℝ (slopeBody D b), v i ≠ 0 := by
    by_contra! hcon
    refine hi (mem_zeros.2 fun x hx => ?_)
    have hcl : IsClosed {x : E n | x i = 0} := isClosed_eq (by fun_prop) (by fun_prop)
    have hcv : Convex ℝ {x : E n | x i = 0} := by
      intro x hx y hy s t _ _ _
      simp only [mem_ofPred_eq] at hx hy ⊢
      simp [hx, hy]
    exact closure_minimal (convexHull_min (fun v hv => hcon v hv) hcv) hcl (sh.dense hx)
  obtain ⟨u, hu, hu0, huA⟩ := sh.exists_int hv
  have hui : 1 ≤ u i := by
    refine Int.add_one_le_iff.2 (lt_of_le_of_ne (hu0 i) fun h => ?_)
    have h2 : toE u i = 0 := by rw [toE_apply, ← h]; simp
    rw [hu] at h2
    simp [hvi, (minors_pos D).ne'] at h2
  have key : ∀ᶠ k in atTop, ∃ z ∈ ray D b c (k + L₀), B ≤ z i := by
    refine Period.eventually_of_residues (minors_pos D) fun r _ => ?_
    obtain ⟨z₀, hz₀⟩ := hne (r + L₀) (by omega)
    filter_upwards [eventually_ge_atTop B.toNat] with j hj
    refine ⟨z₀ + j • u, ?_, ?_⟩
    · have := add_mem_ray hz₀ (nsmul_nonneg hu0 j) (Period.mulVec_nsmul huA j)
      rwa [add_right_comm] at this
    · have h1 := (mem_ray.1 hz₀).1 i
      simp only [Pi.zero_apply] at h1
      have h2 : (B.toNat : ℤ) ≤ j := by exact_mod_cast hj
      have h3 := Int.self_le_toNat B
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      nlinarith
  filter_upwards [(tendsto_sub_atTop_nat L₀).eventually key, eventually_ge_atTop L₀] with L h hL
  rwa [Nat.sub_add_cancel hL] at h

/-! ### Stabilization -/

/-- Sets that increase in steps of `q` inside a finite set are eventually periodic. -/
theorem eventually_periodic {α : Type*} {s : ℕ → Set α} {T : Set α} {M : ℕ} (hq : 0 < q)
    (hT : T.Finite) (hs : ∀ L > M, s L ⊆ T) (hm : ∀ L, s L ⊆ s (L + q)) :
    ∀ᶠ L in atTop, s (L + q) = s L := by
  refine Period.eventually_of_residues hq fun r _ => ?_
  have hpos (j : ℕ) : j ≤ j * q := Nat.le_mul_of_pos_right j hq
  let Y (j : ℕ) : Set α := s (r + (M + 1 + j) * q)
  have hY (j : ℕ) : Y j ⊆ T := hs _ (by have := hpos (M + 1 + j); omega)
  have hmono : Monotone Y := monotone_nat_of_le_succ fun j => by
    have := hm (r + (M + 1 + j) * q)
    rwa [show r + (M + 1 + j) * q + q = r + (M + 1 + (j + 1)) * q by ring] at this
  have : Finite (Set.Iic T) := hT.finite_subsets.to_subtype
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
    (⟨fun j => ⟨Y j, hY j⟩, fun i j h => hmono h⟩ : ℕ →o Set.Iic T)
  have hN' (j : ℕ) (hj : N ≤ j) : Y N = Y j := congrArg Subtype.val (hN j hj)
  filter_upwards [eventually_ge_atTop (M + 1 + N)] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 := (hN' (N + i) (by omega)).symm.trans (hN' (N + i + 1) (by omega))
  simp only [Y] at h1
  rw [show r + (M + 1 + N + i) * q + q = r + (M + 1 + (N + i + 1)) * q by ring,
    show M + 1 + N + i = M + 1 + (N + i) by ring]
  exact h1.symm

/-- Adding `w` does not change the projection to the bounded coordinates. -/
theorem projection_subset (hq : 0 < q) (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = q * b i) (L : ℕ) :
    restr (zeros D b) '' ray D b c L ⊆ restr (zeros D b) '' ray D b c (L + q) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z + w, add_mem_ray hz h0 h, funext fun i => ?_⟩
  simp [restr, eq_zero_of_mem_zeros hq h0 h i.2]

/-- **Stabilization by one integral slope solution.** For large `L` the projection of `F_L` to the
bounded coordinates is periodic with period `q`; it is constant for `q = 1`. -/
theorem projection_stable (hq : 0 < q) (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = q * b i) :
    ∀ᶠ L in atTop, restr (zeros D b) '' ray D b c (L + q) = restr (zeros D b) '' ray D b c L := by
  obtain ⟨M, hM⟩ := le_of_mem_zeros D b c
  refine eventually_periodic (M := M) hq (Set.finite_Icc (0 : zeros D b → ℤ) fun _ => (M : ℤ)) ?_
    (projection_subset hq h0 h)
  rintro L hL _ ⟨z, hz, rfl⟩
  exact ⟨fun i => (mem_ray.1 hz).1 i, fun i => hM L hL z hz i i.2⟩

/-- For `q = 1` there is one projection for all large `L`. -/
theorem projection_constant (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = b i) :
    ∃ Y : Set (zeros D b → ℤ), Y.Finite ∧
      ∀ᶠ L in atTop, restr (zeros D b) '' ray D b c L = Y := by
  obtain ⟨M, hM⟩ := le_of_mem_zeros D b c
  obtain ⟨N, hN⟩ := eventually_atTop.1 (projection_stable (c := c) one_pos h0
    (fun i => by rw [h, Nat.cast_one, one_mul]))
  refine ⟨restr (zeros D b) '' ray D b c (N + M + 1), ?_, ?_⟩
  · refine (Set.finite_Icc (0 : zeros D b → ℤ) fun _ => (M : ℤ)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun i => (mem_ray.1 hz).1 i, fun i => hM _ (by omega) z hz i i.2⟩
  · filter_upwards [eventually_ge_atTop (N + M + 1)] with L hL
    induction L, hL using Nat.le_induction with
    | base => rfl
    | succ L hL ih => rw [hN L (by omega), ih]

end ReflectedFiber.SlopeCases
