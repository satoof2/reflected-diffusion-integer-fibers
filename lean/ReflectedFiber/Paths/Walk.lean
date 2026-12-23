module

public import ReflectedFiber.Contracts
import ReflectedFiber.Columns
import ReflectedFiber.Geometry
import Mathlib.Algebra.Order.Chebyshev

/-!
# The interpolated walk: Markov property and fourth moments

* `poly`: the piecewise linear path as a function of the real clock `u = t L²`.
* `pathExp`, `pathExp_dobs`: expectations over paths of `N` steps and the Markov property.
* `pathMoments`: `E |Y_s - Y_t|⁴ ≤ C |s - t|²` for all real times, all starting states and all `k`.

`pathMoments` takes `Contract.MomentBounds D` as an argument. The constant depends on
`D` only, not on the horizon `T`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Paths

/-! ### Piecewise linear paths -/

section Interp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} (x : Fin (N + 1) → V)

/-- The piecewise linear path with value `x i` at `i`. -/
noncomputable def poly (u : ℝ) : V :=
  x 0 + ∑ i : Fin N, max 0 (min 1 (u - i)) • (x i.succ - x i.castSucc)

theorem interp_eq_poly (r T : ℝ) (t : Icc 0 T) : interp r T x t = poly x (t * r) := rfl

theorem sum_clip (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ i ∈ Finset.range N, max 0 (min 1 (u - i)) = min u N := by
  induction N with
  | zero => simp [hu]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rcases le_total u N with h | h
    · rw [min_eq_left h, min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith), add_zero]
    · rcases le_total u (N + 1) with h' | h'
      · rw [min_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_left h']
        ring
      · rw [min_eq_right h, min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_right h']

variable {x} in
/-- The path is Lipschitz, also across the mesh points. -/
theorem dist_poly_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i : Fin N, dist (x i.succ) (x i.castSucc) ≤ δ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : dist (poly x u) (poly x v) ≤ δ * (v - u) := by
  have hmono (i : ℕ) : max 0 (min 1 (u - i)) ≤ max 0 (min 1 (v - i)) := by gcongr
  have e : poly x v - poly x u = ∑ i : Fin N,
      (max 0 (min 1 (v - i)) - max 0 (min 1 (u - i))) • (x i.succ - x i.castSucc) := by
    simp only [poly, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [dist_comm, dist_eq_norm, e]
  calc _ ≤ ∑ i : Fin N, (max 0 (min 1 (v - i)) - max 0 (min 1 (u - i))) * δ := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hmono i))]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hmono i))
        rw [← dist_eq_norm]
        exact hδ i
    _ = (min v N - min u N) * δ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib,
          Fin.sum_univ_eq_sum_range (fun i => max 0 (min 1 (v - i))) N,
          Fin.sum_univ_eq_sum_range (fun i => max 0 (min 1 (u - i))) N,
          sum_clip N (hu.trans huv), sum_clip N hu]
    _ ≤ (v - u) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        rcases le_total u N with h | h
        · rw [min_eq_left h]
          linarith [min_le_left v (N : ℝ)]
        · rw [min_eq_right h, min_eq_right (h.trans huv)]
          linarith
    _ = δ * (v - u) := mul_comm _ _

theorem poly_segment (j : Fin N) {u : ℝ} (h0 : (j : ℝ) ≤ u) (h1 : u ≤ j + 1) :
    poly x u = x j.castSucc + (u - j) • (x j.succ - x j.castSucc) := by
  have hu : (0 : ℝ) ≤ u := (Nat.cast_nonneg _).trans h0
  have := interp_apply (r := 1) (T := u) x j (t := ⟨u, hu, le_rfl⟩) (by simpa using h0)
    (by simpa using h1)
  simpa [interp_eq_poly] using this

theorem poly_natCast (j : Fin (N + 1)) : poly x (j : ℕ) = x j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [poly, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [max_eq_left, zero_smul]
    refine (min_le_right _ _).trans ?_
    simp
  · rw [poly_segment x i (by simp) (by simp)]
    simp

theorem poly_mem {K : Set V} (hK : Convex ℝ K) (hx : ∀ i, x i ∈ K) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ N) : poly x u ∈ K := by
  rcases h1.eq_or_lt with rfl | h1
  · have := poly_natCast x (Fin.last N)
    rw [Fin.val_last] at this
    rw [this]
    exact hx _
  · have hj : ⌊u⌋₊ < N := (Nat.floor_lt h0).2 h1
    have h2 := Nat.floor_le h0
    have h3 := (Nat.lt_floor_add_one u).le
    rw [poly_segment x ⟨⌊u⌋₊, hj⟩ h2 h3]
    exact hK.add_smul_sub_mem (hx _) (hx _) ⟨sub_nonneg.2 h2, by simp only; linarith⟩

end Interp

/-! ### The Markov property -/

section Markov

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {k : ℕ}

/-- The expectation of `Φ` over paths of `N` steps from `z`. -/
noncomputable def pathExp (z : F.State k) (N : ℕ) (Φ : (Fin (N + 1) → F.State k) → ℝ) : ℝ :=
  ∑ a, F.pathWeight k z a * Φ a

theorem pathExp_succ (z : F.State k) (N : ℕ) (Φ : (Fin (N + 2) → F.State k) → ℝ) :
    pathExp z (N + 1) Φ = ∑ w, F.P k z w * pathExp w N fun a => Φ (Fin.cons z a) := by
  rw [pathExp, ← (Fin.consEquiv fun _ : Fin (N + 2) => F.State k).sum_comp, Fintype.sum_prod_type]
  have key (y : F.State k) (a : Fin (N + 1) → F.State k) :
      F.pathWeight k z (Fin.consEquiv (fun _ : Fin (N + 2) => F.State k) (y, a)) =
        (if y = z then 1 else 0) * ∑ w, F.P k y w * F.pathWeight k w a := by
    have : ∑ w, F.P k y w * F.pathWeight k w a =
        F.P k y (a 0) * ∏ i : Fin N, F.P k (a i.castSucc) (a i.succ) := by
      simp [FiberFamily.pathWeight]
    rw [this]
    simp [FiberFamily.pathWeight, Fin.consEquiv, Fin.prod_univ_succ]
  simp_rw [key, mul_assoc, ← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [pathExp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  rfl

theorem pathExp_const (z : F.State k) (N : ℕ) (c : ℝ) : pathExp z N (fun _ => c) = c := by
  rw [pathExp, ← Finset.sum_mul, F.sum_pathWeight, one_mul]

theorem pathExp_mul (z : F.State k) (N : ℕ) (c : ℝ) (Φ : (Fin (N + 1) → F.State k) → ℝ) :
    pathExp z N (fun a => c * Φ a) = c * pathExp z N Φ := by
  simp only [pathExp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem pathExp_add (z : F.State k) (N : ℕ) (Φ Ψ : (Fin (N + 1) → F.State k) → ℝ) :
    pathExp z N (fun a => Φ a + Ψ a) = pathExp z N Φ + pathExp z N Ψ := by
  simp only [pathExp, mul_add, Finset.sum_add_distrib]

theorem pathExp_mono {z : F.State k} {N : ℕ} {Φ Ψ : (Fin (N + 1) → F.State k) → ℝ}
    (h : ∀ a, F.pathWeight k z a ≠ 0 → Φ a ≤ Ψ a) : pathExp z N Φ ≤ pathExp z N Ψ := by
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : F.pathWeight k z a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) (F.pathWeight_nonneg k z a)

theorem abs_pathExp_sub_le {z : F.State k} {N : ℕ} {Φ Ψ : (Fin (N + 1) → F.State k) → ℝ} {ε : ℝ}
    (h : ∀ a, F.pathWeight k z a ≠ 0 → |Φ a - Ψ a| ≤ ε) :
    |pathExp z N Φ - pathExp z N Ψ| ≤ ε := by
  have h1 : pathExp z N Φ ≤ pathExp z N Ψ + ε := by
    rw [← pathExp_const z N ε, ← pathExp_add]
    exact pathExp_mono fun a ha => by linarith [(abs_le.1 (h a ha)).2]
  have h2 : pathExp z N Ψ ≤ pathExp z N Φ + ε := by
    rw [← pathExp_const z N ε, ← pathExp_add]
    exact pathExp_mono fun a ha => by linarith [(abs_le.1 (h a ha)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem start_of_weight_ne {z : F.State k} {N : ℕ} {a : Fin (N + 1) → F.State k}
    (h : F.pathWeight k z a ≠ 0) : a 0 = z := by
  by_contra h0
  exact h (by simp [FiberFamily.pathWeight, h0])

/-- A path of positive probability moves along edges or holds. -/
theorem dist_step_le_one {z : F.State k} {N : ℕ} {a : Fin (N + 1) → F.State k}
    (h : F.pathWeight k z a ≠ 0) (i : Fin N) : (F.graph k).dist (a i.succ) (a i.castSucc) ≤ 1 := by
  have h1 : D.P (F.rhs k) (a i.castSucc) (a i.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  by_cases h2 : a i.castSucc = a i.succ
  · simp [h2]
  · rw [D.P_apply_of_ne h2] at h1
    have h3 : (F.graph k).Adj (a i.castSucc) (a i.succ) := by
      by_contra h4
      exact h1 (ite_eq_right h4)
    exact (SimpleGraph.dist_eq_one_iff_adj.2 h3.symm).le

/-- The index `i`, stopped at `N`. -/
def cl (N i : ℕ) : Fin (N + 1) := ⟨min i N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem cl_zero (N : ℕ) : cl N 0 = 0 := Fin.ext (Nat.zero_min N)

theorem cons_cl {N : ℕ} (z : F.State k) (a : Fin (N + 1) → F.State k) (i : ℕ) :
    (Fin.cons z a : Fin (N + 2) → F.State k) (cl (N + 1) (i + 1)) = a (cl N i) := by
  have : cl (N + 1) (i + 1) = (cl N i).succ := Fin.ext (by simp [cl])
  rw [this, Fin.cons_succ]

/-- The iterated sum over transition probabilities for a list of pairs (number of steps, test). -/
noncomputable def dchain : F.State k → List (ℕ × (F.State k → ℝ)) → ℝ
  | _, [] => 1
  | z, b :: l => ∑ y, (F.P k ^ b.1) z y * (b.2 y * dchain y l)

/-- The product of the tests along a path, starting to count at the index `i`. -/
def dobs {N : ℕ} (a : Fin (N + 1) → F.State k) : ℕ → List (ℕ × (F.State k → ℝ)) → ℝ
  | _, [] => 1
  | i, b :: l => b.2 (a (cl N (i + b.1))) * dobs a (i + b.1) l

theorem dobs_cons {N : ℕ} (z : F.State k) (a : Fin (N + 1) → F.State k)
    (l : List (ℕ × (F.State k → ℝ))) (i : ℕ) :
    dobs (N := N + 1) (Fin.cons z a) (i + 1) l = dobs a i l := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp only [dobs]
    rw [show i + 1 + b.1 = i + b.1 + 1 by omega, cons_cl, ih]

/-- **Markov property**: the expectation of a product of tests at finitely many mesh times. -/
theorem pathExp_dobs (N : ℕ) (z : F.State k) (l : List (ℕ × (F.State k → ℝ)))
    (hl : (l.map Prod.fst).sum ≤ N) : pathExp z N (fun a => dobs a 0 l) = dchain z l := by
  induction N generalizing z l with
  | zero =>
    induction l with
    | nil => exact pathExp_const z 0 1
    | cons b l ih =>
      obtain ⟨j, f⟩ := b
      simp only [List.map_cons, List.sum_cons] at hl
      obtain rfl : j = 0 := by omega
      exact pathExp_dobs_zero z 0 f l (ih (by omega))
  | succ N IH =>
    induction l with
    | nil => exact pathExp_const z _ 1
    | cons b l ih =>
      obtain ⟨j, f⟩ := b
      simp only [List.map_cons, List.sum_cons] at hl
      rcases j with _ | j
      · exact pathExp_dobs_zero z _ f l (ih (by omega))
      · rw [pathExp_succ]
        have h1 (w : F.State k) : pathExp w N (fun a =>
            dobs (N := N + 1) (Fin.cons z a) 0 ((j + 1, f) :: l)) = dchain w ((j, f) :: l) := by
          rw [← IH w ((j, f) :: l) (by simp only [List.map_cons, List.sum_cons]; omega)]
          congr 1
          ext a
          simp only [dobs, zero_add]
          rw [cons_cl, dobs_cons]
        simp_rw [h1]
        simp only [dchain, pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
where
  pathExp_dobs_zero (z : F.State k) (N : ℕ) (f : F.State k → ℝ)
      (l : List (ℕ × (F.State k → ℝ))) (h : pathExp z N (fun a => dobs a 0 l) = dchain z l) :
      pathExp z N (fun a => dobs a 0 ((0, f) :: l)) = dchain z ((0, f) :: l) := by
    have h1 : pathExp z N (fun a => dobs a 0 ((0, f) :: l)) =
        pathExp z N fun a => f z * dobs a 0 l := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : F.pathWeight k z a = 0
      · simp [ha]
      · simp only [dobs, zero_add]
        rw [cl_zero, start_of_weight_ne ha]
    rw [h1, pathExp_mul, h]
    simp [dchain, Matrix.one_apply]

/-- A bound for one transition from every state holds for the increments of the path. -/
theorem pathExp_pair_le {g : F.State k → F.State k → ℝ} {B : ℝ} {j : ℕ}
    (hB : ∀ w, ∑ y, (F.P k ^ j) w y * g w y ≤ B) (N i : ℕ) (z : F.State k) (h : i + j ≤ N) :
    pathExp z N (fun a => g (a (cl N i)) (a (cl N (i + j)))) ≤ B := by
  induction i generalizing N z with
  | zero =>
    have h1 := pathExp_dobs N z [(j, g z)] (by simpa using h)
    simp only [dobs, dchain, mul_one, zero_add] at h1
    refine le_trans (le_of_eq ?_) (hB z)
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : F.pathWeight k z a = 0
    · simp [ha]
    · beta_reduce
      rw [cl_zero, start_of_weight_ne ha, zero_add]
  | succ i ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pathExp_succ]
    calc _ ≤ ∑ w, F.P k z w * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (D.P_nonneg z w)
          have := ih N w (by omega)
          simp only [show i + 1 + j = i + j + 1 by omega, cons_cl]
          exact this
      _ = B := by rw [← Finset.sum_mul, D.sum_P, one_mul]

end Markov

/-! ### The law of the interpolated path -/

section Law

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- The number of steps that matter up to time `T`. -/
noncomputable def steps (F : FiberFamily D) (k : ℕ) (T : ℝ) : ℕ := ⌈T * (F.scale k : ℝ) ^ 2⌉₊

/-- The projected path. -/
noncomputable def track (k : ℕ) {N : ℕ} (a : Fin (N + 1) → F.State k) : Fin (N + 1) → S.V :=
  fun i => S.pos k (a i)

theorem integral_pathLaw (k : ℕ) (T : ℝ) (z : F.State k) (Φ : C(Icc 0 T, S.V) → ℝ) :
    ∫ ω, Φ ω ∂S.pathLaw k T z =
      pathExp z (steps F k T) fun a => Φ (interp ((F.scale k : ℝ) ^ 2) T (track S k a)) := by
  have hint (a : Fin (steps F k T + 1) → F.State k) : Integrable Φ
      (ENNReal.ofReal (F.pathWeight k z a) •
        Measure.dirac (interp ((F.scale k : ℝ) ^ 2) T fun i => S.pos k (a i))) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [ScalingLimit.pathLaw]
  refine (integral_finsetSum_measure fun a _ => hint a).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (F.pathWeight_nonneg k z a),
    smul_eq_mul]
  rfl

theorem ae_pathLaw (k : ℕ) (T : ℝ) (z : F.State k) {p : C(Icc 0 T, S.V) → Prop}
    (h : ∀ a : Fin (steps F k T + 1) → F.State k, F.pathWeight k z a ≠ 0 →
      p (interp ((F.scale k : ℝ) ^ 2) T (track S k a))) : ∀ᵐ ω ∂S.pathLaw k T z, p ω := by
  rw [ae_iff, ScalingLimit.pathLaw, sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero, Measure.dirac_apply]
  by_cases ha : F.pathWeight k z a = 0
  · exact .inl ha.le
  · exact .inr (indicator_of_notMem (s := {ω | ¬ p ω}) (fun hn => absurd (h a ha) hn) _)

theorem clock_le_steps (k : ℕ) {s T : ℝ} (h : s ≤ T) :
    s * (F.scale k : ℝ) ^ 2 ≤ steps F k T :=
  (mul_le_mul_of_nonneg_right h (by positivity)).trans (Nat.le_ceil _)

/-- The interpolated path stays in `K`, by convexity. -/
theorem ae_mem_body (k : ℕ) (T : ℝ) (z : F.State k) :
    ∀ᵐ ω ∂S.pathLaw k T z, ∀ t, ω t ∈ S.body := by
  have hc : Convex ℝ S.body := (Columns.convex_K S).linear_preimage S.V.subtype
  refine ae_pathLaw S k T z fun a _ t => ?_
  exact poly_mem _ hc (fun i => S.pos_mem_body k (a i)) (mul_nonneg t.2.1 (by positivity))
    (clock_le_steps k t.2.2)

/-- The path starts at the projection of the starting state. -/
theorem ae_start (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (z : F.State k) :
    ∀ᵐ ω ∂S.pathLaw k T z, ω ⟨0, left_mem_Icc.2 hT⟩ = S.pos k z := by
  refine ae_pathLaw S k T z fun a ha => ?_
  rw [interp_eq_poly, zero_mul]
  have := poly_natCast (track S k a) 0
  rw [Fin.val_zero, Nat.cast_zero] at this
  rw [this, track, start_of_weight_ne ha]

/-- The projection to `K` does not increase distances, so `X_L` is Lipschitz with constant `C / L`
for the graph distance. The constant depends on `D` only. -/
theorem exists_dist_pos_le (D : MoveData m n) : ∃ A : ℝ, 0 < A ∧ ∀ (F : FiberFamily D)
    (S : ScalingLimit F) (k : ℕ) (x y : F.State k),
      dist (S.pos k x) (S.pos k y) ≤ A / F.scale k * (F.graph k).dist x y := by
  obtain ⟨c, H, hc, -, h⟩ := Geometry.family_dist_scaled D
  refine ⟨c⁻¹, inv_pos.2 hc, fun F S k x y => ?_⟩
  have hL := F.scale_cast_pos k
  have h1 : dist (S.pos k x) (S.pos k y) ≤ dist (S.scaled k x) (S.scaled k y) :=
    Columns.dist_nearestPoint_nearestPoint_le S.isCompact (Columns.convex_K S) S.nonempty_K _ _
  refine h1.trans ?_
  have h2 := (h F S k x y).1
  rw [div_mul_eq_mul_div, le_div_iff₀ hL, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

theorem dist_track_le {A : ℝ} {k : ℕ} (hA : 0 < A)
    (h : ∀ x y : F.State k, dist (S.pos k x) (S.pos k y) ≤ A / F.scale k * (F.graph k).dist x y)
    {N : ℕ} {z : F.State k} {a : Fin (N + 1) → F.State k} (ha : F.pathWeight k z a ≠ 0)
    (i : Fin N) : dist (track S k a i.succ) (track S k a i.castSucc) ≤ A / F.scale k := by
  have h1 : ((F.graph k).dist (a i.succ) (a i.castSucc) : ℝ) ≤ 1 := by
    exact_mod_cast dist_step_le_one ha i
  exact (h _ _).trans (mul_le_of_le_one_right (div_nonneg hA.le (Nat.cast_nonneg _)) h1)

/-- The path at the clock `u` is within one step of its value at the last mesh point. -/
theorem dist_poly_floor_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}
    {x : Fin (N + 1) → V} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i : Fin N, dist (x i.succ) (x i.castSucc) ≤ δ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ N) :
    dist (x (cl N ⌊u⌋₊)) (poly x u) ≤ δ := by
  have h2 := Nat.floor_le h0
  have h3 := (Nat.lt_floor_add_one u).le
  have h4 : ⌊u⌋₊ ≤ N := by exact_mod_cast h2.trans h1
  have h5 := poly_natCast x (cl N ⌊u⌋₊)
  rw [show ((cl N ⌊u⌋₊ : Fin (N + 1)) : ℕ) = ⌊u⌋₊ from min_eq_left h4] at h5
  rw [← h5]
  exact (dist_poly_le hδ0 hδ (Nat.cast_nonneg _) h2).trans
    (mul_le_of_le_one_right hδ0 (by linarith))

/-- **Fourth moments at all real times.** Increments shorter than the mesh are bounded by the speed
of the segments, longer ones by the moments at the mesh points. -/
theorem exists_moments (hM : Contract.MomentBounds D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : FiberFamily D) (S : ScalingLimit F) (k : ℕ) (T : ℝ) (z : F.State k) (s t : Icc 0 T),
      ∫ y, dist (y s) (y t) ^ 4 ∂S.pathLaw k T z ≤ C * |(s : ℝ) - t| ^ 2 := by
  obtain ⟨A, hA, hpos⟩ := exists_dist_pos_le D
  obtain ⟨B, hB⟩ := hM 4
  refine ⟨A ^ 4 * (1 + 8 * (16 + 4 * max B 0)), by positivity, fun F S k T z s t => ?_⟩
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · have := this t s (le_of_not_ge hst)
    rw [abs_sub_comm]
    simpa only [dist_comm] using this
  have hL := F.scale_cast_pos k
  set L : ℝ := (F.scale k : ℝ) with hLdef
  set δ : ℝ := A / L with hδ
  have hδ0 : 0 ≤ δ := div_nonneg hA.le hL.le
  set u := (s : ℝ) * L ^ 2 with hu
  set v := (t : ℝ) * L ^ 2 with hv
  set N := steps F k T with hN
  have hu0 : 0 ≤ u := mul_nonneg s.2.1 (by positivity)
  have huv : u ≤ v := mul_le_mul_of_nonneg_right hst (by positivity)
  have hvN : v ≤ N := clock_le_steps k t.2.2
  have hts : δ ^ 4 * (v - u) ^ 2 = A ^ 4 * |(s : ℝ) - t| ^ 2 := by
    rw [sq_abs, hδ, hu, hv]
    field_simp
    ring
  have hM0 : 0 ≤ max B 0 := le_max_right _ _
  rw [integral_pathLaw]
  simp only [interp_eq_poly]
  change pathExp z N (fun a => dist (poly (track S k a) u) (poly (track S k a) v) ^ 4) ≤ _
  have hfin : δ ^ 4 * (1 + 8 * (16 + 4 * max B 0)) * (v - u) ^ 2 =
      A ^ 4 * (1 + 8 * (16 + 4 * max B 0)) * |(s : ℝ) - t| ^ 2 := by
    linear_combination (1 + 8 * (16 + 4 * max B 0)) * hts
  rw [← hfin]
  rcases le_total (v - u) 1 with hshort | hlong
  · -- shorter than the mesh
    refine le_trans (pathExp_mono (Ψ := fun _ => δ ^ 4 * (v - u) ^ 2) fun a ha => ?_) ?_
    · have h1 := dist_poly_le hδ0 (dist_track_le S hA (hpos F S k) ha) hu0 huv
      calc _ ≤ (δ * (v - u)) ^ 4 := pow_le_pow_left₀ dist_nonneg h1 4
        _ = δ ^ 4 * (v - u) ^ 4 := mul_pow _ _ _
        _ ≤ δ ^ 4 * (v - u) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (sub_nonneg.2 huv) hshort (by norm_num)) (by positivity)
    · rw [pathExp_const]
      have : 0 ≤ δ ^ 4 * (v - u) ^ 2 * (8 * (16 + 4 * max B 0)) := by positivity
      linarith
  · -- longer than the mesh
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.floor_mono huv : ⌊u⌋₊ ≤ ⌊v⌋₊)
    have hv0 : 0 ≤ v := hu0.trans huv
    have hjN : ⌊u⌋₊ + j ≤ N := by
      rw [← hj]
      exact_mod_cast (Nat.floor_le hv0).trans hvN
    have hj2 : (j : ℝ) ≤ 2 * (v - u) := by
      have h1 := Nat.floor_le hv0
      have h2 := Nat.lt_floor_add_one u
      rw [hj] at h1
      push_cast at h1
      linarith
    set g : F.State k → F.State k → ℝ := fun x y => dist (S.pos k x) (S.pos k y) ^ 4 with hg
    have hpair := pathExp_pair_le (g := g) (B := δ ^ 4 * (max B 0 * (j : ℝ) ^ 2)) (j := j)
      (fun w => ?_) N ⌊u⌋₊ z hjN
    · refine le_trans (pathExp_mono (Ψ := fun a => 8 * (16 * δ ^ 4) +
        8 * g (a (cl N ⌊u⌋₊)) (a (cl N (⌊u⌋₊ + j)))) fun a ha => ?_) ?_
      · have hstep := dist_track_le S hA (hpos F S k) ha
        have h1 := dist_poly_floor_le hδ0 hstep hu0 (huv.trans hvN)
        have h2 := dist_poly_floor_le hδ0 hstep hv0 hvN
        rw [hj] at h2
        set d := dist (track S k a (cl N ⌊u⌋₊)) (track S k a (cl N (⌊u⌋₊ + j))) with hd
        have hd0 : 0 ≤ d := dist_nonneg
        have h3 : dist (poly (track S k a) u) (poly (track S k a) v) ≤ 2 * δ + d := by
          have := dist_triangle4 (poly (track S k a) u) (track S k a (cl N ⌊u⌋₊))
            (track S k a (cl N (⌊u⌋₊ + j))) (poly (track S k a) v)
          rw [dist_comm (poly (track S k a) u) (track S k a (cl N ⌊u⌋₊))] at this
          linarith
        calc _ ≤ (2 * δ + d) ^ 4 := pow_le_pow_left₀ dist_nonneg h3 4
          _ ≤ 2 ^ (4 - 1) * ((2 * δ) ^ 4 + d ^ 4) := add_pow_le (by positivity) hd0 4
          _ = 8 * (16 * δ ^ 4) + 8 * d ^ 4 := by ring
      · rw [pathExp_add, pathExp_const, pathExp_mul]
        have h1 : (1 : ℝ) ≤ (v - u) ^ 2 := one_le_pow₀ hlong
        have h2 : (j : ℝ) ^ 2 ≤ 4 * (v - u) ^ 2 := by
          calc (j : ℝ) ^ 2 ≤ (2 * (v - u)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hj2 2
            _ = _ := by ring
        have h3 : δ ^ 4 * (max B 0 * (j : ℝ) ^ 2) ≤ δ ^ 4 * (max B 0 * (4 * (v - u) ^ 2)) := by
          gcongr
        have h4 : δ ^ 4 * 1 ≤ δ ^ 4 * (v - u) ^ 2 := by gcongr
        have h5 : 0 ≤ δ ^ 4 * (v - u) ^ 2 := by positivity
        nlinarith [hpair]
    · calc ∑ y, (F.P k ^ j) w y * g w y
          ≤ ∑ y, (F.P k ^ j) w y * (δ ^ 4 * ((F.graph k).dist w y : ℝ) ^ 4) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg' j w y)
            rw [← mul_pow]
            exact pow_le_pow_left₀ dist_nonneg (hpos F S k w y) 4
        _ = δ ^ 4 * ∑ y, (F.P k ^ j) w y * ((F.graph k).dist w y : ℝ) ^ 4 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ δ ^ 4 * (max B 0 * (j : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((hB F k j w).trans ?_) (by positivity)
            have h1 : √(j : ℝ) ^ 4 = (j : ℝ) ^ 2 := by
              rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg j)]
            rw [h1]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
where
  pow_nonneg' {F : FiberFamily D} {k : ℕ} (j : ℕ) (w y : F.State k) : 0 ≤ (F.P k ^ j) w y := by
    induction j generalizing w with
    | zero =>
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ j ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun u _ => mul_nonneg (D.P_nonneg w u) (ih u)

/-- Paths: fourth moments of the increments of the interpolated path. -/
theorem pathMoments (hM : Contract.MomentBounds D) : Contract.PathMoments S := by
  obtain ⟨C, -, h⟩ := exists_moments hM
  exact fun T _ => ⟨C, fun k z s t => h F S k T z s t⟩

end Law

end ReflectedFiber.Paths
