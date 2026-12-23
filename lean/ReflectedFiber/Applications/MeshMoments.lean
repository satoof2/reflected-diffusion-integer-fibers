import ReflectedFiber.GaussianHeat
import ReflectedFiber.Paths.Walk

/-!
# Moments of every order of the projected walk

Chapter 37 of the paper, `paper/kernels.tex`, "Uniform moment control". For every integer `p` there
is a constant `C`, depending on the move data `D` and on `p` only, with

  `E |X_L Z_m - X_L Z_l| ^ p ≤ C (|m - l| / L²) ^ (p / 2)`

for all initial laws, all scales and all mesh times. The exponent `p / 2` is real, so odd orders are
included. The paper states this for `p ≥ 4`; the restriction is not needed.

* `lawExp`: the expectation over paths of `N` steps whose starting state has the law `ν`.
* `pathExp_pair`, `lawExp_pair`: conditioning on the state at the earlier time, as an equality.
* `transition_moment`: the bound for the walk from one state, from `Gaussian.momentBounds_holds`
 and the nonexpansive projection (`Paths.exists_dist_pos_le`, Paths).
* `mesh_moments`: the displayed bound.
* `pathLawFrom`, `path_moments`: the same bound for the interpolated path at all real times. The
  paper states it for the fourth moment only.
* `path_mesh_moments`: `path_moments` at the times `l / L²` and `m / L²`.

`ReflectedFiber.GaussianHeat` is not a module, so this file cannot use the `module` header.
-/

open MeasureTheory Set
open ReflectedFiber.Paths

namespace ReflectedFiber.MeshMoments

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {k : ℕ}

/-! ### Powers with the exponent `p / 2` -/

theorem rpow_half {x : ℝ} (hx : 0 ≤ x) (p : ℕ) : x ^ ((p : ℝ) / 2) = √x ^ p := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-! ### Arbitrary initial laws -/

/-- `ν` is a probability law on the states. -/
def IsLaw (ν : F.State k → ℝ) : Prop := (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1

/-- The expectation over paths of `N` steps whose starting state has the law `ν`. -/
noncomputable def lawExp (ν : F.State k → ℝ) (N : ℕ) (Φ : (Fin (N + 1) → F.State k) → ℝ) : ℝ :=
  ∑ z, ν z * pathExp z N Φ

/-- An average over the starting state of quantities below `B` is below `B`. -/
theorem average_le {ν f : F.State k → ℝ} {B : ℝ} (hν : IsLaw ν)
    (h : ∀ z, f z ≤ B) : ∑ z, ν z * f z ≤ B :=
  calc _ ≤ ∑ z, ν z * B := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (hν.1 z)
    _ = B := by rw [← Finset.sum_mul, hν.2, one_mul]

theorem sum_mul_sum_assoc {ι : Type*} [Fintype ι] (f G : ι → ℝ) (M : ι → ι → ℝ) :
    ∑ w, f w * ∑ v, M w v * G v = ∑ v, (∑ w, f w * M w v) * G v := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem cl_of_le {N i : ℕ} (h : i ≤ N) : cl N i = ⟨i, Nat.lt_succ_of_le h⟩ :=
  Fin.ext (min_eq_left h)

/-- Conditioning on the state at the earlier time `i`. -/
theorem pathExp_pair (g : F.State k → F.State k → ℝ) (j N i : ℕ) (z : F.State k)
    (h : i + j ≤ N) : pathExp z N (fun a => g (a (cl N i)) (a (cl N (i + j)))) =
      ∑ w, (F.P k ^ i) z w * ∑ y, (F.P k ^ j) w y * g w y := by
  induction i generalizing N z with
  | zero =>
    have h1 := pathExp_dobs N z [(j, g z)] (by simpa using h)
    simp only [dobs, dchain, mul_one, zero_add] at h1
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : F.pathWeight k z a = 0
    · simp [ha]
    · beta_reduce
      rw [cl_zero, start_of_weight_ne ha, zero_add]
  | succ i ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pathExp_succ]
    simp only [show i + 1 + j = i + j + 1 by omega, cons_cl]
    simp_rw [ih N _ (show i + j ≤ N by omega), pow_succ' (F.P k) i, Matrix.mul_apply]
    exact sum_mul_sum_assoc _ _ _

/-- The same for an arbitrary initial law. The state at time `i` has the law `ν P ^ i`. -/
theorem lawExp_pair (ν : F.State k → ℝ) (g : F.State k → F.State k → ℝ) {N i j : ℕ}
    (h : i + j ≤ N) : lawExp ν N (fun a => g (a (cl N i)) (a (cl N (i + j)))) =
      ∑ w, (∑ z, ν z * (F.P k ^ i) z w) * ∑ y, (F.P k ^ j) w y * g w y := by
  simp_rw [lawExp, pathExp_pair g j N i _ h]
  exact sum_mul_sum_assoc _ _ _

/-! ### The bound at the mesh times -/

/-- The moments after `j` steps from an arbitrary state. The constant depends on `D` and `p`. -/
theorem transition_moment (D : MoveData m n) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : FiberFamily D) (S : ScalingLimit F) (k j : ℕ) (w : F.State k),
      ∑ y, (F.P k ^ j) w y * dist (S.pos k w) (S.pos k y) ^ p ≤
        C * ((j : ℝ) / (F.scale k : ℝ) ^ 2) ^ ((p : ℝ) / 2) := by
  obtain ⟨A, hA, hpos⟩ := exists_dist_pos_le D
  obtain ⟨B, hB⟩ := Gaussian.momentBounds_holds D p
  refine ⟨A ^ p * max B 0, by positivity, fun F S k j w => ?_⟩
  have hL := F.scale_cast_pos k
  set L : ℝ := (F.scale k : ℝ)
  have hδ0 : 0 ≤ A / L := div_nonneg hA.le hL.le
  calc ∑ y, (F.P k ^ j) w y * dist (S.pos k w) (S.pos k y) ^ p
      ≤ ∑ y, (F.P k ^ j) w y * ((A / L) ^ p * ((F.graph k).dist w y : ℝ) ^ p) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Gaussian.P_pow_nonneg j w y)
        rw [← mul_pow]
        exact pow_le_pow_left₀ dist_nonneg (hpos F S k w y) p
    _ = (A / L) ^ p * ∑ y, (F.P k ^ j) w y * ((F.graph k).dist w y : ℝ) ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (A / L) ^ p * (max B 0 * √(j : ℝ) ^ p) := by
        refine mul_le_mul_of_nonneg_left ((hB F k j w).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = A ^ p * max B 0 * ((j : ℝ) / L ^ 2) ^ ((p : ℝ) / 2) := by
        rw [rpow_half (by positivity), Real.sqrt_div (Nat.cast_nonneg j), Real.sqrt_sq hL.le,
          div_pow, div_pow]
        ring

/-- **Moments of every order at the mesh times**, for every initial law `ν`, every number `N` of
steps and all `l, l' ≤ N`. The constant depends on `D` and `p` only. -/
theorem mesh_moments (D : MoveData m n) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : FiberFamily D) (S : ScalingLimit F) (k : ℕ) (ν : F.State k → ℝ),
      IsLaw ν → ∀ (N : ℕ) (l l' : Fin (N + 1)),
        lawExp ν N (fun a => dist (S.pos k (a l')) (S.pos k (a l)) ^ p) ≤
          C * (|(l' : ℝ) - l| / (F.scale k : ℝ) ^ 2) ^ ((p : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := transition_moment D p
  refine ⟨C, hC, fun F S k ν hν N l l' => ?_⟩
  wlog hl : (l : ℕ) ≤ l' generalizing l l'
  · have := this l' l (le_of_not_ge hl)
    rw [abs_sub_comm]
    simpa only [dist_comm] using this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hl
  have hN : (l : ℕ) + j ≤ N := hj ▸ Nat.le_of_lt_succ l'.2
  have e : (l : Fin (N + 1)) = cl N l := (cl_of_le (Nat.le_of_lt_succ l.2)).symm
  have e' : (l' : Fin (N + 1)) = cl N (l + j) := by rw [cl_of_le hN]; exact Fin.ext hj
  have hd : |(l' : ℝ) - l| = j := by rw [hj]; push_cast; simp
  rw [hd]
  refine average_le hν fun z => ?_
  have := pathExp_pair_le (g := fun x y => dist (S.pos k x) (S.pos k y) ^ p) (h F S k j) N l z hN
  rw [← e, ← e'] at this
  simpa only [dist_comm] using this

/-! ### The interpolated path at all real times -/

/-- The law of the interpolated path whose starting state has the law `ν`. -/
noncomputable def pathLawFrom (S : ScalingLimit F) (k : ℕ) (T : ℝ) (ν : F.State k → ℝ) :
    Measure C(Icc 0 T, S.V) := ∑ z, ENNReal.ofReal (ν z) • S.pathLaw k T z

theorem isProbabilityMeasure_pathLawFrom (S : ScalingLimit F) (T : ℝ) {ν : F.State k → ℝ}
    (hν : IsLaw ν) : IsProbabilityMeasure (pathLawFrom S k T ν) where
  measure_univ := by
    simp only [pathLawFrom, sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hν.1 z, hν.2, ENNReal.ofReal_one]

open Classical in
/-- The point mass at `z` gives the law `ScalingLimit.pathLaw` of Theorem C. -/
theorem pathLawFrom_single (S : ScalingLimit F) (T : ℝ) (z : F.State k) :
    pathLawFrom S k T (Pi.single z 1) = S.pathLaw k T z := by
  rw [pathLawFrom, Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · simp

theorem integrable_pathLaw (S : ScalingLimit F) (T : ℝ) (z : F.State k)
    (Φ : C(Icc 0 T, S.V) → ℝ) : Integrable Φ (S.pathLaw k T z) := by
  rw [ScalingLimit.pathLaw]
  exact integrable_finsetSum_measure.2 fun a _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The integral is the expectation over the paths of the walk. -/
theorem integral_pathLawFrom (S : ScalingLimit F) (T : ℝ) {ν : F.State k → ℝ}
    (hν : IsLaw ν) (Φ : C(Icc 0 T, S.V) → ℝ) :
    ∫ ω, Φ ω ∂pathLawFrom S k T ν =
      lawExp ν (steps F k T) fun a => Φ (interp ((F.scale k : ℝ) ^ 2) T (track S k a)) := by
  rw [pathLawFrom, integral_finsetSum_measure fun z _ =>
    (integrable_pathLaw S T z Φ).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hν.1 z), smul_eq_mul, integral_pathLaw]

/-- **Moments of every order at all real times**, for every initial law. The constant depends on
`D` and `p` only, not on the horizon `T`. -/
theorem path_moments (D : MoveData m n) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : FiberFamily D) (S : ScalingLimit F) (k : ℕ) (T : ℝ) (ν : F.State k → ℝ),
      IsLaw ν → ∀ s t : Icc 0 T,
        ∫ y, dist (y s) (y t) ^ p ∂pathLawFrom S k T ν ≤ C * |(s : ℝ) - t| ^ ((p : ℝ) / 2) := by
  obtain ⟨A, hA, hpos⟩ := exists_dist_pos_le D
  obtain ⟨B, hB0, hB⟩ := transition_moment D p
  refine ⟨A ^ p + 2 ^ (p - 1) * ((2 * A) ^ p + B * √2 ^ p), by positivity,
    fun F S k T ν hν s t => ?_⟩
  rw [integral_pathLawFrom S T hν]
  refine average_le hν fun z => ?_
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · have := this t s (le_of_not_ge hst)
    rw [abs_sub_comm]
    simpa only [dist_comm] using this
  rw [rpow_half (abs_nonneg _), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  have hL := F.scale_cast_pos k
  set L : ℝ := (F.scale k : ℝ) with hLdef
  set δ : ℝ := A / L with hδ
  have hδ0 : 0 ≤ δ := div_nonneg hA.le hL.le
  set u := (s : ℝ) * L ^ 2 with hu
  set v := (t : ℝ) * L ^ 2 with hv
  set N := steps F k T with hN
  set r := √((t : ℝ) - s) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := mul_nonneg s.2.1 (by positivity)
  have huv : u ≤ v := mul_le_mul_of_nonneg_right hst (by positivity)
  have hvN : v ≤ N := clock_le_steps k t.2.2
  have hvu : v - u = ((t : ℝ) - s) * L ^ 2 := by rw [hu, hv]; ring
  have hsq : √(v - u) = r * L := by
    rw [hvu, Real.sqrt_mul (sub_nonneg.2 hst), Real.sqrt_sq hL.le]
  have hδr : δ * √(v - u) = A * r := by rw [hsq, hδ]; field_simp
  simp only [interp_eq_poly]
  change pathExp z N (fun a => dist (poly (track S k a) u) (poly (track S k a) v) ^ p) ≤ _
  rcases le_total (v - u) 1 with hshort | hlong
  · -- shorter than the mesh
    refine (pathExp_mono (Ψ := fun _ => (A * r) ^ p) fun a ha => ?_).trans ?_
    · refine pow_le_pow_left₀ dist_nonneg ?_ p
      refine (dist_poly_le hδ0 (dist_track_le S hA (hpos F S k) ha) hu0 huv).trans ?_
      rw [← hδr]
      refine mul_le_mul_of_nonneg_left ?_ hδ0
      exact Real.le_sqrt_of_sq_le (by nlinarith [sub_nonneg.2 huv])
    · rw [pathExp_const, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_add_of_nonneg_right (by positivity)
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
    have hδle : δ ≤ A * r := by
      rw [← hδr]
      exact le_mul_of_one_le_right hδ0 (Real.one_le_sqrt.2 hlong)
    have hjr : ((j : ℝ) / L ^ 2) ^ ((p : ℝ) / 2) ≤ (√2 * r) ^ p := by
      rw [rpow_half (by positivity), hr, ← Real.sqrt_mul (by norm_num)]
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) p
      rw [div_le_iff₀ (by positivity)]
      linarith
    set g : F.State k → F.State k → ℝ := fun x y => dist (S.pos k x) (S.pos k y) ^ p with hg
    have hpair := pathExp_pair_le (g := g) (hB F S k j) N ⌊u⌋₊ z hjN
    refine (pathExp_mono (Ψ := fun a => 2 ^ (p - 1) * (2 * A * r) ^ p +
      2 ^ (p - 1) * g (a (cl N ⌊u⌋₊)) (a (cl N (⌊u⌋₊ + j)))) fun a ha => ?_).trans ?_
    · have hstep := dist_track_le S hA (hpos F S k) ha
      have h1 := dist_poly_floor_le hδ0 hstep hu0 (huv.trans hvN)
      have h2 := dist_poly_floor_le hδ0 hstep hv0 hvN
      rw [hj] at h2
      set d := dist (track S k a (cl N ⌊u⌋₊)) (track S k a (cl N (⌊u⌋₊ + j))) with hd
      have hd0 : 0 ≤ d := dist_nonneg
      have h3 : dist (poly (track S k a) u) (poly (track S k a) v) ≤ 2 * A * r + d := by
        have := dist_triangle4 (poly (track S k a) u) (track S k a (cl N ⌊u⌋₊))
          (track S k a (cl N (⌊u⌋₊ + j))) (poly (track S k a) v)
        rw [dist_comm (poly (track S k a) u) (track S k a (cl N ⌊u⌋₊))] at this
        linarith
      calc _ ≤ (2 * A * r + d) ^ p := pow_le_pow_left₀ dist_nonneg h3 p
        _ ≤ 2 ^ (p - 1) * ((2 * A * r) ^ p + d ^ p) := add_pow_le (by positivity) hd0 p
        _ = 2 ^ (p - 1) * (2 * A * r) ^ p + 2 ^ (p - 1) * d ^ p := by ring
    · rw [pathExp_add, pathExp_const, pathExp_mul]
      have h1 : pathExp z N (fun a => g (a (cl N ⌊u⌋₊)) (a (cl N (⌊u⌋₊ + j)))) ≤
          B * (√2 * r) ^ p := hpair.trans (mul_le_mul_of_nonneg_left hjr hB0)
      have h2 : 0 ≤ A ^ p * r ^ p := by positivity
      calc _ ≤ 2 ^ (p - 1) * (2 * A * r) ^ p + 2 ^ (p - 1) * (B * (√2 * r) ^ p) := by gcongr
        _ = 2 ^ (p - 1) * ((2 * A) ^ p + B * √2 ^ p) * r ^ p := by
            rw [mul_pow (2 * A) r, mul_pow (√2) r]; ring
        _ ≤ _ := by rw [add_mul (A ^ p)]; linarith

/-- The path law at the mesh times `l / L²` and `l' / L²` in `[0, T]`. -/
theorem path_mesh_moments (D : MoveData m n) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : FiberFamily D) (S : ScalingLimit F) (k : ℕ) (T : ℝ) (ν : F.State k → ℝ),
      IsLaw ν → ∀ (l l' : ℕ)
        (h : (l : ℝ) / (F.scale k : ℝ) ^ 2 ∈ Icc 0 T)
        (h' : (l' : ℝ) / (F.scale k : ℝ) ^ 2 ∈ Icc 0 T),
        ∫ y, dist (y ⟨_, h'⟩) (y ⟨_, h⟩) ^ p ∂pathLawFrom S k T ν ≤
          C * (|(l' : ℝ) - l| / (F.scale k : ℝ) ^ 2) ^ ((p : ℝ) / 2) := by
  obtain ⟨C, hC, H⟩ := path_moments D p
  refine ⟨C, hC, fun F S k T ν hν l l' h h' => (H F S k T ν hν _ _).trans_eq ?_⟩
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (F.scale k : ℝ) ^ 2)]

end ReflectedFiber.MeshMoments
