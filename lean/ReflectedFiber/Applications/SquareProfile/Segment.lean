import ReflectedFiber.Applications.SquareProfile.Profile
import ReflectedFiber.Applications.SquareProfile.SegmentWalk
import ReflectedFiber.Applications.SquareProfile.SegmentVolume

/-! The continuous statements of `prop:segment` (`paper/square.tex`, lines 289–309): the density on
the segment `x(u)`, and the maximality of both endpoints. The general theorem of chapter 74 and the
explicit limit of Interval are limits of the same walk, hence equal. -/
noncomputable section
namespace ReflectedFiber.SquareProfile
open FiberMix FiberMix.Rect Filter Set MeasureTheory Topology SquareMesh Test Prescribed Applications
open SquareBridge (relativeBody translate center bodyUniform)

/-! ### The density -/

private theorem scaled_eq (m : ℕ) (x : Point 2 (m+1)) :
    scaled 2 x = seg (((x.val (0,0) : ℤ):ℝ) / ((m+1:ℕ):ℝ)) := by
  have a := Table.row x 0
  have b := Table.row x 1
  have c := Table.col x 0
  simp only [Fin.sum_univ_two, margin] at a b c
  have h : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
  ext ⟨i,j⟩
  change ((x.val (i,j) : ℤ):ℝ) / ((m+1:ℕ):ℝ) = if i = j then _ else _
  have h1 : 1 - ((x.val (0,0) : ℤ):ℝ) / ((m+1:ℕ):ℝ) =
      (((m+1:ℕ):ℝ) - ((x.val (0,0) : ℤ):ℝ)) / ((m+1:ℕ):ℝ) := by field_simp
  rw [h1]
  fin_cases i <;> fin_cases j <;> simp <;> congr 1
  · have : x.val (0,1) = ((m+1:ℕ):ℤ) - x.val (0,0) := by omega
    rw [this]; push_cast; ring
  · have : x.val (1,0) = ((m+1:ℕ):ℤ) - x.val (0,0) := by omega
    rw [this]; push_cast; ring
  · have : x.val (1,1) = x.val (0,0) := by omega
    rw [this]

private theorem coord_pos (m : ℕ) (z : segFamily.State m) :
    Interval.coord (segLimit.pos m z) = ((idx z : ℤ):ℝ) / ((m+1:ℕ):ℝ) := by
  obtain ⟨i,hi,rfl⟩ := exists_st z
  have hmem : segPoint ((i : ℝ) / (m + 1 : ℕ)) ∈ segLimit.K := by
    refine ⟨_, ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hi
  have h := dist_nearestPoint_le segLimit.isCompact (segLimit.scaled m (st m i hi)) hmem
  rw [scaled_st, dist_self] at h
  have he : (segLimit.pos m (st m i hi)).val = segPoint ((i : ℝ) / (m + 1 : ℕ)) := by
    change nearestPoint segLimit.K (segLimit.scaled m _) = _
    rw [scaled_st]
    exact (dist_le_zero.mp h).symm
  rw [idx_st]
  exact congrArg (fun v : E 2 => v 0) he

private def grid (u : ℝ) (m : ℕ) : segFamily.State m :=
  st m (min ⌊u*((m+1:ℕ):ℝ)⌋₊ (m+1)) (min_le_right _ _)

private theorem grid_tendsto {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Tendsto (fun m => ((idx (grid u m) : ℤ):ℝ) / ((m+1:ℕ):ℝ)) atTop (𝓝 u) := by
  have h : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine ((tendsto_nat_floor_mul_div_atTop hu.1).comp h).congr fun m => ?_
  have hle : ⌊u*((m+1:ℕ):ℝ)⌋₊ ≤ m+1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hu.2)
  rw [grid, idx_st, min_eq_left hle, Int.cast_natCast]
  rfl

/-- Tables and points of the interval family along a grid sequence tending to `u`. -/
private theorem exists_grid {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ (i : ∀ m, segFamily.State m) (x : ∀ m, Point 2 (m+1)), (∀ m, row m (x m) = i m) ∧
      Tendsto (fun m => Interval.coord (segLimit.pos m (i m))) atTop (𝓝 u) ∧
      Tendsto (fun m => scaled 2 (x m)) atTop (𝓝 (seg u)) := by
  have hx (m : ℕ) : scaled 2 ((row m).symm (grid u m)) =
      seg (((idx (grid u m) : ℤ):ℝ) / ((m+1:ℕ):ℝ)) := by
    have h : ((row m).symm (grid u m)).val (0,0) = idx (grid u m) :=
      congrArg idx ((row m).apply_symm_apply (grid u m))
    rw [scaled_eq, h]
  refine ⟨grid u, fun m => (row m).symm (grid u m), fun m => (row m).apply_symm_apply _,
    (grid_tendsto hu).congr fun m => (coord_pos m _).symm, ?_⟩
  exact ((continuous_seg.tendsto u).comp (grid_tendsto hu)).congr fun m => (hx m).symm

private theorem heatE_tendsto {t : ℝ} (ht : 0 < t) {a b : ℕ → SquareBridge.E 2}
    {x y : SquareBridge.E 2} (ha : ∀ m, a m ∈ SquareBridge.Body 2 1)
    (hb : ∀ m, b m ∈ SquareBridge.Body 2 1) (hx : x ∈ SquareBridge.Body 2 1)
    (hy : y ∈ SquareBridge.Body 2 1) (la : Tendsto a atTop (𝓝 x)) (lb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun m => heatE 2 t (a m) (b m)) atTop (𝓝 (heatE 2 t x y)) := by
  have h := (heat_spec 2).continuousOn (t, rel 2 x, rel 2 y) ⟨ht, rel_mem 2 hx, rel_mem 2 hy⟩
  have l : Tendsto (fun m => (t, rel 2 (a m), rel 2 (b m))) atTop
      (𝓝 (t, rel 2 x, rel 2 y)) := tendsto_const_nhds.prodMk_nhds
    ((((continuous_rel 2).tendsto x).comp la).prodMk_nhds (((continuous_rel 2).tendsto y).comp lb))
  exact h.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun m =>
    ⟨ht, rel_mem 2 (ha m), rel_mem 2 (hb m)⟩⟩)

private theorem series_tendsto {f : ℝ → ℝ} (hf : Continuous f) {p q : ℕ → ℝ} {u w : ℝ}
    (hp : Tendsto p atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 w)) :
    Tendsto (fun m => 1 + (f (p m - q m) + f (p m + q m))) atTop
      (𝓝 (1 + (f (u-w) + f (u+w)))) :=
  tendsto_const_nhds.add (((hf.tendsto _).comp (hp.sub hq)).add ((hf.tendsto _).comp (hp.add hq)))

/-- The densities of the two descriptions of the walk agree. -/
private theorem density_eq (m : ℕ) (t : ℝ) (x y : Point 2 (m+1)) :
    SquareMesh.density 2 m.succ_pos ⌊((m+1:ℕ):ℝ)^2*t⌋₊ x y =
      segFamily.density m (segFamily.clock m t) (row m x) (row m y) := by
  have hc : (Fintype.card (Point 2 (m+1)) : ℝ) = segFamily.card m := by
    exact_mod_cast Fintype.card_congr (row m)
  have hk : segFamily.clock m t = ⌊((m+1:ℕ):ℝ)^2*t⌋₊ := by rw [mul_comm]; rfl
  rw [hk, FiberFamily.density, ← hc]
  exact congrArg ((Fintype.card (Point 2 (m+1)) : ℝ) * ·) (row_pow m _ x y)

/-- Reflected form of the density. -/
theorem heatE_series {t : ℝ} (ht : 0 < t) {u w : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) :
    heatE 2 t (seg u) (seg w) = 1 + (Interval.series t (u-w) + Interval.series t (u+w)) := by
  obtain ⟨i,x,hi,pi,px⟩ := exists_grid hu
  obtain ⟨j,y,hj,pj,py⟩ := exists_grid hw
  have l1 := heatE_tendsto ht (fun m => scaled_mem 2 m.succ_pos (x m))
    (fun m => scaled_mem 2 m.succ_pos (y m)) (seg_mem hu) (seg_mem hw) px py
  have l2 := series_tendsto (Interval.series_cont ht) pi pj
  refine tendsto_nhds_unique (l1.congr_dist ?_) l2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : (SquareBridge.d 2 : ℝ) = 1 := by norm_num [SquareBridge.d]
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (kernel_identified 2 t ht (ε/2) (half_pos hε)),
    Interval.explicit_kernel t ht (ε/2) (half_pos hε)] with m h1 h2
  have h1 := h1 m.succ_pos t le_rfl (x m) (y m)
  have h2 := h2 t le_rfl (i m) (j m)
  rw [hd, div_one] at h1
  have e := density_eq m t (x m) (y m)
  rw [hi, hj] at e
  rw [e] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- **`prop:segment`, the density**: exponents `j²π²t/4` and coefficients `2 cos(jπu) cos(jπw)`,
`j = n+1 ≥ 1`. -/
theorem segment_density {t : ℝ} (ht : 0 < t) {u w : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) : heatE 2 t (seg u) (seg w) = 1 + 2 * ∑' n : ℕ,
      Real.exp (-((n+1:ℕ):ℝ)^2 * Real.pi^2 * t / 4) *
        Real.cos (((n+1:ℕ):ℝ) * Real.pi * u) * Real.cos (((n+1:ℕ):ℝ) * Real.pi * w) := by
  have hc (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : Interval.coord.symm v ∈ segLimit.body := by
    refine ⟨v, hv, ?_⟩
    change _ = v • segPoint 1
    ext j
    fin_cases j <;> simp [segPoint]
  have h := Interval.heat_eq ht (hc u hu) (hc w hw)
  rw [Interval.heat_cosine ht (hc u hu) (hc w hw)] at h
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [heatE_series ht hu hw, ← h, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [show -(Real.pi^2*t/4)*((n+1:ℕ):ℝ)^2 = -((n+1:ℕ):ℝ)^2 * Real.pi^2 * t / 4 by ring,
    show u*((n+1:ℕ):ℝ)*Real.pi = ((n+1:ℕ):ℝ) * Real.pi * u by ring,
    show w*((n+1:ℕ):ℝ)*Real.pi = ((n+1:ℕ):ℝ) * Real.pi * w by ring]
  ring

/-! ### Both endpoints are worst -/

theorem F_seg {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    F 2 (seg u) t = Interval.distance t u := by
  rw [F_eq 2 _ ht, integral_seg, Interval.distance, intervalIntegral.integral_div]
  have : ∫ w in (0:ℝ)..1, |heatE 2 t (seg u) (seg w) - 1| =
      ∫ w in (0:ℝ)..1, |Interval.series t (u-w) + Interval.series t (u+w)| := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le zero_le_one] at hw
    simp only [heatE_series ht hu hw, add_sub_cancel_left]
  rw [this]
  ring

private theorem distance_one (t : ℝ) : Interval.distance t 1 = Interval.distance t 0 := by
  have h1 (v : ℝ) : Interval.series t (1+v) = Interval.series t (1-v) := by
    refine tsum_congr fun n => ?_
    have h : Real.cos ((1+v)*((n:ℝ)+1)*Real.pi) = Real.cos ((1-v)*((n:ℝ)+1)*Real.pi) := by
      rw [show (1+v)*((n:ℝ)+1)*Real.pi = -((1-v)*((n:ℝ)+1)*Real.pi) + ((n+1:ℕ):ℝ)*(2*Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [h]
  have h0 (v : ℝ) : Interval.series t (0-v) = Interval.series t (0+v) := by
    refine tsum_congr fun n => ?_
    rw [show (0-v)*((n:ℝ)+1)*Real.pi = -((0+v)*((n:ℝ)+1)*Real.pi) by ring, Real.cos_neg]
  have e1 : Interval.distance t 1 = ∫ v in (0:ℝ)..1,
      (fun s => |Interval.series t s + Interval.series t s| / 2) (1-v) :=
    intervalIntegral.integral_congr fun v _ => by
      change |_ + _| / 2 = |_ + _| / 2
      rw [h1]
  have e0 : Interval.distance t 0 = ∫ v in (0:ℝ)..1,
      (fun s => |Interval.series t s + Interval.series t s| / 2) v :=
    intervalIntegral.integral_congr fun v _ => by
      rw [h0, zero_add]
  rw [e1, e0]
  refine (intervalIntegral.integral_comp_sub_left
    (fun s => |Interval.series t s + Interval.series t s| / 2) 1).trans ?_
  rw [sub_self, sub_zero]

/-- **`prop:segment`, the endpoints**: at every `t > 0` both endpoints maximize the distance over
the whole polytope. -/
theorem segment_endpoint {t : ℝ} (ht : 0 < t) :
    (∀ x ∈ SquareBridge.Body 2 1, F 2 x t ≤ F 2 (seg 0) t) ∧ F 2 (seg 1) t = F 2 (seg 0) t := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x hx => ?_, by rw [F_seg ht o, F_seg ht z, distance_one]⟩
  obtain ⟨u,hu,rfl⟩ := exists_seg hx
  rw [F_seg ht hu, F_seg ht z]
  exact (Interval.endpoint ht u).1

/-! ### The inverse gap (`paper/evolution.tex`, last paragraph) -/

theorem inverse_gap (n : ℕ) :
    (1 - eigen n 1)⁻¹ = (Real.sin (Real.pi / (2*((n:ℝ)+1))) ^ 2)⁻¹ := by
  rw [eigen, Real.sin_sq, Nat.cast_one, one_mul]

theorem inverse_gap_limit : Tendsto (fun m : ℕ => (1 - eigen (m+1) 1)⁻¹ / ((m+1:ℕ):ℝ)^2) atTop
    (𝓝 (4 / Real.pi^2)) := by
  refine Interval.inverse_scaled_first_gap.congr fun m => ?_
  have h : eigen (m+1) 1 = lam m := by
    rw [eigen_eq_rate, Interval.rate, lam, Nat.cast_one, one_mul]
  have hs : (segFamily.scale m : ℝ) = ((m+1:ℕ):ℝ) := rfl
  rw [h, hs, mul_inv, div_eq_inv_mul]

end ReflectedFiber.SquareProfile
