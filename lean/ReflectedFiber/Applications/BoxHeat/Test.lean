import ReflectedFiber.Applications.BoxHeat

/-!
# Checks of the box

* A step never changes two coordinates.
* The rectangle with sides `L` and `⌊√L⌋` has limiting time `8 H(ε)`, the path with its sole
  direction `4 H(ε)` (`paper/special.tex`, "Independent coordinate directions").
* The square with sides `L`: the integral of the paper, without any remaining hypothesis.
* Axioms of the public results.
-/

namespace ReflectedFiber.Applications.BoxHeat.Test

open Filter MeasureTheory Set Topology
open scoped Real

/-- States differing in two coordinates are not joined by one step. -/
theorem no_simultaneous_step {d : ℕ} [NeZero d] (B : Boxes d) (k : ℕ) {z w : B.family.State k}
    {i j : Fin d} (hij : i ≠ j) (hi : z.1 (lo i) ≠ w.1 (lo i)) (hj : z.1 (lo j) ≠ w.1 (lo j)) :
    B.family.P k z w = 0 := by
  classical
  have h (g : Fin (d + d) → ℤ) (hg : g ∈ (data d).moves) : g (lo i) = 0 ∨ g (lo j) = 0 := by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hg
    rcases eq_or_ne i l with rfl | hl
    · right; simp [hij.symm]
    · left; simp [hl]
  have hne : z ≠ w := by rintro rfl; exact hi rfl
  rw [FiberFamily.P, (data d).P_apply_of_ne hne, ite_eq_right]
  rintro (hg | hg)
  · rcases h _ hg with h | h <;> simp only [Pi.sub_apply] at h <;> omega
  · rcases h _ hg with h | h <;> simp only [Pi.sub_apply] at h <;> omega

theorem tendsto_self : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun k => (div_self (by positivity)).symm

theorem tendsto_sqrt :
    Tendsto (fun k : ℕ => (Nat.sqrt (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 1 / √((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))).const_div_atTop 1
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : (Nat.sqrt (k + 1) : ℝ) ≤ √((k + 1 : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
  rw [div_le_div_iff₀ hk (Real.sqrt_pos.2 hk), one_mul]
  calc _ ≤ √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) := by gcongr
    _ = _ := Real.mul_self_sqrt hk.le

/-- The path `0, …, L`. -/
def path : Boxes 1 where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  width k _ := k + 1
  a _ := 1
  tendsto_width _ := tendsto_self
  exists_pos := ⟨0, one_pos⟩

/-- "A path using its sole direction has time `4 H(ε)`." -/
theorem path_time {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (path.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (4 * H ε)) := by
  have h := mixing_limit_single path (j := 0) one_pos
    (fun i hi => (hi (Subsingleton.elim i 0)).elim) h0 h1
  rw [show 4 * ((1 : ℕ) : ℝ) * path.a 0 ^ 2 * H ε = 4 * H ε by
    change 4 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 * H ε = _; norm_num] at h
  exact h

/-- The rectangle with sides `L` and `⌊√L⌋`. -/
def rectangle : Boxes 2 where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  width k := ![k + 1, Nat.sqrt (k + 1)]
  a := ![1, 0]
  tendsto_width := Fin.forall_fin_two.2 ⟨tendsto_self, tendsto_sqrt⟩
  exists_pos := ⟨0, one_pos⟩

/-- "A rectangle of side lengths `L` and `⌊√L⌋` has limiting time `8 H(ε)`." -/
theorem rectangle_time {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (rectangle.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (8 * H ε)) := by
  have h := mixing_limit_single rectangle (j := 0) one_pos
    (Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ => rfl⟩) h0 h1
  rw [show 4 * ((2 : ℕ) : ℝ) * rectangle.a 0 ^ 2 * H ε = 8 * H ε by
    change 4 * ((2 : ℕ) : ℝ) * (1 : ℝ) ^ 2 * H ε = _; norm_num] at h
  exact h

/-- The square with sides `L`. -/
def square : Boxes 2 where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  width k _ := k + 1
  a _ := 1
  tendsto_width _ := tendsto_self
  exists_pos := ⟨0, one_pos⟩

/-- The threshold `1 / 4` of the square, stated with the integral of the paper. -/
theorem square_time : ∃ τ, 0 < τ ∧
    1 / 2 * ∫ y in Icc (0 : Fin 2 → ℝ) 1, |∏ i, K (τ / 8) 0 (y i) - 1| = 1 / 4 ∧
      Tendsto (fun k => (square.family.mixTime k (1 / 4) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
        (𝓝 τ) := by
  obtain ⟨τ, h1, h2, -, h3⟩ := mixing_limit square (ε := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨τ, h1, ?_, h3⟩
  rw [profile_of_pos square fun _ => one_pos] at h2
  have e (i : Fin 2) : τ / (4 * ((2 : ℕ) : ℝ) * square.a i ^ 2) = τ / 8 := by
    change τ / (4 * ((2 : ℕ) : ℝ) * (1 : ℝ) ^ 2) = _
    norm_num
  simpa only [e] using h2

end ReflectedFiber.Applications.BoxHeat.Test

open ReflectedFiber.Applications.BoxHeat

#check @effective
#check @form_eq
#check @map_vol
#check @P_mode
#check @density_eq
#check @tendsto_density
#check @kernelLimit
#check @explicit_kernelLimit
#check @heat_eq
#check @fold_le
#check @fold_corner
#check @tv_eq
#check @corner_worst
#check @worst_eq
#check @profile_of_pos
#check @profile_strictAnti
#check @profile_limit
#check @mixing_limit
#check @H_spec
#check @mixing_limit_single
#check @tendsto_eigenvalue
#check @first_eigenvalue
#print axioms effective
#print axioms form_eq
#print axioms map_vol
#print axioms P_mode
#print axioms density_eq
#print axioms tendsto_density
#print axioms kernelLimit
#print axioms explicit_kernelLimit
#print axioms heat_eq
#print axioms fold_le
#print axioms fold_corner
#print axioms tv_eq
#print axioms corner_worst
#print axioms worst_eq
#print axioms profile_of_pos
#print axioms profile_strictAnti
#print axioms profile_limit
#print axioms mixing_limit
#print axioms H_spec
#print axioms mixing_limit_single
#print axioms tendsto_eigenvalue
#print axioms first_eigenvalue
#print axioms Test.no_simultaneous_step
#print axioms Test.path_time
#print axioms Test.rectangle_time
#print axioms Test.square_time
