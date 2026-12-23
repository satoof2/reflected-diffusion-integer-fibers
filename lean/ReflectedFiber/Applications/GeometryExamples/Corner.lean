import ReflectedFiber.Geometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# A thin rectangle

`paper/geometry.tex`, Chapter 22, "A thin rectangular example": the counting measure on the lattice
points of `[0, h] × [0, n]`, as the fibers of a fixed matrix with four columns.

* `card_corner`: the maximum-norm ball of radius `r ≥ 0` at each of the four corners has exactly
  `(1 + min h ⌊r⌋) (1 + min n ⌊r⌋)` points.
* `factor_doubling`, `corner_doubling`: each factor at most doubles when the radius doubles, so the
  doubling constant is `4` for all side lengths.
* `two_free_axes`, `one_free_axis`, `no_free_axis`: the growth rates `r²`, `h r` and `1` on the three
  ranges of the radius, with absolute constants.
* `tendsto_area_ratio`, `no_area_lower_bound`: a lower bound by a multiple of the area `r²` cannot
  hold with a constant independent of `h / n`.
-/

namespace ReflectedFiber.GeometryExamples.Corner

open Filter Topology
open ReflectedFiber.Geometry (coordBall mem_coordBall supAbs supAbs_le_iff)

/-- The rectangle in slack form, with one unit move for each side. -/
def data : MoveData 2 4 where
  A := !![1, 1, 0, 0; 0, 0, 1, 1]
  moves := {![1, -1, 0, 0], ![0, 0, 1, -1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- The side lengths. -/
def rhs (h n : ℕ) : Fin 2 → ℤ := ![h, n]

variable {h n : ℕ}

theorem mem_fiber {z : Fin 4 → ℤ} : z ∈ data.fiber (rhs h n) ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3) ∧ z 0 + z 1 = h ∧ z 2 + z 3 = n := by
  simp [MoveData.mem_fiber, data, rhs, funext_iff, dotProduct, Fin.sum_univ_four,
    Fin.forall_fin_succ]

/-- The lattice points `(i, j)` with `0 ≤ i ≤ h` and `0 ≤ j ≤ n` are the states. -/
def stateEquiv (h n : ℕ) : Fin (h + 1) × Fin (n + 1) ≃ data.fiber (rhs h n) where
  toFun p := ⟨![p.1, h - p.1, p.2, n - p.2], mem_fiber.2 (by simp; omega)⟩
  invFun z := (⟨(z.1 0).toNat, by have := mem_fiber.1 z.2; omega⟩,
    ⟨(z.1 2).toNat, by have := mem_fiber.1 z.2; omega⟩)
  left_inv p := by simp
  right_inv z := by
    have := mem_fiber.1 z.2
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp <;> omega

noncomputable instance : Fintype (data.fiber (rhs h n)) := Fintype.ofEquiv _ (stateEquiv h n)

/-- One of the four corners: each coordinate is at an end of its side. -/
def IsCorner (x : data.fiber (rhs h n)) : Prop := (x.1 0 = 0 ∨ x.1 1 = 0) ∧ (x.1 2 = 0 ∨ x.1 3 = 0)

/-- The distance in slack coordinates is the maximum norm in the rectangle. -/
theorem supAbs_sub_le_iff (x y : data.fiber (rhs h n)) (R : ℕ) :
    supAbs (x.1 - y.1) ≤ R ↔ |x.1 0 - y.1 0| ≤ R ∧ |x.1 2 - y.1 2| ≤ R := by
  have hx := mem_fiber.1 x.2
  have hy := mem_fiber.1 y.2
  simp only [supAbs_le_iff, Fin.forall_fin_succ, Pi.sub_apply, abs_le]
  simp
  omega

/-- **The exact volume at a corner.** -/
theorem card_corner {x : data.fiber (rhs h n)} (hx : IsCorner x) {r : ℝ} (hr : 0 ≤ r) :
    (coordBall x r).card = (1 + min h ⌊r⌋₊) * (1 + min n ⌊r⌋₊) := by
  classical
  have hx' := mem_fiber.1 x.2
  have hm (y : data.fiber (rhs h n)) : y ∈ coordBall x r ↔
      (x.1 0 - y.1 0).natAbs ≤ ⌊r⌋₊ ∧ (x.1 2 - y.1 2).natAbs ≤ ⌊r⌋₊ := by
    rw [mem_coordBall, ← Nat.le_floor_iff hr, supAbs_sub_le_iff]
    simp only [Int.abs_eq_natAbs, Nat.cast_le]
  rw [← Finset.card_range (1 + min h _), ← Finset.card_range (1 + min n _), ← Finset.card_product]
  obtain ⟨h1, h2⟩ := hx
  refine Finset.card_bij (fun y _ => ((x.1 0 - y.1 0).natAbs, (x.1 2 - y.1 2).natAbs)) ?_ ?_ ?_
  · intro y hy
    have hy' := mem_fiber.1 y.2
    rw [hm] at hy
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro y _ z _ hyz
    have hy' := mem_fiber.1 y.2
    have hz' := mem_fiber.1 z.2
    simp only [Prod.mk.injEq] at hyz
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp <;> omega
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    obtain ⟨a, ha⟩ : ∃ a : ℤ, a = if x.1 0 = 0 then (i : ℤ) else h - i := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = if x.1 2 = 0 then (j : ℤ) else n - j := ⟨_, rfl⟩
    have hy : ![a, h - a, c, n - c] ∈ data.fiber (rhs h n) := by
      rw [mem_fiber]
      simp
      split_ifs at ha hc <;> omega
    refine ⟨⟨_, hy⟩, ?_, ?_⟩
    · rw [hm]
      simp
      split_ifs at ha hc <;> omega
    · simp only [Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val]
      split_ifs at ha hc <;> omega

/-! ### Doubling -/

/-- Each factor at most doubles when the radius doubles. -/
theorem factor_doubling (h : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    1 + min h ⌊2 * r⌋₊ ≤ 2 * (1 + min h ⌊r⌋₊) := by
  have h1 : ⌊2 * r⌋₊ < 2 * ⌊r⌋₊ + 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [Nat.lt_floor_add_one r]
  omega

/-- The doubling constant at a corner is `4`, independently of the side lengths. -/
theorem corner_doubling {x : data.fiber (rhs h n)} (hx : IsCorner x) {r : ℝ} (hr : 0 ≤ r) :
    (coordBall x (2 * r)).card ≤ 4 * (coordBall x r).card := by
  rw [card_corner hx hr, card_corner hx (by positivity)]
  calc _ ≤ 2 * (1 + min h ⌊r⌋₊) * (2 * (1 + min n ⌊r⌋₊)) :=
        Nat.mul_le_mul (factor_doubling h hr) (factor_doubling n hr)
    _ = _ := by ring

/-! ### The three ranges of the radius -/

private theorem floor_bounds {r : ℝ} (hr : 1 ≤ r) :
    r ≤ 1 + (⌊r⌋₊ : ℝ) ∧ 1 + (⌊r⌋₊ : ℝ) ≤ 2 * r := by
  have h1 := Nat.lt_floor_add_one r
  have h2 := Nat.floor_le (zero_le_one.trans hr)
  constructor <;> linarith

/-- Below the short side the volume is comparable to `r²`. -/
theorem two_free_axes (hhn : h ≤ n) {x : data.fiber (rhs h n)} (hx : IsCorner x) {r : ℝ}
    (hr : 1 ≤ r) (hrh : r ≤ h) :
    (coordBall x r).card = (1 + ⌊r⌋₊) ^ 2 ∧
      r ^ 2 ≤ (coordBall x r).card ∧ ((coordBall x r).card : ℝ) ≤ 4 * r ^ 2 := by
  have h1 : ⌊r⌋₊ ≤ h := Nat.floor_le_of_le hrh
  have e : (coordBall x r).card = (1 + ⌊r⌋₊) ^ 2 := by
    rw [card_corner hx (by linarith), min_eq_right h1, min_eq_right (h1.trans hhn), sq]
  obtain ⟨h2, h3⟩ := floor_bounds hr
  refine ⟨e, ?_, ?_⟩ <;> rw [e] <;> push_cast <;> nlinarith

/-- Between the two side lengths the volume is comparable to `h r`: the exponent drops to one. -/
theorem one_free_axis (hh : 1 ≤ h) {x : data.fiber (rhs h n)} (hx : IsCorner x) {r : ℝ}
    (hhr : h ≤ r) (hrn : r ≤ n) :
    (coordBall x r).card = (1 + h) * (1 + ⌊r⌋₊) ∧
      h * r ≤ (coordBall x r).card ∧ ((coordBall x r).card : ℝ) ≤ 4 * (h * r) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h1 : h ≤ ⌊r⌋₊ := Nat.le_floor hhr
  have e : (coordBall x r).card = (1 + h) * (1 + ⌊r⌋₊) := by
    rw [card_corner hx (by linarith), min_eq_left h1, min_eq_right (Nat.floor_le_of_le hrn)]
  obtain ⟨h2, h3⟩ := floor_bounds (hh'.trans hhr)
  refine ⟨e, ?_, ?_⟩ <;> rw [e] <;> push_cast <;> nlinarith

/-- Beyond the long side the ball is the whole state space. -/
theorem no_free_axis (hhn : h ≤ n) {x : data.fiber (rhs h n)} (hx : IsCorner x) {r : ℝ}
    (hnr : n ≤ r) : coordBall x r = Finset.univ ∧ (coordBall x r).card = (1 + h) * (1 + n) := by
  have hr : 0 ≤ r := (Nat.cast_nonneg n).trans hnr
  have h1 : n ≤ ⌊r⌋₊ := Nat.le_floor hnr
  have e : (coordBall x r).card = (1 + h) * (1 + n) := by
    rw [card_corner hx hr, min_eq_left (hhn.trans h1), min_eq_left h1]
  refine ⟨Finset.eq_univ_of_card _ ?_, e⟩
  rw [e, ← Fintype.card_congr (stateEquiv h n), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-! ### Deterioration of the area bound -/

/-- At the radius `n` the volume divided by `n²` tends to zero with `h / n`. -/
theorem tendsto_area_ratio {h n : ℕ → ℕ} (hh : ∀ k, 1 ≤ h k) (hhn : ∀ k, h k ≤ n k)
    (hlim : Tendsto (fun k => (h k : ℝ) / n k) atTop (𝓝 0))
    {x : ∀ k, data.fiber (rhs (h k) (n k))} (hx : ∀ k, IsCorner (x k)) :
    Tendsto (fun k => ((coordBall (x k) (n k)).card : ℝ) / (n k : ℝ) ^ 2) atTop (𝓝 0) := by
  have h4 : Tendsto (fun k => 4 * ((h k : ℝ) / n k)) atTop (𝓝 0) := by simpa using hlim.const_mul 4
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h4
  have hn : (0 : ℝ) < n k := by exact_mod_cast (hh k).trans (hhn k)
  have := (one_free_axis (hh k) (hx k) (Nat.cast_le.2 (hhn k)) le_rfl).2.2
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := this
    _ = _ := by field_simp

/-- The corner at the origin of the rectangle. -/
def origin (h n : ℕ) : data.fiber (rhs h n) := ⟨![0, h, 0, n], mem_fiber.2 (by simp)⟩

theorem isCorner_origin (h n : ℕ) : IsCorner (origin h n) := by simp [IsCorner, origin]

/-- **No uniform area bound.** Even for `h → ∞` with `h / n → 0` no positive constant `c` satisfies
`c r² ≤ |U(x, r)|` for all radii up to the long side. -/
theorem no_area_lower_bound {h n : ℕ → ℕ} (hh : ∀ k, 1 ≤ h k) (hhn : ∀ k, h k ≤ n k)
    (hlim : Tendsto (fun k => (h k : ℝ) / n k) atTop (𝓝 0)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ k, ∀ r : ℝ, 1 ≤ r → r ≤ n k →
      c * r ^ 2 ≤ (coordBall (origin (h k) (n k)) r).card := by
  rintro ⟨c, hc, H⟩
  obtain ⟨k, hk⟩ := ((tendsto_area_ratio hh hhn hlim fun k => isCorner_origin _ _).eventually_lt_const
    hc).exists
  have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast (hh k).trans (hhn k)
  have h1 := H k (n k) hn1 le_rfl
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

end ReflectedFiber.GeometryExamples.Corner
