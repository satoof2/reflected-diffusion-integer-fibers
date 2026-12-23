module

public import ReflectedFiber.Applications.WidthObstructions.Charts
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The simplex with vertices `0`, `e₁`, `e₂`, `(1, 1, a)`

`paper/geometry.tex`, "A coordinate obstruction".

* `convexHull_vert`: the four inequalities. `simplex_eq`: the lattice points are the four vertices.
* `det_vert`, `mem_diffs_simplex`, `index_simplex`: the differences have index `a` in `ℤ³`.
* `simplex_chart`, `simplex_image`: for `a ≥ 2` no integral coordinates connect the four points.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.WidthObstructions

open Module

/-- The lattice points of the simplex, by its four inequalities. -/
def simplex (a : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ 0 ≤ a * p 0 - p 2 ∧ 0 ≤ a * p 1 - p 2 ∧ 0 ≤ a - a * p 0 - a * p 1 + p 2}

/-- The four vertices. -/
def vert (a : ℕ) : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, a]]

theorem lattice_points {a : ℕ} (ha : 1 ≤ a) {u v w : ℤ} (h0 : 0 ≤ w) (h1 : 0 ≤ a * u - w)
    (h2 : 0 ≤ a * v - w) (h3 : 0 ≤ a - a * u - a * v + w) :
    ∃ i, u = vert a i 0 ∧ v = vert a i 1 ∧ w = vert a i 2 := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hwa : w ≤ a := by linarith
  have hu : 0 ≤ u := by by_contra h; nlinarith
  have hv : 0 ≤ v := by by_contra h; nlinarith
  rcases h0.eq_or_lt with h | h
  · subst h
    have : u + v ≤ 1 := by by_contra h; nlinarith
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by omega
    exacts [⟨0, rfl, rfl, rfl⟩, ⟨1, rfl, rfl, rfl⟩, ⟨2, rfl, rfl, rfl⟩]
  · have hu1 : 1 ≤ u := by by_contra h; nlinarith
    have hv1 : 1 ≤ v := by by_contra h; nlinarith
    have hs : u + v ≤ 2 := by by_contra h; nlinarith
    obtain ⟨rfl, rfl⟩ : u = 1 ∧ v = 1 := by omega
    obtain rfl : w = a := by linarith
    exact ⟨3, rfl, rfl, rfl⟩

theorem vert_mem (a : ℕ) (i : Fin 4) : vert a i ∈ simplex a := by
  fin_cases i <;> simp [vert, simplex]

/-- The four vertices exhaust the lattice points. -/
theorem simplex_eq {a : ℕ} (ha : 1 ≤ a) : simplex a = Set.range (vert a) := by
  ext p
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨i, e0, e1, e2⟩ := lattice_points ha h0 h1 h2 h3
    exact ⟨i, by ext j; fin_cases j <;> simp [e0, e1, e2]⟩
  · rintro ⟨i, rfl⟩
    exact vert_mem a i

/-- The four inequalities cut out the simplex spanned by the vertices. -/
theorem convexHull_vert {a : ℕ} (ha : 1 ≤ a) :
    convexHull ℝ (Set.range fun i j => (vert a i j : ℝ)) =
      {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ 0 ≤ a * x 0 - x 2 ∧ 0 ≤ a * x 1 - x 2 ∧
        0 ≤ a - a * x 0 - a * x 1 + x 2} := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      have := vert_mem a i
      simp only [simplex, Set.mem_ofPred_eq] at this ⊢
      exact_mod_cast this
    · rintro x ⟨x0, x1, x2, x3⟩ y ⟨y0, y1, y2, y3⟩ s t hs ht hst
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · nlinarith [mul_nonneg hs x1, mul_nonneg ht y1]
      · nlinarith [mul_nonneg hs x2, mul_nonneg ht y2]
      · have : (a : ℝ) = s * a + t * a := by rw [← add_mul, hst, one_mul]
        nlinarith [mul_nonneg hs x3, mul_nonneg ht y3]
  · rintro x ⟨h0, h1, h2, h3⟩
    -- the barycentric weights of the paper
    let c : Fin 4 → ℝ := ![1 - x 0 - x 1 + x 2 / a, x 0 - x 2 / a, x 1 - x 2 / a, x 2 / a]
    have hc : ∀ i ∈ Finset.univ, 0 ≤ c i := by
      intro i _
      have e : ∀ y : ℝ, 0 ≤ a * y → 0 ≤ y := fun y h => nonneg_of_mul_nonneg_right h ha'
      fin_cases i <;> (simp only [c]; apply e)
      · convert h3 using 1; simp; field_simp
      · convert h1 using 1; simp; field_simp
      · convert h2 using 1; simp; field_simp
      · convert h0 using 1; simp; field_simp
    have hs : ∑ i, c i = 1 := by simp [c, Fin.sum_univ_four]; ring
    have hx : ∑ i, c i • (fun j => (vert a i j : ℝ)) = x := by
      ext j
      fin_cases j <;> simp [c, Fin.sum_univ_four, vert]; field_simp
    rw [← hx]
    exact (convex_convexHull ℝ _).sum_mem hc hs fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩

/-- The determinant of the three differences from zero. -/
theorem det_vert (a : ℕ) : (Matrix.of fun i j : Fin 3 => vert a i.succ j - vert a 0 j).det = a := by
  simp [Matrix.det_fin_three, vert]

theorem mem_diffs_simplex {a : ℕ} (ha : 1 ≤ a) (z : Fin 3 → ℤ) :
    z ∈ diffs (simplex a) ↔ (a : ℤ) ∣ z 2 := by
  constructor
  · let H : AddSubgroup (Fin 3 → ℤ) :=
      (AddSubgroup.zmultiples (a : ℤ)).comap (Pi.evalAddMonoidHom _ 2)
    have hH (y) : y ∈ H ↔ (a : ℤ) ∣ y 2 := Int.mem_zmultiples_iff
    rw [← hH]
    refine fun h => (AddSubgroup.closure_le H).2 ?_ h
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [simplex_eq ha] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [SetLike.mem_coe, hH]
    fin_cases i <;> fin_cases j <;> simp [vert]
  · rintro ⟨t, ht⟩
    have e : z = (z 0 - t) • (vert a 1 - vert a 0) + (z 1 - t) • (vert a 2 - vert a 0) +
        t • (vert a 3 - vert a 0) := by
      ext j
      fin_cases j <;> simp [vert, ht, mul_comm]
    rw [e]
    have h (i) := sub_mem_diffs (vert_mem a 0) (vert_mem a i)
    exact add_mem (add_mem (zsmul_mem (h 1) _) (zsmul_mem (h 2) _)) (zsmul_mem (h 3) _)

/-- The differences have index `a`. -/
theorem index_simplex {a : ℕ} (ha : 1 ≤ a) :
    (diffs (simplex a)).relIndex (⊤ : Submodule ℤ (Fin 3 → ℤ)).toAddSubgroup = a :=
  relIndex_eq (Pi.evalAddMonoidHom _ 2)
    (fun z => (mem_diffs_simplex ha z).trans (and_iff_right trivial).symm)
    ⟨Pi.single 2 1, trivial, by simp⟩

/-- **The coordinate obstruction.** In no integral coordinates on `ℤ³` do the coordinate neighbors
connect the four lattice points. -/
theorem simplex_chart {a : ℕ} (ha : 2 ≤ a) {ι : Type*} (b : Basis ι ℤ (Fin 3 → ℤ)) :
    ¬ (chartGraph (b.map Submodule.topEquiv.symm) (simplex a)).Preconnected := by
  have h := index_simplex (show 1 ≤ a by omega)
  exact not_preconnected _ (by omega) (by omega)

theorem finite_simplex {a : ℕ} (ha : 1 ≤ a) : (simplex a).Finite :=
  simplex_eq ha ▸ Set.finite_range _

/-- The path estimate and the Poincaré inequality fail for these neighbors with every constant. -/
theorem simplex_estimates_fail {a : ℕ} (ha : 2 ≤ a) {ι : Type*} (b : Basis ι ℤ (Fin 3 → ℤ))
    [Fintype (simplex a)] :
    (∀ T : ℕ, ∃ x y : simplex a,
      ∀ w : (chartGraph (b.map Submodule.topEquiv.symm) (simplex a)).Walk x y,
        ¬ w.length ≤ T * Geometry.supAbs (x.1 - y.1)) ∧
    ∀ C : ℝ, ∃ f : simplex a → ℝ,
      C * energy (chartGraph (b.map Submodule.topEquiv.symm) (simplex a)) f <
        ∑ x, (f x - Geometry.average Finset.univ f) ^ 2 :=
  ⟨no_path_bound (simplex_chart ha b) fun x y => Geometry.supAbs (x.1 - y.1),
    no_poincare (simplex_chart ha b)⟩

/-- Points of `ℤᵈ` differing by a unit vector. -/
def neighborGraph {d : ℕ} (T : Set (Fin d → ℤ)) : SimpleGraph T where
  Adj x y := ∃ i, y.1 - x.1 = Pi.single i 1 ∨ x.1 - y.1 = Pi.single i 1
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, h⟩ => by simpa using congrFun (h.elim id id) i⟩

/-- The same after any affine integral change of coordinates `p ↦ φ p + c`. -/
theorem simplex_image {a : ℕ} (ha : 2 ≤ a) (φ : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ)) (c : Fin 3 → ℤ) :
    ¬ (neighborGraph ((fun p => φ p + c) '' simplex a)).Preconnected := by
  intro h
  let g : neighborGraph ((fun p => φ p + c) '' simplex a) →g
      chartGraph ((Basis.ofEquivFun φ).map Submodule.topEquiv.symm) (simplex a) :=
    { toFun := fun x => ⟨φ.symm (x.1 - c), by
        obtain ⟨_, p, hp, rfl⟩ := x
        simpa using hp⟩
      map_rel' := by
        rintro x y ⟨i, h | h⟩
        · exact ⟨i, Or.inl (by simp [← map_sub, h])⟩
        · exact ⟨i, Or.inr (by simp [← map_sub, h])⟩ }
  refine simplex_chart ha (Basis.ofEquivFun φ) fun x y => ?_
  have hr := (h ⟨φ x.1 + c, x.1, x.2, rfl⟩ ⟨φ y.1 + c, y.1, y.2, rfl⟩).map g
  have e (p : simplex a) : g ⟨φ p.1 + c, p.1, p.2, rfl⟩ = p := Subtype.ext (by simp [g])
  rwa [e, e] at hr

end ReflectedFiber.WidthObstructions
