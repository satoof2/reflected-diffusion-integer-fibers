import ReflectedFiber.Applications.WidthObstructions.Graver
import ReflectedFiber.Applications.WidthObstructions.Slack
import ReflectedFiber.Applications.OrderCorollaries.Size

/-!
# Obstructions to nearest-neighbor coordinates

The two examples at the end of Chapter 21, `paper/geometry.tex`, "A coordinate obstruction" and
"An obstruction at unbounded width".

1. For `a ≥ 2` the tetrahedron with vertices `0`, `e₁`, `e₂`, `(1, 1, a)` has no other lattice
   points, and its differences have index `a` in `ℤ³` (`WidthObstructions.Simplex`). Its width is
   bounded for fixed `a`.
2. With slacks and a pair `j + j' = N` it becomes a fiber of the fixed matrix `matrix a`, for every
   `N` (`WidthObstructions.Slack`). Only the right hand side depends on `N`. The width is `max a N`.

`width_obstruction` compares two graphs on the fibers of the second example. The Graver moves of
`matrix a` connect every fiber, and the path estimate, the Poincaré inequality and the order `D ^ 2`
of the mixing time hold with constants independent of `N`. The neighbors in integral coordinates of
the kernel satisfy the first two with no constant, even if the coordinates are chosen after `N`.

The coordinate vectors are also a fixed move list for the fixed matrix (`chartData`). The hypothesis
that fails is connectivity (`chartData_not_connected`), not that the matrix or the moves are fixed.
-/

noncomputable section

namespace ReflectedFiber.WidthObstructions

open Module Finset Filter
open ReflectedFiber.Geometry (supAbs supAbs_le_iff abs_le_supAbs average edgeSum moveBound)

/-- The Graver moves of `matrix a`. They do not depend on the right hand side. -/
def moves (a : ℕ) : MoveData 5 9 := universalMoves (matrix a)
  ⟨((kerEquiv a).symm (Pi.single 3 1)).1, fun h => by simpa [kerEquiv] using congrFun h 7,
    ((kerEquiv a).symm (Pi.single 3 1)).2⟩

theorem moves_A (a : ℕ) : (moves a).A = matrix a := rfl

theorem fiber_moves (a N : ℕ) : (moves a).fiber (rhs a N) = fiber a N := rfl

/-- The fiber of the second example. -/
def single {a : ℕ} (ha : 1 ≤ a) (N : ℕ) : SingleFiber (moves a) where
  rhs := rhs a N
  finite := Set.finite_coe_iff.1 (Finite.of_equiv _ (stateEquiv ha N))
  nonempty := ⟨_, state_mem 0 le_rfl (Int.natCast_nonneg N)⟩
  preconnected := universalMoves_preconnected _ _ _

variable {a : ℕ}

theorem card_single (ha : 1 ≤ a) (N : ℕ) : (single ha N).card = 4 * (N + 1) := by
  have h := Fintype.card_congr (α := Fin 4 × Fin (N + 1)) (β := (single ha N).State)
    (stateEquiv ha N)
  rw [SingleFiber.card, ← h, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The width is `max a N`. -/
theorem width_single (ha : 1 ≤ a) (N : ℕ) : (single ha N).width = max a N := by
  apply le_antisymm
  · obtain ⟨x, y, h⟩ := (single ha N).exists_width_eq
    rw [h, supAbs_le_iff]
    obtain ⟨i, j, hj, hj', ex⟩ := (mem_fiber_iff ha).1 x.2
    obtain ⟨i', k, hk, hk', ey⟩ := (mem_fiber_iff ha).1 y.2
    rw [← ex, ← ey]
    have h1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have h2 : (a : ℤ) ≤ (max a N : ℕ) := by exact_mod_cast le_max_left a N
    have h3 : (N : ℤ) ≤ (max a N : ℕ) := by exact_mod_cast le_max_right a N
    generalize ((max a N : ℕ) : ℤ) = W at h2 h3 ⊢
    intro l
    rw [abs_le]
    fin_cases i <;> fin_cases i' <;> fin_cases l <;> simp [state, vert] <;> omega
  · have h0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    refine max_le ?_ ?_
    · have h := (abs_le_supAbs (state a N 3 0 - state a N 0 0) 2).trans (Int.ofNat_le.2
        (SingleFiber.supAbs_le_width (S := single ha N) ⟨_, state_mem 3 le_rfl h0⟩
          ⟨_, state_mem 0 le_rfl h0⟩))
      simpa [state, vert] using h
    · have h := (abs_le_supAbs (state a N 0 N - state a N 0 0) 7).trans (Int.ofNat_le.2
        (SingleFiber.supAbs_le_width (S := single ha N) ⟨_, state_mem 0 h0 le_rfl⟩
          ⟨_, state_mem 0 le_rfl h0⟩))
      simpa [state, vert] using h

/-- The width diverges for the same matrix and the same moves. -/
theorem tendsto_width (ha : 1 ≤ a) : Tendsto (fun N => (single ha N).width) atTop atTop := by
  simp only [width_single]
  exact tendsto_atTop_mono (fun N => le_max_right a N) tendsto_id

/-- The real kernel `(c, H c, t, -t)` as the image of `ℝ⁴`. -/
def realKer (a : ℕ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun c := ![c 0, c 1, c 2, c 2, a * c 0 - c 2, a * c 1 - c 2, 0 - a * c 0 - a * c 1 + c 2,
    c 3, -c 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- For `N ≥ 1` the integer states span the full affine dimension, the rank of the kernel. -/
theorem affDim_single (ha : 1 ≤ a) {N : ℕ} (hN : 1 ≤ N) : (single ha N).affDim = 4 := by
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have ha' : (a : ℝ) ≠ 0 := by positivity
  set V := vectorSpan ℝ (Set.range fun z : (single ha N).State => fun i => (z.1 i : ℝ)) with hV
  have hd : (single ha N).affDim = finrank ℝ V := by rw [SingleFiber.affDim, direction_affineSpan]
  rw [hd]
  apply le_antisymm
  · have h : V ≤ LinearMap.range (realKer a) := by
      rw [hV, vectorSpan, Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      have hk : x.1 - y.1 ∈ ker (matrix a) :=
        mem_ker.2 (by
          have hx : (matrix a).mulVec x.1 = rhs a N := x.2.2
          have hy : (matrix a).mulVec y.1 = rhs a N := y.2.2
          rw [Matrix.mulVec_sub, hx, hy, sub_self])
      obtain ⟨h3, h4, h5, h6, h7⟩ := mem_ker_matrix.1 hk
      have h8 : (x.1 - y.1) 8 = -(x.1 - y.1) 7 := by linarith
      refine ⟨fun i => ((x.1 - y.1) (![0, 1, 2, 7] i) : ℤ), ?_⟩
      have e : (fun i => (x.1 i : ℝ)) -ᵥ (fun i => (y.1 i : ℝ)) =
          fun i => (((x.1 - y.1) i : ℤ) : ℝ) := by
        ext i; simp
      simp only [e]
      generalize x.1 - y.1 = z at h3 h4 h5 h6 h8 ⊢
      ext i
      fin_cases i <;> simp [realKer, h3, h4, h5, h6, h8]
    calc finrank ℝ V ≤ finrank ℝ (LinearMap.range (realKer a)) := Submodule.finrank_mono h
      _ ≤ finrank ℝ (Fin 4 → ℝ) := LinearMap.finrank_range_le _
      _ = 4 := finrank_fin_fun ℝ
  · let p : Fin 4 → (single ha N).State := ![⟨_, state_mem 1 le_rfl (by omega)⟩,
      ⟨_, state_mem 2 le_rfl (by omega)⟩, ⟨_, state_mem 3 le_rfl (by omega)⟩,
      ⟨_, state_mem 0 zero_le_one hN'⟩]
    let o : (single ha N).State := ⟨_, state_mem 0 le_rfl (by omega)⟩
    let d : Fin 4 → V := fun i => ⟨(fun l => ((p i).1 l : ℝ)) -ᵥ (fun l => (o.1 l : ℝ)),
      vsub_mem_vectorSpan ℝ ⟨p i, rfl⟩ ⟨o, rfl⟩⟩
    have hi : LinearIndependent ℝ d := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' (l : Fin 9) : ∑ i, g i * (((p i).1 l : ℝ) - o.1 l) = 0 := by
        simpa [d] using congrFun (congrArg Subtype.val hg) l
      have g0 := hg' 0
      have g1 := hg' 1
      have g2 := hg' 2
      have g7 := hg' 7
      simp [p, o, state, vert, Fin.sum_univ_four, ha'] at g0 g1 g2 g7
      intro i
      fin_cases i <;> simp <;> simp_all
    simpa using hi.fintype_card_le_finrank

/-! ### The two graphs on the same states -/

/-- No choice of integral coordinates, even one depending on `N`, admits either estimate. -/
theorem chart_estimates_fail (ha : 2 ≤ a) {N : ℕ} (hN : 1 ≤ N) {ι : Type*}
    (b : Basis ι ℤ (ker (matrix a))) :
    let S := single (one_le_two.trans ha) N
    let G : SimpleGraph S.State := chartGraph b _
    (∀ T : ℕ, ∃ x y : S.State, ∀ w : G.Walk x y, ¬ w.length ≤ T * supAbs (x.1 - y.1)) ∧
      ∀ C : ℝ, ∃ f : S.State → ℝ, C * energy G f < ∑ x, (f x - average univ f) ^ 2 :=
  ⟨no_path_bound (chart ha hN b) fun x y => supAbs (x.1 - y.1), no_poincare (chart ha hN b)⟩

/-- The coordinate vectors are a fixed list of moves for the fixed matrix. None of the fibers with
`N ≥ 1` is connected by them, so that they lie outside the collection of Chapter 7. -/
theorem chartData_not_connected (ha : 2 ≤ a) {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Basis ι ℤ (ker (matrix a))) {N : ℕ} (hN : 1 ≤ N) :
    (chartData (matrix a) b).A = (moves a).A ∧
      ¬ ((chartData (matrix a) b).fiberGraph (rhs a N)).Preconnected ∧
      ∀ S : SingleFiber (chartData (matrix a) b), S.rhs ≠ rhs a N := by
  have h : ¬ ((chartData (matrix a) b).fiberGraph (rhs a N)).Preconnected := by
    rw [chartData_fiberGraph]
    exact chart ha hN b
  exact ⟨rfl, h, fun S e => h (e ▸ S.preconnected)⟩

/-- **The obstruction at unbounded width.** One matrix and one finite move list are fixed before
`N`. The intrinsic estimates have constants independent of `N`, while the estimates for coordinate
neighbors have none. -/
theorem width_obstruction (ha : 2 ≤ a) :
    ∃ D : MoveData 5 9, D.A = matrix a ∧ (∀ r, (D.fiberGraph r).Preconnected) ∧
      ∃ (H : ℕ) (c C P : ℝ), 0 < c ∧ 0 < C ∧ 0 < P ∧ ∀ N : ℕ, 1 ≤ N →
        ∃ S : SingleFiber D, S.rhs = rhs a N ∧ S.card = 4 * (N + 1) ∧ S.width = max a N ∧
          S.affDim = finrank ℤ (ker (matrix a)) ∧
          (diffs (D.fiber S.rhs)).relIndex (ker (matrix a)).toAddSubgroup = a ∧
          -- the intrinsic graph
          (∀ x y : S.State, supAbs (x.1 - y.1) ≤ moveBound D * S.graph.dist x y ∧
            S.graph.dist x y ≤ H * supAbs (x.1 - y.1)) ∧
          (∀ f : S.State → ℝ, ∑ x, (f x - average univ f) ^ 2 ≤
            P * (S.width : ℝ) ^ 2 * energy S.graph f) ∧
          FiberMix.Between c C (S.mixTime S.P (1 / 4)) ((S.width : ℝ) ^ 2) ∧
          -- coordinate neighbors
          ∀ b : Basis (Fin 4) ℤ (ker (matrix a)),
            (∀ T : ℕ, ∃ x y : S.State, ∀ w : (chartGraph b (D.fiber S.rhs)).Walk x y,
              ¬ w.length ≤ T * supAbs (x.1 - y.1)) ∧
            ∀ Q : ℝ, ∃ f : S.State → ℝ, Q * (S.width : ℝ) ^ 2 *
              energy (chartGraph b (D.fiber S.rhs)) f < ∑ x, (f x - average univ f) ^ 2 := by
  have ha1 : 1 ≤ a := one_le_two.trans ha
  obtain ⟨H, -, hH⟩ := Geometry.exists_dist_le (moves a)
  obtain ⟨c, C, _, hc, hC, _, hmix⟩ := UniformOrder.uniform_order (moves a)
  obtain ⟨P, hP, hpoin⟩ := intrinsic_poincare (moves a)
  refine ⟨moves a, rfl, universalMoves_preconnected _ _, H, c, C, P, hc, hC, hP, fun N hN =>
    ⟨single ha1 N, rfl, card_single ha1 N, width_single ha1 N, ?_, index_fiber ha1 hN,
      fun x y => ⟨Geometry.supAbs_sub_le_dist ((single ha1 N).preconnected x y),
        hH _ (single ha1 N).preconnected x y⟩, fun f => ?_, (hmix _ ?_).2.1, fun b => ?_⟩⟩
  · rw [affDim_single ha1 hN, finrank_ker]
  · rw [energy_fiberGraph]
    exact hpoin _ f
  · rw [card_single]
    omega
  · obtain ⟨h1, h2⟩ := chart_estimates_fail ha hN b
    exact ⟨h1, fun Q => h2 _⟩

end ReflectedFiber.WidthObstructions
