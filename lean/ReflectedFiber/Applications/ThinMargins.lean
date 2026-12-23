import ReflectedFiber.Applications.FiniteCells.Effective
import ReflectedFiber.Applications.Rectangles
import ReflectedFiber.Applications.ThinMargins.Isotropy
import ReflectedFiber.Cell
import ReflectedFiber.Consequences.Formulas
noncomputable section
namespace ReflectedFiber.ThinMargins
open Finset Filter
variable {I J : Type} [Fintype I] [Fintype J]

private theorem orbit {X : Type} [DecidableEq X] [Nontrivial X] (a b : X) (hab : a ≠ b)
    (i k : X) : ∃ e : Equiv.Perm X, e i = a ∧ e k = if k = i then a else b := by
  classical
  let f := Equiv.swap i a
  have hi : f i = a := by simp [f]
  by_cases h : k = i
  · exact ⟨f,hi,by simp [h,hi]⟩
  have hn : a ≠ f k := hi ▸ (f.injective.ne (Ne.symm h))
  exact ⟨f.trans (Equiv.swap (f k) b), by simp [hi,Equiv.swap_apply_of_ne_of_ne hn hab],
    by simp [h]⟩

variable [DecidableEq I] [DecidableEq J]

theorem scalar [Nontrivial I] [Nontrivial J] (K : I → J → I → J → ℝ)
    (inv : ∀ (e : Equiv.Perm I) (f : Equiv.Perm J) i j k l,
      K (e i) (f j) (e k) (f l) = K i j k l) :
    ∃ D : ℝ, ∀ A : I → J → ℝ, (∀ i, ∑ j, A i j = 0) → (∀ j, ∑ i, A i j = 0) →
      (∑ i, ∑ j, A i j * ∑ k, ∑ l, K i j k l * A k l) =
        D * ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne I
  obtain ⟨c,d,hcd⟩ := exists_pair_ne J
  let D := K a c a c - K a c a d - K a c b c + K a c b d
  refine ⟨D, fun A hr hc => ?_⟩
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h (k : I) (l : J) : K i j k l * A k l =
      (if k = i then (if l = j then D * A k l else 0) else 0) +
      (if k = i then (K a c a d - K a c b d) * A k l else 0) +
      (if l = j then (K a c b c - K a c b d) * A k l else 0) +
      K a c b d * A k l := by
    obtain ⟨e,he,hk⟩ := orbit a b hab i k
    obtain ⟨f,hf,hl⟩ := orbit c d hcd j l
    rw [← inv e f,he,hf,hk,hl]
    unfold D
    split_ifs <;> ring
  simp only [h,sum_add_distrib,← ite_sum_zero,← mul_sum,hr,hc,mul_zero,sum_const_zero,
    sum_ite_eq',mem_univ,ite_true]
  ring

private theorem pairSum {X : Type} [Fintype X] (v : X → ℝ) (h : ∑ i, v i = 0) :
    (∑ i, ∑ k, (v i - v k)^2) = 2 * Fintype.card X * ∑ i, v i ^ 2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,h,mul_zero,sum_const,
    card_univ,nsmul_eq_mul,sub_zero]
  ring

omit [DecidableEq I] [DecidableEq J] in
/-- Ordered pairs count every unoriented rectangle four times. -/
theorem freeSpeed (p : ℝ) (A : I → J → ℝ)
    (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0) :
    p / 4 * (∑ i, ∑ k, ∑ j, ∑ l, ((A i j - A k j) - (A i l - A k l))^2) =
      p * Fintype.card I * Fintype.card J * ∑ i, ∑ j, A i j ^ 2 := by
  have h (i k : I) := pairSum (fun j => A i j - A k j) (by simp [sum_sub_distrib,hr])
  simp_rw [h, ← mul_sum]
  have t : (∑ i, ∑ k, ∑ j, (A i j - A k j)^2) =
      2 * Fintype.card I * ∑ i, ∑ j, A i j ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, (A i j - A k j)^2 := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm, sum_comm (f := fun i j => A i j ^ 2),mul_sum]
        exact sum_congr rfl fun j _ => pairSum (fun i => A i j) (hc j)
  rw [t]
  ring

/-- The residual row and column totals after fixing a joint label. -/
theorem completion [Nonempty I] [Nonempty J] (r u : I → ℕ) (c v : J → ℕ)
    (hr : u ≤ r) (hc : v ≤ c)
    (ht : (∑ i, r i) + (∑ j, v j) = (∑ j, c j) + (∑ i, u i)) :
    ∃ x : I → J → ℕ, (∀ i, (∑ j, x i j) + u i = r i) ∧
      ∀ j, (∑ i, x i j) + v j = c j := by
  have he : (∑ j, (c j - v j)) = ∑ i, (r i - u i) := by
    rw [sum_tsub_distrib _ (fun j _ => hc j),sum_tsub_distrib _ (fun i _ => hr i)]
    omega
  obtain ⟨y,_⟩ := (Rectangles.endpoints (r := fun i => r i - u i)
    (c := fun j => c j - v j) rfl he (Classical.arbitrary I) (Classical.arbitrary J)).2.2
  refine ⟨fun i j => (y.val (i,j)).toNat,fun i => ?_,fun j => ?_⟩
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_sum,Int.toNat_of_nonneg (y.nonneg _),y.row,
      Nat.cast_sub (hr i),sub_add_cancel]
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_sum,Int.toNat_of_nonneg (y.nonneg _),y.col,
      Nat.cast_sub (hc j),sub_add_cancel]

theorem jointLabels [Nonempty I] [Nonempty J] (r : ℕ → I → ℕ) (c : ℕ → J → ℕ)
    (hr : ∀ i, Tendsto (fun n => r n i) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => c n j) atTop atTop) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ (u : I → ℕ) (v : J → ℕ), (∀ i, u i ≤ B) → (∀ j, v j ≤ B) →
      (∑ i, r n i) + (∑ j, v j) = (∑ j, c n j) + (∑ i, u i) →
      ∃ x : I → J → ℕ, (∀ i, (∑ j, x i j) + u i = r n i) ∧
        ∀ j, (∑ i, x i j) + v j = c n j := by
  filter_upwards [eventually_all.mpr (fun i => (hr i).eventually (eventually_ge_atTop B)),
    eventually_all.mpr (fun j => (hc j).eventually (eventually_ge_atTop B))] with n h k
  exact fun u v hu hv => completion _ u _ v (fun i => (hu i).trans (h i))
    (fun j => (hv j).trans (k j))

theorem cellDiverges (r : ℕ → I → ℕ) (c : ℕ → J → ℕ)
    (ht : ∀ n, ∑ j, c n j = ∑ i, r n i) (i : I) (j : J) :
    (∀ B : ℕ, ∀ᶠ n in atTop, ∃ x : FiberMix.Rect.Table (r n) (c n), (B : ℤ) ≤ x.val (i,j)) ↔
      Tendsto (fun n => r n i) atTop atTop ∧ Tendsto (fun n => c n j) atTop atTop := by
  constructor
  · intro h
    have aux (B : ℕ) : ∀ᶠ n in atTop, B ≤ r n i ∧ B ≤ c n j := by
      filter_upwards [h B] with n hn
      obtain ⟨x,hx⟩ := hn
      exact le_min_iff.mp (Int.ofNat_le.mp (hx.trans
        (((Rectangles.endpoints rfl (ht n) i j).1 x).2)))
    exact ⟨tendsto_atTop.2 fun B => (aux B).mono fun _ h => h.1,
      tendsto_atTop.2 fun B => (aux B).mono fun _ h => h.2⟩
  · rintro ⟨hr,hc⟩ B
    filter_upwards [hr.eventually (eventually_ge_atTop B),
      hc.eventually (eventually_ge_atTop B)] with n h k
    obtain ⟨x,hx⟩ := (Rectangles.endpoints rfl (ht n) i j).2.2
    exact ⟨x,hx.symm ▸ Int.ofNat_le.mpr (le_min h k)⟩

open scoped RealInnerProductSpace
open FiniteCells

theorem loopFormula {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}
    (S : ScalingLimit F) (Λ : BoundedLabels F)
    (h : ∀ g ∈ D.moves, restr Λ.H g = 0) :
    ∃ C, IsEffective S Λ C ∧ ∀ v : S.V,
      (∑ g ∈ D.moves, ⟪(v : E n),toE g⟫ • toE g) ∈ S.V →
      ⟪C v,v⟫ = D.prob * ∑ g ∈ D.moves, ⟪(v : E n),toE g⟫ ^ 2 := by
  obtain ⟨C,hC⟩ := Cell.exists_isEffective S Λ
  refine ⟨C,hC,fun v hv => ?_⟩
  have hl := (isLeast_cellValues_iff (D := D) Λ.Y_nonempty S.V
    (l := (v : E n)) (f := 0)).2 (by
      constructor
      · intro φ
        unfold gradPair
        exact sum_eq_zero fun g hg => by simp [h g hg]
      · have hd : drift D Λ.H Λ.Y v 0 =
            (#Λ.Y : ℕ) • (∑ g ∈ D.moves, ⟪(v : E n),toE g⟫ • toE g) := by
          unfold drift
          rw [smul_sum]
          refine sum_congr rfl fun g hg => ?_
          simp [incr,h g hg]
        rw [hd]
        exact S.V.toAddSubmonoid.nsmul_mem hv _)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hl
  rw [(hC.formula v).unique hl, Consequences.cellCost_eq (fun g hg _ _ _ => h g hg),
    filter_true_of_mem h, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
      (card_pos.mpr Λ.Y_nonempty).ne')]

omit [DecidableEq I] [DecidableEq J] in
theorem rectangleFrame (A : I → J → ℝ)
    (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0) (i : I) (j : J) :
    (∑ k, ∑ l, (A i j - A k j - (A i l - A k l))) =
      (Fintype.card I : ℝ) * Fintype.card J * A i j := by
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hr,hc,sub_zero,← mul_sum]
  ring

/-! ### Connected main theorems for thin-margin two-way tables -/

private theorem permLI_single {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (i : Fin R) (j : Fin S) :
    permLI e f (WithLp.toLp 2 (Pi.single (cellEquiv R S (i, j)) (1 : ℝ))) =
      WithLp.toLp 2 (Pi.single (cellEquiv R S (e i, f j)) (1 : ℝ)) := by
  ext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp only [permLI_apply_cell, Pi.single_apply]
  have hiff : cellEquiv R S (e.symm u, f.symm v) = cellEquiv R S (i, j) ↔
      cellEquiv R S (u, v) = cellEquiv R S (e i, f j) := by
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, Equiv.symm_apply_eq]
  by_cases h : cellEquiv R S (u, v) = cellEquiv R S (e i, f j)
  · simp [h, hiff.2 h]
  · have h' : ¬(cellEquiv R S (e.symm u, f.symm v) = cellEquiv R S (i, j)) := mt hiff.1 h
    simp [h, h']

private theorem symm_eq_smul_id {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C : V →L[ℝ] V} (hsymm : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    {D : ℝ} (hquad : ∀ v, ⟪C v, v⟫ = D * ‖v‖ ^ 2) :
    C = D • ContinuousLinearMap.id ℝ V := by
  have hsym : ((C - D • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := by
    intro v w
    simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm v w]
  have h0 := hsym.inner_map_self_eq_zero.1 fun v => by
    simp [inner_sub_left, real_inner_smul_left, hquad v]
  exact sub_eq_zero.1 (ContinuousLinearMap.coe_injective h0)

private theorem inner_smul_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : V →L[ℝ] V} (hsymm : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) (a b : ℝ) (x y : V) :
    ⟪b • C y, a • x⟫ = a * (⟪C x, y⟫ * b) := by
  rw [real_inner_smul_left, real_inner_smul_right, hsymm y x, real_inner_comm]
  ring

/-- **Isotropy of the effective matrix (`paper/tables.tex` §17, `paper/transport.tex` §§1–2).**
For any thin-margin family of `R × S` tables (allowing unequal limiting margins `α, β`,
sublinearly diverging margins, and arbitrary fixed bounded margins), the effective matrix `C`
of Theorem A is a positive scalar multiple of the identity in the Frobenius inner product. -/
theorem effective_isotropic {r M R s N S : ℕ} (d : ThinMarginData r M R s N S)
    {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C) :
    ∃ D : ℝ, 0 < D ∧
      (∀ v : d.tailScalingLimit.V, ⟪C v, v⟫ = D * ‖(v : E (R * S))‖ ^ 2) ∧
      C = D • ContinuousLinearMap.id ℝ d.tailScalingLimit.V := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 d.hr
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 d.hs
  let V := d.tailScalingLimit.V
  let e_vec : Fin r → Fin s → E (R * S) := fun i j =>
    WithLp.toLp 2 (Pi.single (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) (1 : ℝ))
  let K : Fin r → Fin s → Fin r → Fin s → ℝ := fun i j k l =>
    ⟪C (V.orthogonalProjectionOnto (e_vec i j)), V.orthogonalProjectionOnto (e_vec k l)⟫
  have hK_inv (e : Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin s)) (i : Fin r) (j : Fin s)
      (k : Fin r) (l : Fin s) : K (e i) (f j) (e k) (f l) = K i j k l := by
    have he1 (u : Fin r) (w : Fin s) :
        e_vec (e u) (f w) = permLI (extendPerm d.hrR e) (extendPerm d.hsS f) (e_vec u w) := by
      dsimp only [e_vec]
      rw [permLI_single, extendPerm_castLE, extendPerm_castLE]
    dsimp only [K]
    rw [he1 i j, he1 k l, d.orthogonalProjectionOnto_permLI e f, d.orthogonalProjectionOnto_permLI e f]
    exact d.effective_perm_invariant_inner hC e f _ _
  obtain ⟨D, hD⟩ := scalar K hK_inv
  have hquad (v : V) : ⟪C v, v⟫ = D * ‖(v : E (R * S))‖ ^ 2 := by
    have hv_mem : (v : E (R * S)) ∈ ThinMarginData.blockZeroSubspace r R s S := by
      rw [← d.tailScalingLimit_V_eq]; exact v.2
    let A : Fin r → Fin s → ℝ := fun i j =>
      (v : E (R * S)) (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j))
    have hA_row (i : Fin r) : ∑ j : Fin s, A i j = 0 := by
      have h1 := hv_mem.2.1 (Fin.castLE d.hrR i)
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => j.1 < s)] at h1
      have hz : ∑ j ∈ univ.filter (fun j : Fin S => ¬(j.1 < s)),
          (v : E (R * S)) (cellEquiv R S (Fin.castLE d.hrR i, j)) = 0 :=
        Finset.sum_eq_zero fun j hj => hv_mem.1 _ j (fun h => (mem_filter.1 hj).2 h.2)
      rw [hz, add_zero] at h1
      rw [← h1]
      refine Finset.sum_bij (fun j _ => Fin.castLE d.hsS j) ?_ ?_ ?_ ?_
      · intro j _; exact mem_filter.2 ⟨mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj; exact ⟨⟨j.1, (mem_filter.1 hj).2⟩, mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hA_col (j : Fin s) : ∑ i : Fin r, A i j = 0 := by
      have h1 := hv_mem.2.2 (Fin.castLE d.hsS j)
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => i.1 < r)] at h1
      have hz : ∑ i ∈ univ.filter (fun i : Fin R => ¬(i.1 < r)),
          (v : E (R * S)) (cellEquiv R S (i, Fin.castLE d.hsS j)) = 0 :=
        Finset.sum_eq_zero fun i hi => hv_mem.1 i _ (fun h => (mem_filter.1 hi).2 h.1)
      rw [hz, add_zero] at h1
      rw [← h1]
      refine Finset.sum_bij (fun i _ => Fin.castLE d.hrR i) ?_ ?_ ?_ ?_
      · intro i _; exact mem_filter.2 ⟨mem_univ _, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi; exact ⟨⟨i.1, (mem_filter.1 hi).2⟩, mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hv_decomp : (v : E (R * S)) = ∑ i : Fin r, ∑ j : Fin s, A i j • e_vec i j := by
      ext a
      obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, e_vec,
        Pi.single_apply, mul_ite, mul_one, mul_zero,
        Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and]
      by_cases hij : i.1 < r ∧ j.1 < s
      · have hi_eq : ∀ i' : Fin r, (i = Fin.castLE d.hrR i') ↔ i' = ⟨i.1, hij.1⟩ := fun i' => by
          simp [Fin.ext_iff, eq_comm]
        have hj_eq : ∀ j' : Fin s, (j = Fin.castLE d.hsS j') ↔ j' = ⟨j.1, hij.2⟩ := fun j' => by
          simp [Fin.ext_iff, eq_comm]
        simp [hi_eq, hj_eq, Finset.sum_ite_eq', Finset.mem_univ, A]
      · rw [hv_mem.1 i j hij]
        symm
        refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
        split_ifs with h1 h2
        · exfalso; apply hij
          exact ⟨by rw [h1]; exact i'.2, by rw [h2]; exact j'.2⟩
        · rfl
        · rfl
    have hv_proj : v = ∑ i : Fin r, ∑ j : Fin s, A i j • V.orthogonalProjectionOnto (e_vec i j) := by
      have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
      rw [← h1, hv_decomp]
      simp only [map_sum, map_smul]
    have hnorm : ‖(v : E (R * S))‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin s, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← (cellEquiv R S).sum_comp, Fintype.sum_prod_type]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin R => i.1 < r)]
      have hz1 : ∑ i ∈ univ.filter (fun i : Fin R => ¬(i.1 < r)),
          ∑ j : Fin S, ((v : E (R * S)) (cellEquiv R S (i, j))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
          rw [hv_mem.1 i j (fun h => (mem_filter.1 hi).2 h.1)]; ring
      rw [hz1, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _; exact ⟨Fin.castLE d.hrR i, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩
      · intro i hi
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin S => j.1 < s)]
        have hz2 : ∑ j ∈ univ.filter (fun j : Fin S => ¬(j.1 < s)),
            ((v : E (R * S)) (cellEquiv R S (i, j))) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hv_mem.1 i j (fun h => (mem_filter.1 hj).2 h.2)]; ring
        rw [hz2, add_zero]
        refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨Fin.castLE d.hsS j, mem_filter.2 ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩
        · intro j hj; rfl
    have hinner : ⟪C v, v⟫ = ∑ i : Fin r, ∑ j : Fin s, A i j * ∑ k : Fin r, ∑ l : Fin s, K i j k l * A k l := by
      conv_lhs => rw [hv_proj]
      simp only [map_sum, map_smul, sum_inner, inner_sum, K]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact inner_smul_swap hC.symm _ _ _ _
    rw [hinner, hD A hA_row hA_col, hnorm]
  have hD_pos : 0 < D := by
    have hne : d.tailScalingLimit.V ≠ ⊥ := d.tailScalingLimit.V_ne_bot
    obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (h ⟨x, hx⟩)
    have hpos := hC.pos v hv
    rw [hquad v] at hpos
    have hnorm_pos : 0 < ‖(v : E (R * S))‖ ^ 2 := by
      have : (v : E (R * S)) ≠ 0 := fun h => hv (Subtype.ext h)
      exact pow_pos (norm_pos_iff.2 this) 2
    exact pos_of_mul_pos_left hpos hnorm_pos.le
  exact ⟨D, hD_pos, hquad, symm_eq_smul_id hC.symm hquad⟩

/-- Existence and isotropy of the effective matrix for any thin-margin family. -/
theorem exists_effective_isotropic {r M R s N S : ℕ} (d : ThinMarginData r M R s N S) :
    ∃ (C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V) (D : ℝ),
      IsEffective d.tailScalingLimit d.tailBoundedLabels C ∧ 0 < D ∧
      (∀ v : d.tailScalingLimit.V, ⟪C v, v⟫ = D * ‖(v : E (R * S))‖ ^ 2) ∧
      C = D • ContinuousLinearMap.id ℝ d.tailScalingLimit.V := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective d.tailScalingLimit d.tailBoundedLabels
  obtain ⟨D, hDpos, hquad, hop⟩ := effective_isotropic d hC
  exact ⟨C, D, hC, hDpos, hquad, hop⟩

/-- **Exact effective speed when all margins diverge (`paper/transport.tex` §3).**
When `M = R` and `N = S` (all rows and columns diverge, including arbitrarily many sublinearly
diverging margins), the effective matrix is `1 / ((R - 1) * (S - 1)) • id` in the Frobenius metric
(equivalently `p * R * S • id` with `p = 1 / (R * (R - 1) * S * (S - 1))`). -/
theorem effective_allDiverging_speed {r R s S : ℕ} (d : ThinMarginData r R R s S S)
    {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C) :
    (∀ v : d.tailScalingLimit.V,
      ⟪C v, v⟫ = (1 / (((R : ℝ) - 1) * ((S : ℝ) - 1))) * ‖(v : E (R * S))‖ ^ 2) ∧
    C = (1 / (((R : ℝ) - 1) * ((S : ℝ) - 1))) • ContinuousLinearMap.id ℝ d.tailScalingLimit.V := by
  have hH_empty : d.tailBoundedLabels.H = ∅ := by
    change ThinMarginData.thinH R R S S = ∅
    ext a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
    simp only [ThinMarginData.mem_thinH_iff, notMem_empty, iff_false, not_or, not_le]
    exact ⟨i.2, j.2⟩
  have hrestr : ∀ g ∈ d.moveData.moves, restr d.tailBoundedLabels.H g = 0 := fun g _ => by
    funext ⟨a, ha⟩
    rw [hH_empty] at ha
    exact absurd ha (notMem_empty a)
  obtain ⟨C', hC', hloop⟩ := loopFormula d.tailScalingLimit d.tailBoundedLabels hrestr
  have hCC' : C = C' := IsEffective.eq d.tailScalingLimit hC hC'
  subst hCC'
  have hquad (v : d.tailScalingLimit.V) :
      ⟪C v, v⟫ = (1 / (((R : ℝ) - 1) * ((S : ℝ) - 1))) * ‖(v : E (R * S))‖ ^ 2 := by
    have hv_mem : (v : E (R * S)) ∈ ThinMarginData.blockZeroSubspace r R s S := by
      rw [← d.tailScalingLimit_V_eq]; exact v.2
    have hframe := tableMoves_frame_sum d.hR d.hS (v : E (R * S)) hv_mem.2.1 hv_mem.2.2
    have hmem : ∑ g ∈ d.moveData.moves, ⟪(v : E (R * S)), toE g⟫ • toE g ∈ d.tailScalingLimit.V := by
      change ∑ g ∈ (tableMoveData R S d.hR d.hS).moves, _ ∈ _
      rw [hframe]
      exact d.tailScalingLimit.V.smul_mem _ v.2
    rw [hloop v hmem]
    have hsq := tableMoves_sum_sq d.hR d.hS (v : E (R * S)) hv_mem.2.1 hv_mem.2.2
    change (tableMoveData R S d.hR d.hS).prob *
      ∑ g ∈ (tableMoveData R S d.hR d.hS).moves, ⟪(v : E (R * S)), toE g⟫ ^ 2 = _
    rw [hsq, tableMoveData_prob]
    have hR0 : (R : ℝ) ≠ 0 := by have := d.hR; positivity
    have hS0 : (S : ℝ) ≠ 0 := by have := d.hS; positivity
    have hR1 : (R : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ R := by exact_mod_cast d.hR
      linarith
    have hS1 : (S : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ S := by exact_mod_cast d.hS
      linarith
    field_simp
  exact ⟨hquad, symm_eq_smul_id hC.symm hquad⟩

/-! ### Coordinate form on the surviving block -/

/-- One factor of the projected unit cell: `δ_u - 1/k` on the first `k` indices, zero elsewhere. -/
private def centered {k n : ℕ} (hkn : k ≤ n) (i : Fin k) (u : Fin n) : ℝ :=
  (if u = Fin.castLE hkn i then 1 else 0) - if u.1 < k then 1 / (k : ℝ) else 0

private theorem centered_of_ge {k n : ℕ} (hkn : k ≤ n) (i : Fin k) {u : Fin n} (hu : ¬u.1 < k) :
    centered hkn i u = 0 := by
  have h : u ≠ Fin.castLE hkn i := fun h => hu (by rw [h]; exact i.2)
  simp [centered, h, hu]

private theorem centered_castLE {k n : ℕ} (hkn : k ≤ n) (i u : Fin k) :
    centered hkn i (Fin.castLE hkn u) = (if i = u then 1 else 0) - 1 / (k : ℝ) := by
  have h : (Fin.castLE hkn u = Fin.castLE hkn i) ↔ i = u := by
    simp [Fin.ext_iff, eq_comm]
  simp [centered, h]

private theorem sum_centered {k n : ℕ} (hkn : k ≤ n) (i : Fin k) :
    ∑ u, centered hkn i u = 0 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt i.pos)
  have h : (∑ u : Fin n, if u.1 < k then 1 / (k : ℝ) else 0) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun u => if u < k then 1 / (k : ℝ) else 0) n, ← sum_filter]
    have hf : (range n).filter (· < k) = range k := by ext u; simp; omega
    rw [hf, sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel hk]
  simp only [centered, sum_sub_distrib, h, sum_ite_eq', mem_univ, ite_true, sub_self]

private theorem sum_centered_mul {k n : ℕ} (hkn : k ≤ n) (i : Fin k) (G : Fin n → ℝ)
    (hG : ∀ u, ¬u.1 < k → G u = 0) (h0 : ∑ u, G u = 0) :
    ∑ u, centered hkn i u * G u = G (Fin.castLE hkn i) := by
  have h (u : Fin n) : centered hkn i u * G u =
      (if u = Fin.castLE hkn i then G u else 0) - 1 / (k : ℝ) * G u := by
    by_cases hu : u.1 < k
    · simp only [centered, hu, ite_true]; split_ifs <;> ring
    · simp [hG u hu]
  simp only [h, sum_sub_distrib, ← mul_sum, h0, sum_ite_eq', mem_univ, ite_true, mul_zero, sub_zero]

/-- The unit test at cell `(i, j)` of the surviving block, extended by zero. -/
def unitCell {r M R s N S : ℕ} (d : ThinMarginData r M R s N S) (i : Fin r) (j : Fin s) :
    E (R * S) :=
  WithLp.toLp 2 (Pi.single (cellEquiv R S (Fin.castLE d.hrR i, Fin.castLE d.hsS j)) (1 : ℝ))

/-- Projecting zero-extended unit tests removes row and column means: their Gram matrix is
`(I_r - 11ᵀ/r) ⊗ (I_s - 11ᵀ/s)`. -/
theorem inner_projection_unitCell {r M R s N S : ℕ} (d : ThinMarginData r M R s N S)
    (i k : Fin r) (j l : Fin s) :
    ⟪d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d i j),
      d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d k l)⟫ =
      ((if i = k then 1 else 0) - 1 / (r : ℝ)) * ((if j = l then 1 else 0) - 1 / (s : ℝ)) := by
  let w : E (R * S) := WithLp.toLp 2 fun a =>
    centered d.hrR i ((cellEquiv R S).symm a).1 * centered d.hsS j ((cellEquiv R S).symm a).2
  have hwc (u : Fin R) (v : Fin S) :
      w (cellEquiv R S (u, v)) = centered d.hrR i u * centered d.hsS j v := by simp [w]
  have hw : w ∈ d.tailScalingLimit.V := by
    rw [d.tailScalingLimit_V_eq]
    refine ⟨fun u v huv => ?_, fun u => ?_, fun v => ?_⟩
    · rw [hwc]
      by_cases hu : u.1 < r
      · rw [centered_of_ge d.hsS j (fun hv => huv ⟨hu, hv⟩), mul_zero]
      · rw [centered_of_ge d.hrR i hu, zero_mul]
    · simp only [hwc, ← mul_sum, sum_centered, mul_zero]
    · simp only [hwc, ← sum_mul, sum_centered, zero_mul]
  have hinner (x y : E (R * S)) : ⟪x, y⟫ =
      ∑ u, ∑ v, x (cellEquiv R S (u, v)) * y (cellEquiv R S (u, v)) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    rw [← (cellEquiv R S).sum_comp, Fintype.sum_prod_type]
  have hunit (a : Fin r) (b : Fin s) (x : E (R * S)) : ⟪x, unitCell d a b⟫ =
      x (cellEquiv R S (Fin.castLE d.hrR a, Fin.castLE d.hsS b)) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, unitCell, Pi.single_apply]
  have hproj : d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d i j) = ⟨w, hw⟩ := by
    have horth : unitCell d i j - w ∈ d.tailScalingLimit.Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [d.tailScalingLimit_V_eq] at hx
      have hv (u : Fin R) : ∑ v, centered d.hsS j v * x (cellEquiv R S (u, v)) =
          x (cellEquiv R S (u, Fin.castLE d.hsS j)) :=
        sum_centered_mul d.hsS j _ (fun v hv => hx.1 u v fun h => hv h.2) (hx.2.1 u)
      have hu := sum_centered_mul d.hrR i
        (fun u => x (cellEquiv R S (u, Fin.castLE d.hsS j)))
        (fun u hu => hx.1 u _ fun h => hu h.1) (hx.2.2 _)
      rw [inner_sub_right, hunit, real_inner_comm, hinner]
      simp only [hwc, mul_assoc, ← mul_sum, hv, hu, sub_self]
    have h0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth
    rw [map_sub] at h0
    exact (sub_eq_zero.1 h0).trans
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨w, hw⟩ : d.tailScalingLimit.V))
  rw [hproj, real_inner_comm]
  refine (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
    (K := d.tailScalingLimit.V) ⟨w, hw⟩ (unitCell d k l)).trans ?_
  rw [real_inner_comm, hunit, hwc, centered_castLE, centered_castLE]

/-- **Coordinate form (`paper/transport.tex` §2).** On unit tests of the surviving block the
effective form is `D (I - 11ᵀ/r) ⊗ (I - 11ᵀ/s)` for a single `D > 0`; restricting `i, k < r - 1`
and `j, l < s - 1` gives the upper-left coordinates of the paper. -/
theorem effective_coordinates {r M R s N S : ℕ} (d : ThinMarginData r M R s N S)
    {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C) :
    ∃ D : ℝ, 0 < D ∧ C = D • ContinuousLinearMap.id ℝ d.tailScalingLimit.V ∧
      ∀ (i k : Fin r) (j l : Fin s),
        ⟪C (d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d i j)),
          d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d k l)⟫ =
        D * (((if i = k then 1 else 0) - 1 / (r : ℝ)) *
          ((if j = l then 1 else 0) - 1 / (s : ℝ))) := by
  obtain ⟨D, hD, -, hop⟩ := effective_isotropic d hC
  refine ⟨D, hD, hop, fun i k j l => ?_⟩
  rw [← inner_projection_unitCell d i k j l, hop]
  exact real_inner_smul_left (F := d.tailScalingLimit.V) _ _ _

/-- For a surviving `2 × 2` block the single-cell coefficient is `D / 4`. -/
theorem effective_two_by_two {M R N S : ℕ} (d : ThinMarginData 2 M R 2 N S)
    {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C) :
    ∃ D : ℝ, 0 < D ∧ C = D • ContinuousLinearMap.id ℝ d.tailScalingLimit.V ∧
      ⟪C (d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d 0 0)),
        d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d 0 0)⟫ = D / 4 := by
  obtain ⟨D, hD, hop, h⟩ := effective_coordinates d hC
  refine ⟨D, hD, hop, ?_⟩
  rw [h]
  norm_num
  ring

end ReflectedFiber.ThinMargins
