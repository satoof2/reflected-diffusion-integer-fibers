import ReflectedFiber.Applications.Clocks.Fiber
import ReflectedFiber.Applications.Clocks.Poisson
import ReflectedFiber.Applications.Clocks.Spectral
import ReflectedFiber.GaussianHeat
import ReflectedFiber.Precision.Discrete

/-!
# One fiber and its clocks

Chapters 7 and 8 (`paper/scale.tex`) and Appendix A (`paper/conventions.tex`) concern a single finite
graph. This file identifies the quantities attached to a `SingleFiber D` with those of the library
FiberMix (commit `570a7f57`), whose theorems are stated for `FiberMix.Slice`.

* `slice`, `ofSlice`, `sliceEquiv`: a fiber with at least two states is the same as a `Slice`.
* `card_slice`, `width_slice`, `diam_slice`, `graphBall_slice`, `coordBall_slice`: `M`, `D`, `R` and
  the two families of balls.
* `kernelP_slice`, `kernelK_slice`: the two kernels, hence everything defined from them.
* `gap_slice`, `isGreatest_rho_slice`: the spectrum on functions of mean zero. The gap is
  `1 - λ₂` for the ordered eigenvalues of `P`.
* `worstTV_slice`, `hit_slice_P`, `hit_slice_K`: total variation and the thresholds.

A `Slice` has at least two states. The statements for `SingleFiber` include one-point fibers, where
`mixTime_P_of_subsingleton` and `mixTime_K_of_subsingleton` give mixing time zero.

The construction of the kernels is in `Clocks.Kernel`, the single fiber in `Clocks.Fiber` and the
Poisson clock in `Clocks.Poisson`. FiberMix files are not modules, so this file and its importers
cannot use the `module` header.
-/

open Finset Matrix
open ReflectedFiber.Gaussian (fmMoves fm_P_eq fm_graph_eq)
open FiberMix (Kernel Hit)

namespace ReflectedFiber

variable {m n : ℕ}

/-! ### The matrix and the moves -/

namespace MoveData

/-- The data of FiberMix as `MoveData`. -/
def ofMoves (A : Matrix (Fin m) (Fin n) ℤ) (B : FiberMix.Moves A) : MoveData m n where
  A := A
  moves := B.val
  moves_nonempty := B.property.1
  ne_zero g hg := (B.property.2 g hg).1
  mulVec_eq_zero g hg := (B.property.2 g hg).2.1
  neg_notMem g hg := (B.property.2 g hg).2.2

theorem fmMoves_ofMoves (A : Matrix (Fin m) (Fin n) ℤ) (B : FiberMix.Moves A) :
    fmMoves (ofMoves A B) = B := rfl

theorem ofMoves_fmMoves (D : MoveData m n) : ofMoves D.A (fmMoves D) = D := rfl

theorem signed_fmMoves (D : MoveData m n) : FiberMix.signed (fmMoves D) = Walk.signedMoves D := rfl

theorem L_fmMoves (D : MoveData m n) : FiberMix.L (fmMoves D) = Geometry.moveBound D := rfl

/-- The rejection kernels agree, for every finite fiber. -/
theorem fm_K_eq (D : MoveData m n) (b : Fin m → ℤ) [Finite (FiberMix.State D.A b)] :
    (FiberMix.K (fmMoves D) b).mat = D.K b := by
  ext x y
  have h1 := FiberMix.P_w_apply (FiberMix.equalWeights (fmMoves D)) x y
  have h2 : FiberMix.P (fmMoves D) b x y = D.P b x y :=
    congrFun (congrFun (fm_P_eq (D := D) b) x) y
  have h3 : D.P b x y = ((if x = y then 1 else 0) + FiberMix.K (fmMoves D) b x y) / 2 :=
    h2.symm.trans h1
  change FiberMix.K (fmMoves D) b x y = D.K b x y
  by_cases hxy : x = y
  · have h4 : D.K b x y = 2 * D.P b x y - 1 := (D.K_apply_eq (b := b) x y).trans
      (congrArg (2 * D.P b x y - ·) (ite_eq_left hxy))
    rw [ite_eq_left hxy] at h3
    linarith
  · have h4 : D.K b x y = 2 * D.P b x y - 0 := (D.K_apply_eq (b := b) x y).trans
      (congrArg (2 * D.P b x y - ·) (ite_eq_right hxy))
    rw [ite_eq_right hxy] at h3
    linarith

end MoveData

namespace SingleFiber

variable {D : MoveData m n} (S : SingleFiber D)

/-! ### The two kernels as symmetric stochastic kernels -/

/-- `P` in the format of FiberMix. -/
noncomputable def kernelP : Kernel S.State := ⟨S.P, D.P_nonneg, D.sum_P, D.P_comm⟩

/-- `K` in the format of FiberMix. -/
noncomputable def kernelK : Kernel S.State :=
  ⟨S.K, MoveData.K_nonneg, MoveData.sum_K, MoveData.K_comm⟩

@[simp] theorem kernelP_mat : S.kernelP.mat = S.P := rfl

@[simp] theorem kernelK_mat : S.kernelK.mat = S.K := rfl

theorem kernelP_mulVec (f : S.State → ℝ) (x : S.State) :
    (S.kernelP.mat *ᵥ f) x = (f x + (S.kernelK.mat *ᵥ f) x) / 2 := by
  rw [kernelP_mat, kernelK_mat, P, D.P_eq_half, smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

/-! ### Total variation -/

section TV

variable {S} (Q : Kernel S.State)

/-- The distances agree. -/
theorem fm_TV_eq (t : ℕ) (z : S.State) :
    FiberMix.TV ((Q ^ t) z) FiberMix.uniform = S.tv Q.mat t z := by
  simp only [FiberMix.TV, FiberMix.uniform, tv, one_div]
  exact div_eq_inv_mul _ _

/-- The distance is half the `ℓ¹` distance and also the largest difference on an event. -/
theorem isGreatest_tv (t : ℕ) (z : S.State) :
    IsGreatest (Set.range fun A : Finset S.State => ∑ w ∈ A, ((Q ^ t) z w - (S.card : ℝ)⁻¹))
      (S.tv Q.mat t z) := by
  have hs : ∑ w, (Q ^ t) z w = ∑ w : S.State, FiberMix.uniform w := by
    rw [(Q ^ t).row_sum, FiberMix.sum_uniform]
  have h := FiberMix.TV_isGreatest hs
  rw [fm_TV_eq] at h
  simp only [FiberMix.uniform, one_div] at h
  exact h

/-- The worst distances agree. -/
theorem fm_worstTV_eq (t : ℕ) : FiberMix.worstTV Q t = S.worstTV Q.mat t := by
  rw [FiberMix.worstTV, sup'_univ_eq_ciSup, worstTV]
  exact congrArg iSup (funext fun z => fm_TV_eq Q t z)

theorem worstTV_antitone : Antitone (S.worstTV Q.mat) := fun s t h => by
  rw [← fm_worstTV_eq, ← fm_worstTV_eq]
  exact FiberMix.worstTV_antitone Q h

/-- A bound for every starting state holds for every random start. -/
theorem tv_random_start_le (t : ℕ) {μ : S.State → ℝ} (h0 : ∀ z, 0 ≤ μ z) (h1 : ∑ z, μ z = 1) :
    1 / 2 * ∑ w, |(μ ᵥ* Q.mat ^ t) w - (S.card : ℝ)⁻¹| ≤ S.worstTV Q.mat t := by
  rw [← fm_worstTV_eq]
  refine Eq.trans_le ?_ (FiberMix.TV_push_pow_le_worstTV Q t h0 h1)
  simp only [FiberMix.TV, FiberMix.uniform, one_div]
  exact (div_eq_inv_mul _ _).symm

/-- `Hit Q ε t` says that `t` is the mixing time and that `ε` is reached. -/
theorem hit_iff {ε : ℝ} {t : ℕ} :
    Hit Q ε t ↔ (∃ s, S.worstTV Q.mat s ≤ ε) ∧ S.mixTime Q.mat ε = t := by
  simp only [Hit, fm_worstTV_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨t, h1⟩, le_antisymm (Nat.sInf_le h1) (le_csInf ⟨t, h1⟩ fun s hs => ?_)⟩
    by_contra hlt
    exact absurd hs (not_le.2 (h2 s (not_le.1 hlt)))
  · rintro ⟨h1, rfl⟩
    exact ⟨Nat.sInf_mem (s := {s | S.worstTV Q.mat s ≤ ε}) h1,
      fun s hs => not_le.1 (Nat.notMem_of_lt_sInf hs)⟩

end TV

/-! ### Every threshold is reached -/

variable {S} in
theorem eq_zero_of_K_mulVec_eq_neg {f : S.State → ℝ} (h : S.K *ᵥ f = -f) : f = 0 := by
  have h0 := FiberMix.inner_one_add S.kernelK f
  have h1 (x : S.State) : ∑ y, S.kernelK x y * f y = -f x := congrFun h x
  simp only [h1, add_neg_cancel, mul_zero, sum_const_zero, FiberMix.signless] at h0
  have hnn (x y : S.State) : 0 ≤ S.K x y * (f x + f y) ^ 2 :=
    mul_nonneg (MoveData.K_nonneg x y) (sq_nonneg _)
  have h2 : ∑ x, ∑ y, S.K x y * (f x + f y) ^ 2 = 0 := by
    have h3 : (0 : ℝ) = (∑ x, ∑ y, S.K x y * (f x + f y) ^ 2) / 2 := h0
    linarith
  have h3 (x y : S.State) : S.K x y * (f x + f y) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).1
      ((sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hnn x y).1 h2 x (mem_univ x))
      y (mem_univ y)
  -- a state with a rejected proposal has value zero, and zeros propagate along edges
  obtain ⟨o, ho⟩ := S.exists_K_self_pos
  have hfo : f o = 0 := by
    have := (mul_eq_zero.1 (h3 o o)).resolve_left ho.ne'
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith
  have hadj (x y : S.State) (hxy : S.graph.Adj x y) (hy : f y = 0) : f x = 0 := by
    have hk : S.K x y ≠ 0 := by
      classical
      have := Walk.s_cast_pos D
      rw [K, MoveData.K_apply_of_ne hxy.ne, ite_eq_left hxy]
      positivity
    have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (h3 x y)).resolve_left hk)
    rwa [hy, add_zero] at this
  ext x
  obtain ⟨w⟩ := S.preconnected x o
  induction w with
  | nil => exact hfo
  | cons h _ ih => exact hadj _ _ h (ih ho hfo)

variable {S} in
theorem eq_of_K_mulVec_eq {f : S.State → ℝ} (h : S.K *ᵥ f = f) (z w : S.State) : f z = f w := by
  refine Precision.const_of_P_mulVec_eq (F := S.toFamily) (k := 0) f ?_ z w
  ext x
  have h1 := S.kernelP_mulVec f x
  rw [kernelK_mat, h] at h1
  exact h1.trans (by ring)

section Nontrivial

variable [Nontrivial S.State]

/-- The rejection kernel has no eigenvalue of absolute value one on functions of mean zero. -/
theorem rho_kernelK_lt_one : FiberMix.rho S.kernelK < 1 := by
  refine lt_of_le_of_ne (FiberMix.rho_le_one _) fun h1 => ?_
  obtain ⟨⟨a, ⟨f, hf, h0, ha⟩, h⟩, -⟩ := Clocks.isGreatest_rho S.kernelK
  rw [h1] at h
  rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
  · have hc := eq_of_K_mulVec_eq (S := S) (ha.trans (one_smul _ _))
    refine hf (funext fun z => ?_)
    have h2 : (Fintype.card S.State : ℝ) * f z = 0 := by
      rw [← h0, sum_congr rfl fun w _ => hc w z, sum_const, card_univ, nsmul_eq_mul]
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · exact hf (eq_zero_of_K_mulVec_eq_neg (S := S) (ha.trans (by rw [neg_smul, one_smul])))

theorem rho_kernelP_eq : FiberMix.rho S.kernelP = FiberMix.lambda₂ S.kernelP :=
  (FiberMix.lazy_spectrum S.kernelK S.kernelP S.kernelP_mulVec).2.2

theorem rho_kernelP_lt_one : FiberMix.rho S.kernelP < 1 := by
  have h := (FiberMix.lazy_spectrum S.kernelK S.kernelP S.kernelP_mulVec).2.1
  have h2 : FiberMix.lambda₂ S.kernelK ≤ FiberMix.rho S.kernelK := by
    obtain ⟨i, hi⟩ := FiberMix.lambda₂_attained S.kernelK
    exact hi.trans_le ((le_abs_self _).trans (FiberMix.abs_z_le _ i))
  rw [rho_kernelP_eq, h]
  linarith [S.rho_kernelK_lt_one]

/-- The gap of `K` is twice the gap of `P`. -/
theorem gap_kernelK : FiberMix.gap S.kernelK = 2 * FiberMix.gap S.kernelP := by
  have h := (FiberMix.lazy_spectrum S.kernelK S.kernelP S.kernelP_mulVec).2.1
  rw [FiberMix.gap, FiberMix.gap, h]
  ring

/-- `λ₂` is the second of the ordered eigenvalues of `P`, counted with multiplicity. -/
theorem lambda₂_kernelP (h : 1 < S.card) :
    FiberMix.lambda₂ S.kernelP = (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩ := by
  have hθ : Precision.theta S.toFamily 0 = (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩ :=
    Precision.theta_eq (F := S.toFamily) (k := 0) h
  obtain ⟨h0, -, ⟨f, hf, hs, hne⟩, hc⟩ := Precision.gap (F := S.toFamily) (k := 0) h
  rw [← hθ]
  obtain ⟨⟨g, hg, hg0, hge⟩, hub⟩ := Clocks.isGreatest_lambda₂ S.kernelP
  refine le_antisymm ?_ (hub ⟨f, hne, hs, hf⟩)
  have h1 := hc g hg0
  have h2 : ∑ z, (S.P *ᵥ g) z ^ 2 = FiberMix.lambda₂ S.kernelP ^ 2 * ∑ z, g z ^ 2 := by
    rw [show S.P *ᵥ g = _ from hge, mul_sum]
    exact sum_congr rfl fun z _ => mul_pow _ _ _
  have hN : 0 < ∑ z, g z ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    exact sum_pos' (fun x _ => sq_nonneg _) ⟨x, mem_univ x, sq_pos_of_ne_zero hx⟩
  have h3 := le_of_mul_le_mul_right (h2.symm.trans_le h1) hN
  exact le_of_sq_le_sq h3 h0

end Nontrivial

theorem exists_hit_P {ε : ℝ} (hε : 0 < ε) : ∃ t, Hit S.kernelP ε t := by
  rcases subsingleton_or_nontrivial S.State with h | h
  · exact ⟨0, FiberMix.hit_zero_of_subsingleton _ hε.le⟩
  · exact Clocks.exists_hit _ S.rho_kernelP_lt_one hε

theorem exists_hit_K {ε : ℝ} (hε : 0 < ε) : ∃ t, Hit S.kernelK ε t := by
  rcases subsingleton_or_nontrivial S.State with h | h
  · exact ⟨0, FiberMix.hit_zero_of_subsingleton _ hε.le⟩
  · exact Clocks.exists_hit _ S.rho_kernelK_lt_one hε

/-- The thresholds of `P` in FiberMix are the mixing times. -/
theorem hit_P_iff {ε : ℝ} (hε : 0 < ε) {t : ℕ} : Hit S.kernelP ε t ↔ S.mixTime S.P ε = t := by
  obtain ⟨s, hs⟩ := S.exists_hit_P hε
  rw [hit_iff]
  exact and_iff_right ((hit_iff _).1 hs).1

/-- The thresholds of `K` in FiberMix are the mixing times. -/
theorem hit_K_iff {ε : ℝ} (hε : 0 < ε) {t : ℕ} : Hit S.kernelK ε t ↔ S.mixTime S.K ε = t := by
  obtain ⟨s, hs⟩ := S.exists_hit_K hε
  rw [hit_iff]
  exact and_iff_right ((hit_iff _).1 hs).1

theorem mixTime_P_le_iff {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    S.mixTime S.P ε ≤ t ↔ S.worstTV S.P t ≤ ε := by
  rw [((S.hit_P_iff hε).2 rfl).le_iff, fm_worstTV_eq, kernelP_mat]

theorem mixTime_K_le_iff {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    S.mixTime S.K ε ≤ t ↔ S.worstTV S.K t ≤ ε := by
  rw [((S.hit_K_iff hε).2 rfl).le_iff, fm_worstTV_eq, kernelK_mat]

/-! ### One-point and larger fibers -/

theorem mixTime_P_of_subsingleton [Subsingleton S.State] {ε : ℝ} (hε : 0 ≤ ε) :
    S.mixTime S.P ε = 0 := mixTime_of_subsingleton D.sum_P hε

theorem mixTime_K_of_subsingleton [Subsingleton S.State] {ε : ℝ} (hε : 0 ≤ ε) :
    S.mixTime S.K ε = 0 := mixTime_of_subsingleton MoveData.sum_K hε

/-- At time zero the distance is `1 - 1 / M`. -/
theorem worstTV_zero (Q : Kernel S.State) : S.worstTV Q.mat 0 = 1 - 1 / (S.card : ℝ) := by
  rw [← fm_worstTV_eq, FiberMix.worstTV_zero]
  rfl

variable {S} in
theorem lt_worstTV_zero (h : 1 < S.card) (Q : Kernel S.State) {ε : ℝ} (hε : ε < 1 / 2) :
    ε < S.worstTV Q.mat 0 := by
  have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast h
  have h3 : 1 / (S.card : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
  rw [worstTV_zero]
  linarith

variable {S} in
/-- A nontrivial fiber needs at least one step at every accuracy below `1 / 2`. -/
theorem one_le_mixTime_P (h : 1 < S.card) {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1 / 2) :
    1 ≤ S.mixTime S.P ε := by
  by_contra! h1
  exact absurd ((S.mixTime_P_le_iff h0).1 (Nat.lt_one_iff.1 h1).le)
    (not_le.2 (lt_worstTV_zero h S.kernelP hε))

variable {S} in
theorem one_le_mixTime_K (h : 1 < S.card) {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1 / 2) :
    1 ≤ S.mixTime S.K ε := by
  by_contra! h1
  exact absurd ((S.mixTime_K_le_iff h0).1 (Nat.lt_one_iff.1 h1).le)
    (not_le.2 (lt_worstTV_zero h S.kernelK hε))

/-! ### Comparison with FiberMix -/

instance : Finite (FiberMix.State D.A S.rhs) := S.finite

/-- The hypotheses `Good` of FiberMix describe the collection `𝒞(A, B)` of Chapter 7. -/
theorem good_iff {b : Fin m → ℤ} : FiberMix.Good D.A (fmMoves D) b ↔ b ∈ collection D := by
  rw [mem_collection_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [fm_graph_eq] at h3
    exact ⟨⟨b, h1, h2.to_nonempty.elim fun x => ⟨x.1, x.2⟩, h3.preconnected⟩, rfl,
      (one_lt_card_iff _).2 h2⟩
  · rintro ⟨S, rfl, h⟩
    exact ⟨S.finite, S.one_lt_card_iff.1 h, (fm_graph_eq (D := D) S.rhs).symm ▸ S.connected⟩

/-- A fiber with at least two states as a `Slice`. -/
def slice (h : 1 < S.card) : FiberMix.Slice D.A (fmMoves D) :=
  ⟨S.rhs, good_iff.2 (mem_collection_iff.2 ⟨S, rfl, h⟩)⟩

/-- A `Slice` as a single fiber. -/
def ofSlice (T : FiberMix.Slice D.A (fmMoves D)) : SingleFiber D :=
  ⟨T.b, T.finite, T.nontrivial.to_nonempty.elim fun x => ⟨x.1, x.2⟩,
    (fm_graph_eq (D := D) T.b ▸ T.connected).preconnected⟩

theorem one_lt_card_ofSlice (T : FiberMix.Slice D.A (fmMoves D)) : 1 < (ofSlice T).card :=
  (one_lt_card_iff _).2 T.nontrivial

/-- Single fibers with at least two states are the same as slices. -/
def sliceEquiv : {S : SingleFiber D // 1 < S.card} ≃ FiberMix.Slice D.A (fmMoves D) where
  toFun S := S.1.slice S.2
  invFun T := ⟨ofSlice T, one_lt_card_ofSlice T⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {S} (h : 1 < S.card)

theorem card_slice : (S.slice h).M = S.card := rfl

theorem width_slice : (S.slice h).D = S.width := rfl

theorem dist_slice (x y : S.State) : (S.slice h).d x y = S.graph.dist x y :=
  congrArg (fun G : SimpleGraph S.State => G.dist x y) (fm_graph_eq S.rhs)

theorem diam_slice : (S.slice h).R = S.diam :=
  sup_congr rfl fun x _ => sup_congr rfl fun y _ => dist_slice h x y

theorem coordBall_slice (x : S.State) (r : ℝ) :
    (S.slice h).U x r = Geometry.coordBall (b := S.rhs) x r := by
  refine Finset.ext fun y => ?_
  exact (FiberMix.mem_U x y r).trans Geometry.mem_coordBall.symm

theorem graphBall_slice (x : S.State) (r : ℝ) :
    (S.slice h).Q x r = Geometry.graphBall (b := S.rhs) x r := by
  refine Finset.ext fun y => ?_
  refine (FiberMix.mem_Q (fmMoves D) x y r).trans (Iff.trans ?_ Geometry.mem_graphBall.symm)
  exact iff_of_eq (congrArg (fun d : ℕ => (d : ℝ) ≤ r) (dist_slice h x y))

/-- The volume `V(x, r)`. -/
theorem volume_slice (x : S.State) (r : ℝ) :
    (S.slice h).V x r = (Geometry.graphBall (b := S.rhs) x r).card :=
  congrArg Finset.card (graphBall_slice h x r)

theorem _root_.ReflectedFiber.Clocks.kernel_ext {X : Type*} [Fintype X] {Q Q' : Kernel X}
    (h : Q.mat = Q'.mat) : Q = Q' := by
  cases Q; cases Q'; cases h; rfl

/-- The half-lazy kernels agree. -/
theorem kernelP_slice : (S.slice h).P = S.kernelP :=
  Clocks.kernel_ext (X := S.State) (fm_P_eq (D := D) S.rhs)

/-- The rejection kernels agree. -/
theorem kernelK_slice : (S.slice h).K = S.kernelK :=
  Clocks.kernel_ext (X := S.State) (D.fm_K_eq S.rhs)

/-- The energy `E_T` of Chapter 8, with counting measure and only the edges inside `T`. -/
theorem energy_slice (T : Finset S.State) (f : S.State → ℝ) :
    FiberMix.E (S.slice h).P T f = 1 / 2 * ∑ u ∈ T, ∑ v ∈ T, S.P u v * (f u - f v) ^ 2 := by
  rw [kernelP_slice]
  exact div_eq_inv_mul _ _ |>.trans (by rw [one_div]; rfl)

/-- On the whole fiber the energy is `⟨f, (I - P) f⟩` for counting measure. -/
theorem energy_slice_univ (f : S.State → ℝ) :
    FiberMix.E (S.slice h).P (univ : Finset S.State) f = ∑ z, f z * (f z - (S.P *ᵥ f) z) := by
  rw [kernelP_slice]
  exact (FiberMix.inner_one_sub S.kernelP f).symm

/-- The gap of FiberMix is `1 - λ₂` for the ordered eigenvalues of `P`. -/
theorem gap_slice :
    FiberMix.gap (S.slice h).P = 1 - (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩ := by
  have := S.one_lt_card_iff.1 h
  rw [kernelP_slice, ← lambda₂_kernelP S h]
  rfl

/-- The rate `ρ(K)` of FiberMix is the largest absolute value of an eigenvalue of `K` with an
eigenfunction of mean zero. -/
theorem isGreatest_rho_slice :
    IsGreatest (abs '' Clocks.meanZeroEigenvalues S.K) (FiberMix.rho (S.slice h).K) := by
  have := S.one_lt_card_iff.1 h
  rw [kernelK_slice]
  exact Clocks.isGreatest_rho S.kernelK

theorem worstTV_slice_P (t : ℕ) : FiberMix.worstTV (S.slice h).P t = S.worstTV S.P t := by
  rw [kernelP_slice]
  exact fm_worstTV_eq S.kernelP t

theorem worstTV_slice_K (t : ℕ) : FiberMix.worstTV (S.slice h).K t = S.worstTV S.K t := by
  rw [kernelK_slice]
  exact fm_worstTV_eq S.kernelK t

/-- The thresholds of `P` agree. -/
theorem hit_slice_P {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    Hit (S.slice h).P ε t ↔ S.mixTime S.P ε = t := by
  rw [kernelP_slice]
  exact S.hit_P_iff hε

/-- The thresholds of `K` agree. -/
theorem hit_slice_K {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    Hit (S.slice h).K ε t ↔ S.mixTime S.K ε = t := by
  rw [kernelK_slice]
  exact S.hit_K_iff hε

end SingleFiber

/-! ### The accelerated quantities of a family -/

namespace FiberFamily

variable {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

/-- The accelerated energy uses probability and the factor `L²`, the energy of Chapter 8 counting
measure and no factor. -/
theorem energy_eq_slice (h : 1 < F.card k) (f : F.State k → ℝ) :
    F.energy k f = (F.scale k : ℝ) ^ 2 * ((F.card k : ℝ)⁻¹ *
      FiberMix.E ((F.single k).slice h).P (univ : Finset (F.State k)) f) := by
  rw [energy, inner]
  exact congrArg (fun e => (F.scale k : ℝ) ^ 2 * ((F.card k : ℝ)⁻¹ * e))
    (SingleFiber.energy_slice_univ (S := F.single k) h f).symm

/-- The first nonzero eigenvalue of `L² (1 - P)` is `L²` times the gap. -/
theorem eigenvalue_one_eq_slice (h : 1 < F.card k) :
    F.eigenvalue k 1 = (F.scale k : ℝ) ^ 2 * FiberMix.gap ((F.single k).slice h).P :=
  (dite_eq_left h).trans (congrArg ((F.scale k : ℝ) ^ 2 * ·)
    (SingleFiber.gap_slice (S := F.single k) h).symm)

end FiberFamily

end ReflectedFiber
