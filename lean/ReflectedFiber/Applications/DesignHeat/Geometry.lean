module

public import ReflectedFiber.Applications.DesignHeat.Moments
public import ReflectedFiber.Neumann
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The five-dimensional body and its chamber

`paper/special.tex`, Chapter "A five-dimensional design constant", §1 and §2.

* `K5`: the body `{y : uᵀ y ≥ -1, u ∈ {-1, 1}⁵, ∏ uᵢ = 1}`.
* `G`, `act`: permutations and even sign changes, `1920` isometries (`card_G`, `act_injective`,
  `exists_act_comp`, `exists_act_symm`) preserving `K5`.
* `F5`: the chamber `y₁ ≥ y₂ ≥ y₃ ≥ y₄ ≥ |y₅|`, `y₁ + y₂ + y₃ + y₄ - y₅ ≤ 1`. It is the part of `K5` in
  the ordered cone (`mem_K5_iff_of_cone`) and the simplex with vertices `0` and `vert i`
  (`mem_F5_iff_simplex`).
* `exists_act_mem_F5`, `integral_K5`: the images of `F5` cover `K5` and overlap in null sets.
* `integral_norm_sq`, `integral_coord`, `integral_coord_sq`: the moments `50/189`, `0`, `10/189`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.DesignHeat

/-- A sign vector with product one. -/
def IsSign (u : Fin 5 → ℝ) : Prop := (∀ i, u i = 1 ∨ u i = -1) ∧ ∏ i, u i = 1

/-- The body `K₅`. -/
def K5 : Set (E 5) := {y | ∀ u, IsSign u → -1 ≤ ∑ i, u i * y i}

/-- The ordered cone. -/
def Cone5 : Set (E 5) := {y | y 1 ≤ y 0 ∧ y 2 ≤ y 1 ∧ y 3 ≤ y 2 ∧ |y 4| ≤ y 3}

/-- The chamber `F`. -/
def F5 : Set (E 5) := {y | y ∈ Cone5 ∧ y 0 + y 1 + y 2 + y 3 - y 4 ≤ 1}

/-! ### The body -/

theorem abs_le_one {y : E 5} (hy : y ∈ K5) (i : Fin 5) : |y i| ≤ 1 := by
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → -1 ≤ c * y i := by
    intro c hc
    obtain ⟨j, hj⟩ : ∃ j : Fin 5, j ≠ i := by revert i; decide
    have h1 := hy (fun k => if k = i then c else if k = j then c else 1) ⟨fun k => by
      dsimp only; split_ifs <;> simp [hc], by
      rw [← mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
        ← mul_prod_erase _ _ (mem_erase.2 ⟨hj, Finset.mem_univ j⟩), ite_eq_right hj,
        ite_eq_left rfl, prod_eq_one fun k hk => ?_]
      · rcases hc with rfl | rfl <;> norm_num
      · rw [mem_erase, mem_erase] at hk
        rw [ite_eq_right hk.2.1, ite_eq_right hk.1]⟩
    have h2 := hy (fun k => if k = i then c else if k = j then -c else -1) ⟨fun k => by
      dsimp only; rcases hc with rfl | rfl <;> split_ifs <;> simp, by
      revert i j; intro i j hj _
      rcases hc with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hj | simp [Fin.prod_univ_five]⟩
    have h3 : (∑ k, (if k = i then c else if k = j then c else 1) * y k) +
        ∑ k, (if k = i then c else if k = j then -c else -1) * y k = 2 * (c * y i) := by
      rw [← sum_add_distrib, sum_eq_single i]
      · simp; ring
      · intro k _ hk
        rw [ite_eq_right hk, ite_eq_right hk]
        split_ifs <;> ring
      · simp
    linarith
  rw [abs_le]
  constructor
  · linarith [key 1 (.inl rfl)]
  · linarith [key (-1) (.inr rfl)]

theorem isClosed_K5 : IsClosed K5 := by
  simp only [K5, ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem isCompact_K5 : IsCompact K5 := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_K5
    (isBounded_iff_forall_norm_le.2 ⟨3, fun y hy => ?_⟩)
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_le_sum fun i _ => (?_ : ‖y i‖ ^ 2 ≤ 1)).trans (by norm_num)
  rw [Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le_one hy i)

theorem convex_K5 : Convex ℝ K5 := by
  intro x hx y hy a b ha hb hab u hu
  have h1 := mul_le_mul_of_nonneg_left (hx u hu) ha
  have h2 := mul_le_mul_of_nonneg_left (hy u hu) hb
  have h3 : ∑ i, u i * (a • x + b • y) i = a * ∑ i, u i * x i + b * ∑ i, u i * y i := by
    simp only [mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [h3]
  linarith

/-- The origin is strict. -/
theorem zero_mem_interior : (0 : E 5) ∈ interior K5 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 5, by norm_num, fun y hy u hu => ?_⟩
  have hn : ‖y‖ < 1 / 5 := by simpa using hy
  have h (i : Fin 5) : -(1 / 5) ≤ u i * y i := by
    have h1 := abs_le.1 ((PiLp.norm_apply_le y i).trans hn.le)
    rcases hu.1 i with e | e <;> rw [e] <;> linarith
  have := sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => h i
  simp at this
  linarith

theorem nonempty_interior : (interior K5).Nonempty := ⟨0, zero_mem_interior⟩

/-! ### The group -/

/-- Permutations with even sign changes. -/
abbrev G : Type := Equiv.Perm (Fin 5) × {ε : Fin 5 → ℤˣ // ∏ i, ε i = 1}

/-- The order `5! · 16` of the group. -/
theorem card_G : Fintype.card G = 1920 := by
  have h : Fintype.card {ε : Fin 5 → ℤˣ // ∏ i, ε i = 1} = 16 := by decide
  rw [Fintype.card_prod, Fintype.card_perm, h, Fintype.card_fin]
  rfl

/-- A sign as a real number. -/
def sg (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)

theorem sg_cases (e : ℤˣ) : sg e = 1 ∨ sg e = -1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [sg]

@[simp] theorem sg_mul_self (e : ℤˣ) : sg e * sg e = 1 := by
  rcases sg_cases e with h | h <;> rw [h] <;> norm_num

@[simp] theorem sg_sq (e : ℤˣ) : sg e ^ 2 = 1 := by rw [sq, sg_mul_self]

theorem sg_injective : Function.Injective sg := fun a b h => by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    first | rfl | (norm_num [sg] at h)

theorem prod_sg {ε : Fin 5 → ℤˣ} (h : ∏ i, ε i = 1) : ∏ i, sg (ε i) = 1 := by
  have h1 := congrArg (fun e : ℤˣ => ((e : ℤ) : ℝ)) h
  simpa [sg] using h1

/-- The isometry `(g y)ᵢ = εᵢ y_{σ i}`. -/
def act (g : G) : E 5 ≃ₗᵢ[ℝ] E 5 where
  toFun y := WithLp.toLp 2 fun i => sg (g.2.1 i) * y (g.1 i)
  invFun y := WithLp.toLp 2 fun j => sg (g.2.1 (g.1.symm j)) * y (g.1.symm j)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv y := by ext i; simp [← mul_assoc]
  right_inv y := by ext i; simp [← mul_assoc]
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs,
      mul_pow, sg_sq, one_mul]
    exact Equiv.sum_comp g.1 fun i => y i ^ 2

@[simp] theorem act_apply (g : G) (y : E 5) (i : Fin 5) : act g y i = sg (g.2.1 i) * y (g.1 i) := rfl

@[simp] theorem act_symm_apply (g : G) (y : E 5) (j : Fin 5) :
    (act g).symm y j = sg (g.2.1 (g.1.symm j)) * y (g.1.symm j) := rfl

theorem act_injective : Function.Injective act := by
  intro g h e
  have h1 (y : E 5) (i : Fin 5) : sg (g.2.1 i) * y (g.1 i) = sg (h.2.1 i) * y (h.1 i) := by
    rw [← act_apply, e, act_apply]
  have hp (i : Fin 5) : g.1 i = h.1 i := by
    by_contra hne
    have h2 := h1 (EuclideanSpace.single (g.1 i) 1) i
    rw [PiLp.single_apply, PiLp.single_apply, ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at h2
    rcases sg_cases (g.2.1 i) with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  refine Prod.ext (Equiv.ext hp) (Subtype.ext (funext fun i => sg_injective ?_))
  have h2 := h1 (WithLp.toLp 2 fun _ => 1) i
  simpa using h2

/-- The isometries are closed under composition. -/
theorem exists_act_comp (g h : G) : ∃ k : G, ∀ y, act k y = act g (act h y) := by
  refine ⟨⟨h.1 * g.1 , ⟨fun i => g.2.1 i * h.2.1 (g.1 i), ?_⟩⟩, fun y => ?_⟩
  · rw [prod_mul_distrib, g.2.2, Equiv.prod_comp g.1 fun i => h.2.1 i, h.2.2, one_mul]
  · ext i; simp [sg, mul_assoc]

/-- The isometries are closed under inverses. -/
theorem exists_act_symm (g : G) : ∃ k : G, ∀ y, act k y = (act g).symm y := by
  refine ⟨⟨g.1.symm, ⟨fun i => g.2.1 (g.1.symm i), ?_⟩⟩, fun y => ?_⟩
  · rw [Equiv.prod_comp g.1.symm fun i => g.2.1 i, g.2.2]
  · ext i; simp

theorem act_mem_K5 (g : G) {y : E 5} (hy : y ∈ K5) : act g y ∈ K5 := by
  intro u hu
  have h1 := hy (fun j => u (g.1.symm j) * sg (g.2.1 (g.1.symm j))) ⟨fun j => by
    rcases hu.1 (g.1.symm j) with h | h <;> rcases sg_cases (g.2.1 (g.1.symm j)) with h' | h' <;>
      simp [h, h'], by
    rw [Equiv.prod_comp g.1.symm fun i => u i * sg (g.2.1 i), prod_mul_distrib, hu.2, prod_sg g.2.2,
      one_mul]⟩
  rw [← Equiv.sum_comp g.1] at h1
  simpa [mul_assoc] using h1

theorem act_symm_mem_K5 (g : G) {y : E 5} (hy : y ∈ K5) : (act g).symm y ∈ K5 := by
  obtain ⟨k, hk⟩ := exists_act_symm g
  rw [← hk]
  exact act_mem_K5 k hy

theorem act_mem_K5_iff (g : G) {y : E 5} : act g y ∈ K5 ↔ y ∈ K5 :=
  ⟨fun h => by simpa using act_symm_mem_K5 g h, act_mem_K5 g⟩

/-! ### The chamber -/

/-- In the ordered cone one inequality describes the body. -/
theorem mem_K5_iff_of_cone {y : E 5} (hy : y ∈ Cone5) :
    y ∈ K5 ↔ y 0 + y 1 + y 2 + y 3 - y 4 ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  have h4 := abs_le.1 h3
  constructor
  · intro h
    have := h ![-1, -1, -1, -1, 1] ⟨fun i => by fin_cases i <;> simp, by
      simp [Fin.prod_univ_five]⟩
    simp [Fin.sum_univ_five] at this
    linarith
  · intro h u hu
    obtain ⟨hu1, hu2⟩ := hu
    rw [Fin.prod_univ_five] at hu2
    rw [Fin.sum_univ_five]
    rcases hu1 0 with e0 | e0 <;> rcases hu1 1 with e1 | e1 <;> rcases hu1 2 with e2 | e2 <;>
      rcases hu1 3 with e3 | e3 <;> rcases hu1 4 with e4 | e4 <;>
      rw [e0, e1, e2, e3, e4] at hu2 ⊢ <;> first | (norm_num at hu2; done) | linarith

theorem mem_F5_iff {y : E 5} : y ∈ F5 ↔ y ∈ Cone5 ∧ y ∈ K5 :=
  and_congr_right fun h => (mem_K5_iff_of_cone h).symm

theorem F5_subset : F5 ⊆ K5 := fun _ hy => (mem_F5_iff.1 hy).2

theorem zero_mem_F5 : (0 : E 5) ∈ F5 := by simp [F5, Cone5]

theorem isClosed_F5 : IsClosed F5 := by
  have h : F5 = {y | y 1 ≤ y 0} ∩ {y | y 2 ≤ y 1} ∩ {y | y 3 ≤ y 2} ∩ {y | |y 4| ≤ y 3} ∩
      {y | y 0 + y 1 + y 2 + y 3 - y 4 ≤ 1} := by
    ext y; simp only [F5, Cone5, mem_ofPred_eq, mem_inter_iff]; tauto
  rw [h]
  refine ((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_) <;> fun_prop

theorem isCompact_F5 : IsCompact F5 := isCompact_K5.of_isClosed_subset isClosed_F5 F5_subset

/-- Every point has an image in the ordered cone. -/
theorem exists_act_symm_mem_cone (y : E 5) : ∃ g : G, (act g).symm y ∈ Cone5 := by
  classical
  let τ : Equiv.Perm (Fin 5) := Tuple.sort fun i => -|y i|
  have hτ : Monotone ((fun i => -|y i|) ∘ τ) := Tuple.monotone_sort _
  have hτ' (i j : Fin 5) (h : i ≤ j) : |y (τ j)| ≤ |y (τ i)| := neg_le_neg_iff.1 (hτ h)
  let s (j : Fin 5) : ℤˣ := if 0 ≤ y (τ j) then 1 else -1
  have hs (j : Fin 5) : sg (s j) * y (τ j) = |y (τ j)| := by
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h]; simp [sg]
    · rw [abs_of_neg (not_le.1 h)]; simp [sg]
  let δ : Fin 5 → ℤˣ := ![s 0, s 1, s 2, s 3, s 0 * s 1 * s 2 * s 3]
  have hδ : ∏ j, δ j = 1 := by
    simp only [Fin.prod_univ_five, δ]
    exact Int.units_mul_self _
  refine ⟨⟨τ.symm, ⟨fun i => δ (τ.symm i), by rw [Equiv.prod_comp τ.symm fun i => δ i, hδ]⟩⟩, ?_⟩
  have hx (j : Fin 5) : (act ⟨τ.symm, ⟨fun i => δ (τ.symm i), by
      rw [Equiv.prod_comp τ.symm fun i => δ i, hδ]⟩⟩).symm y j = sg (δ j) * y (τ j) := by simp
  have h4 : |sg (δ 4) * y (τ 4)| = |y (τ 4)| := by
    rw [abs_mul]
    rcases sg_cases (δ 4) with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hx]
  · exact (hs 1).trans_le ((hτ' 0 1 (by decide)).trans_eq (hs 0).symm)
  · exact (hs 2).trans_le ((hτ' 1 2 (by decide)).trans_eq (hs 1).symm)
  · exact (hs 3).trans_le ((hτ' 2 3 (by decide)).trans_eq (hs 2).symm)
  · rw [h4]
    exact (hτ' 3 4 (by decide)).trans_eq (hs 3).symm

/-- **The images of the chamber cover the body.** -/
theorem exists_act_mem_F5 {y : E 5} (hy : y ∈ K5) : ∃ g : G, ∃ a ∈ F5, act g a = y := by
  obtain ⟨g, hg⟩ := exists_act_symm_mem_cone y
  exact ⟨g, _, mem_F5_iff.2 ⟨hg, act_symm_mem_K5 g hy⟩, by simp⟩

/-- Points off the reflecting hyperplanes. -/
def Generic (y : E 5) : Prop := (∀ i, y i ≠ 0) ∧ ∀ i j, i ≠ j → |y i| ≠ |y j|

theorem abs_antitone_of_cone {x : E 5} (h : x ∈ Cone5) : Antitone fun j => |x j| := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have a := abs_nonneg (x 4)
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i
  · change |x 1| ≤ |x 0|
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h0
  · change |x 2| ≤ |x 1|
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h1
  · change |x 3| ≤ |x 2|
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h2
  · change |x 4| ≤ |x 3|
    rw [abs_of_nonneg (show 0 ≤ x 3 by linarith)]; exact h3

/-- Off the hyperplanes the group element is unique. -/
theorem act_unique {y : E 5} (hy : Generic y) {g h : G} (hg : (act g).symm y ∈ Cone5)
    (hh : (act h).symm y ∈ Cone5) : g = h := by
  have habs (g : G) (j : Fin 5) : |(act g).symm y j| = |y (g.1.symm j)| := by
    rw [act_symm_apply, abs_mul]
    rcases sg_cases (g.2.1 (g.1.symm j)) with e | e <;> simp [e]
  have hm (g : G) (hg : (act g).symm y ∈ Cone5) : Monotone ((fun i => -|y i|) ∘ g.1.symm) := by
    intro i j hij
    have := abs_antitone_of_cone hg hij
    simp only [habs] at this
    exact neg_le_neg this
  have h1 := Tuple.unique_monotone (hm g hg) (hm h hh)
  have h2 (j : Fin 5) : g.1.symm j = h.1.symm j := by
    by_contra hne
    exact hy.2 _ _ hne (neg_injective (congrFun h1 j))
  have h3 : g.1 = h.1 := by
    have := Equiv.ext h2
    rw [← Equiv.symm_symm g.1, this, Equiv.symm_symm]
  have key (j : Fin 5) (a : 0 ≤ (act g).symm y j) (b : 0 ≤ (act h).symm y j) :
      g.2.1 (g.1.symm j) = h.2.1 (g.1.symm j) := by
    rw [act_symm_apply] at a b
    rw [← h2] at b
    have hne := hy.1 (g.1.symm j)
    refine sg_injective ?_
    rcases sg_cases (g.2.1 (g.1.symm j)) with e | e <;>
      rcases sg_cases (h.2.1 (g.1.symm j)) with e' | e' <;> rw [e] at a <;> rw [e'] at b <;>
      rw [e, e'] <;> exact absurd (by linarith) hne
  have pos (g : G) (hg : (act g).symm y ∈ Cone5) : 0 ≤ (act g).symm y 0 ∧ 0 ≤ (act g).symm y 1 ∧
      0 ≤ (act g).symm y 2 ∧ 0 ≤ (act g).symm y 3 := by
    obtain ⟨h0, h1, h2, h3⟩ := hg
    have a := (abs_nonneg _).trans h3
    exact ⟨by linarith, by linarith, by linarith, a⟩
  obtain ⟨a0, a1, a2, a3⟩ := pos g hg
  obtain ⟨b0, b1, b2, b3⟩ := pos h hh
  have k0 := key 0 a0 b0
  have k1 := key 1 a1 b1
  have k2 := key 2 a2 b2
  have k3 := key 3 a3 b3
  have k4 : g.2.1 (g.1.symm 4) = h.2.1 (g.1.symm 4) := by
    have p1 := g.2.2
    have p2 := h.2.2
    rw [← Equiv.prod_comp g.1.symm, Fin.prod_univ_five] at p1 p2
    rw [k0, k1, k2, k3] at p1
    exact mul_left_cancel (p1.trans p2.symm)
  refine Prod.ext h3 (Subtype.ext (funext fun i => ?_))
  obtain ⟨j, rfl⟩ := g.1.symm.surjective i
  fin_cases j
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4

theorem ae_ne_zero_of_linear (l : E 5 →ₗ[ℝ] ℝ) (hl : l ≠ 0) : ∀ᵐ y : E 5, l y ≠ 0 := by
  have h := Measure.addHaar_submodule (volume : Measure (E 5)) (LinearMap.ker l)
    fun h => hl (LinearMap.ker_eq_top.1 h)
  rw [ae_iff]
  convert! h using 2
  ext y; simp

theorem ae_generic : ∀ᵐ y : E 5, Generic y := by
  have h1 (i : Fin 5) : ∀ᵐ y : E 5, y i ≠ 0 :=
    ae_ne_zero_of_linear (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).toLinearMap fun h => by
      have := LinearMap.congr_fun h (EuclideanSpace.single i 1)
      simp at this
  have h2 (i j : Fin 5) (hij : i ≠ j) (c : ℝ) : ∀ᵐ y : E 5, y i + c * y j ≠ 0 :=
    ae_ne_zero_of_linear ((EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).toLinearMap +
      c • (EuclideanSpace.proj j : E 5 →L[ℝ] ℝ).toLinearMap) fun h => by
      have := LinearMap.congr_fun h (EuclideanSpace.single i 1)
      simp [hij.symm] at this
  have h3 : ∀ᵐ y : E 5, ∀ i j, i ≠ j → y i + 1 * y j ≠ 0 ∧ y i + (-1) * y j ≠ 0 := by
    simp only [ae_all_iff]
    exact fun i j hij => (h2 i j hij 1).and (h2 i j hij (-1))
  filter_upwards [ae_all_iff.2 h1, h3] with y a b
  refine ⟨a, fun i j hij h => ?_⟩
  obtain ⟨c, d⟩ := b i j hij
  rcases abs_eq_abs.1 h with e | e
  · exact d (by rw [e]; ring)
  · exact c (by rw [e]; ring)

theorem measurePreserving_act (g : G) : MeasurePreserving (act g) (volume : Measure (E 5)) volume :=
  (act g).measurePreserving

/-- Integration over the body as a sum of integrals over the chamber. -/
theorem setIntegral_K5 {f : E 5 → ℝ} (hf : IntegrableOn f K5) :
    ∫ y in K5, f y = ∑ g : G, ∫ y in F5, f (act g y) := by
  classical
  have hi (g : G) : Integrable (F5.indicator fun y => f (act g y)) := by
    refine IntegrableOn.integrable_indicator ?_ isClosed_F5.measurableSet
    have h1 : IntegrableOn (f ∘ act g) (act g ⁻¹' K5) :=
      ((measurePreserving_act g).integrableOn_comp_preimage
        (act g).toHomeomorph.measurableEmbedding).2 hf
    exact h1.mono_set fun y hy => act_mem_K5 g (F5_subset hy)
  have h1 (g : G) : ∫ y in F5, f (act g y) =
      ∫ y, F5.indicator (fun y => f (act g y)) ((act g).symm y) := by
    rw [← integral_indicator isClosed_F5.measurableSet]
    exact ((act g).symm.measurePreserving.integral_comp
      (act g).symm.toHomeomorph.measurableEmbedding _).symm
  have hi' (g : G) : Integrable fun y => F5.indicator (fun y => f (act g y)) ((act g).symm y) :=
    ((act g).symm.measurePreserving.integrable_comp_emb
      (act g).symm.toHomeomorph.measurableEmbedding).2 (hi g)
  simp only [h1]
  rw [← integral_finsetSum _ fun g _ => hi' g,
    ← integral_indicator isClosed_K5.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_generic] with y hy
  by_cases hK : y ∈ K5
  · obtain ⟨g, hg⟩ := exists_act_symm_mem_cone y
    rw [indicator_of_mem hK, sum_eq_single g]
    · rw [indicator_of_mem (mem_F5_iff.2 ⟨hg, act_symm_mem_K5 g hK⟩), LinearIsometryEquiv.apply_symm_apply]
    · intro h _ hne
      exact indicator_of_notMem (fun hh => hne (act_unique hy (mem_F5_iff.1 hh).1 hg)) _
    · simp
  · rw [indicator_of_notMem hK, sum_eq_zero fun g _ => indicator_of_notMem (fun h => hK ?_) _]
    simpa using act_mem_K5 g (F5_subset h)

theorem volume_K5_pos : 0 < volume.real K5 :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ nonempty_interior).ne'
    isCompact_K5.measure_lt_top.ne

/-- The chamber has the volume `1/1920` of the body. -/
theorem volume_K5 : volume.real K5 = 1920 * volume.real F5 := by
  have h := setIntegral_K5 (f := fun _ => 1)
    (integrableOn_const isCompact_K5.measure_lt_top.ne)
  simp only [setIntegral_const, smul_eq_mul, mul_one, sum_const, card_univ, card_G,
    nsmul_eq_mul] at h
  exact_mod_cast h

theorem volume_F5_pos : 0 < volume.real F5 := by
  have := volume_K5_pos
  rw [volume_K5] at this
  linarith

theorem integral_vol (K : Set (E 5)) (f : E 5 → ℝ) :
    ∫ y, f y ∂Body.vol K = (volume.real K)⁻¹ * ∫ y in K, f y := by
  rw [Body.vol, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  rfl

/-- **Partition of the normalized integral into the images of the chamber.** -/
theorem integral_K5 {f : E 5 → ℝ} (hf : IntegrableOn f K5) :
    ∫ y, f y ∂Body.vol K5 = 1 / 1920 * ∑ g : G, ∫ y, f (act g y) ∂Body.vol F5 := by
  simp only [integral_vol]
  rw [setIntegral_K5 hf, volume_K5, ← mul_sum, mul_inv]
  ring

/-! ### Invariance of the normalized volume -/

theorem preimage_K5 (g : G) :
    Neumann.chart (act g).toContinuousLinearEquiv 0 ⁻¹' K5 = K5 := by
  ext y
  rw [Set.mem_preimage, Neumann.chart_apply, zero_add]
  exact act_mem_K5_iff g

theorem integral_act (g : G) (f : E 5 → ℝ) :
    ∫ y, f (act g y) ∂Body.vol K5 = ∫ y, f y ∂Body.vol K5 := by
  have h := Neumann.integral_comp_chart (act g).toContinuousLinearEquiv 0 K5 f
  rw [preimage_K5] at h
  simp only [Neumann.chart_apply, zero_add] at h
  exact h

/-! ### The simplex -/

/-- The five vertices of the chamber other than the origin. -/
def vert : Fin 5 → Fin 5 → ℝ :=
  ![![1, 0, 0, 0, 0], ![1/2, 1/2, 0, 0, 0], ![1/3, 1/3, 1/3, 0, 0], ![1/3, 1/3, 1/3, 1/3, 1/3],
    ![1/5, 1/5, 1/5, 1/5, -1/5]]

/-- Barycentric coordinates of the chamber: `b ↦ ∑ bᵢ vᵢ`. -/
def bary : E 5 ≃L[ℝ] E 5 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun b => WithLp.toLp 2 fun k => ∑ i, b i * vert i k
    invFun := fun y => WithLp.toLp 2
      ![y 0 - y 1, 2 * (y 1 - y 2), 3 * (y 2 - y 3), 3 / 2 * (y 3 + y 4), 5 / 2 * (y 3 - y 4)]
    map_add' := fun x y => by ext k; simp [add_mul, sum_add_distrib]
    map_smul' := fun c x => by ext k; simp [mul_sum, mul_assoc]
    left_inv := fun b => by
      ext k; fin_cases k <;> simp [Fin.sum_univ_five, vert] <;> ring
    right_inv := fun y => by
      ext k; fin_cases k <;> simp [Fin.sum_univ_five, vert] <;> ring }

theorem bary_apply (b : E 5) (k : Fin 5) : bary b k = ∑ i, b i * vert i k := rfl

theorem bary_mem_F5 (b : E 5) : bary b ∈ F5 ↔ (∀ i, 0 ≤ b i) ∧ ∑ i, b i ≤ 1 := by
  simp only [F5, Cone5, mem_ofPred_eq, bary_apply, Fin.sum_univ_five, vert, abs_le, Fin.forall_fin_succ]
  simp
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

/-- **The chamber is the simplex with vertices `0` and `vert i`.** -/
theorem mem_F5_iff_simplex (y : E 5) :
    y ∈ F5 ↔ ∃ b : Fin 5 → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i ≤ 1 ∧ ∀ k, y k = ∑ i, b i * vert i k := by
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := bary.surjective y
    obtain ⟨h1, h2⟩ := (bary_mem_F5 b).1 h
    exact ⟨b, h1, h2, fun k => rfl⟩
  · rintro ⟨b, h1, h2, h3⟩
    have : y = bary (WithLp.toLp 2 b) := by ext k; exact h3 k
    rw [this, bary_mem_F5]
    exact ⟨h1, h2⟩

/-! ### Moments -/

theorem corner_volume : volume.real (corner 5) = 1 / 120 := by
  have h := integral_corner (n := 5) fun _ => 0
  simp only [pow_zero, prod_const_one, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  norm_num [Nat.factorial]

theorem corner_moment (i j : Fin 5) :
    ∫ b in corner 5, b i * b j = (if i = j then 2 else 1) / 5040 := by
  have h := integral_corner (n := 5) fun k => (if k = i then 1 else 0) + if k = j then 1 else 0
  have e (b : Fin 5 → ℝ) : ∏ k, b k ^ ((if k = i then 1 else 0) + if k = j then 1 else 0) =
      b i * b j := by
    simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [e] at h
  rw [h, sum_add_distrib]
  simp only [sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, prod_eq_single i]
    · norm_num [Nat.factorial]
    · intro k _ hk; simp [hk]
    · simp
  · rw [ite_eq_right hij, prod_eq_one]
    · norm_num [Nat.factorial]
    · intro k _
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · by_cases h2 : k = j
        · subst h2; simp [h1]
        · simp [h1, h2]

theorem integrable_corner (i j : Fin 5) : IntegrableOn (fun b : Fin 5 → ℝ => b i * b j) (corner 5) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [corner_moment]
  split_ifs <;> norm_num

/-- The mean square on the chamber. -/
theorem integral_norm_sq_F5 : ∫ y, ‖y‖ ^ 2 ∂Body.vol F5 = 50 / 189 := by
  have h := Neumann.integral_comp_chart bary 0 F5 fun y => ‖y‖ ^ 2
  simp only [Neumann.chart_apply, zero_add] at h
  change _ = ∫ y, ‖y‖ ^ 2 ∂Body.vol F5 at h
  have hp : Neumann.chart bary 0 ⁻¹' F5 = WithLp.ofLp ⁻¹' corner 5 := by
    ext b
    rw [Set.mem_preimage, Neumann.chart_apply, zero_add, bary_mem_F5]
    rfl
  have hmp := PiLp.volume_preserving_ofLp (Fin 5)
  have hme : MeasurableEmbedding (WithLp.ofLp : E 5 → Fin 5 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm.measurableEmbedding
  rw [← h, hp]
  change ∫ x, _ ∂Body.vol _ = _
  have hv : volume.real (WithLp.ofLp ⁻¹' corner 5 : Set (E 5)) = 1 / 120 := by
    rw [measureReal_def, hmp.measure_preimage_emb hme, ← measureReal_def, corner_volume]
  rw [integral_vol, hv]
  have h2 (b : E 5) : ‖bary b‖ ^ 2 =
      ∑ i, ∑ j, (∑ k, vert i k * vert j k) * (WithLp.ofLp b i * WithLp.ofLp b j) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, bary_apply]
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp only [h2]
  rw [hmp.setIntegral_preimage_emb hme fun b : Fin 5 → ℝ =>
    ∑ i, ∑ j, (∑ k, vert i k * vert j k) * (b i * b j)]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_corner i j).const_mul _]
  simp only [integral_finsetSum _ fun j _ => (integrable_corner _ j).const_mul _,
    integral_const_mul, corner_moment]
  simp [Fin.sum_univ_five, vert]
  norm_num

/-- **The mean square on the body** is `50/189`. -/
theorem integral_norm_sq : ∫ y, ‖y‖ ^ 2 ∂Body.vol K5 = 50 / 189 := by
  rw [integral_K5 ((by fun_prop : Continuous fun y : E 5 => ‖y‖ ^ 2).continuousOn.integrableOn_compact
    isCompact_K5)]
  simp only [LinearIsometryEquiv.norm_map, integral_norm_sq_F5, sum_const, card_univ, card_G,
    nsmul_eq_mul]
  norm_num

/-- Each coordinate has mean zero. -/
theorem integral_coord (i : Fin 5) : ∫ y, y i ∂Body.vol K5 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, j ≠ i := by revert i; decide
  let g : G := ⟨1, ⟨fun k => if k = i then -1 else if k = j then -1 else 1, by
    revert i j; decide⟩⟩
  have h := integral_act g fun y => y i
  have e (y : E 5) : act g y i = -y i := by simp [g, sg]
  simp only [e, integral_neg] at h
  linarith

theorem integrable_coord_sq (i : Fin 5) : Integrable (fun y : E 5 => y i ^ 2) (Body.vol K5) :=
  haveI := Body.isProbabilityMeasure_vol isCompact_K5 nonempty_interior
  (Body.memLp_of_continuousOn isCompact_K5 nonempty_interior
    (by fun_prop : Continuous fun y : E 5 => y i ^ 2).continuousOn 1).integrable le_rfl

/-- **Each coordinate has variance `10/189`.** -/
theorem integral_coord_sq (i : Fin 5) : ∫ y, y i ^ 2 ∂Body.vol K5 = 10 / 189 := by
  have h1 (j : Fin 5) : ∫ y, y j ^ 2 ∂Body.vol K5 = ∫ y, y i ^ 2 ∂Body.vol K5 := by
    have h := integral_act ⟨Equiv.swap i j, ⟨1, by simp⟩⟩ fun y => y i ^ 2
    simpa [sg] using h
  have h2 := integral_norm_sq
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h2
  rw [integral_finsetSum _ fun j _ => integrable_coord_sq j] at h2
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

end ReflectedFiber.DesignHeat
