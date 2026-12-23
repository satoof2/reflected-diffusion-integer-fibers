import ReflectedFiber.Applications.RawWeights
import FiberMix.Main

/-!
# Choosing a legal neighbor

`paper/interval.tex`, "Choosing a legal neighbor", for an arbitrary fiber with at least two states.

* Lost hypothesis: infeasible proposals count as steps. `neighbor` proposes a uniform feasible
  neighbor instead, `lazyNeighbor` adds holding probability `1 / 2`.
* Failing conclusion: the uniform law is stationary. The stationary law is `degreeLaw`, proportional
  to the degree (`neighbor_detailed_balance`), and the uniform law is stationary only if all degrees
  agree (`uniform_neighbor_iff`). The distance to the uniform law never falls below the distance of
  the two laws (`le_worstTV_of_stationary`).
* Repair: `corrected` accepts with probability `min (1, d x / d y)`. It has the uniform law and
  satisfies the same two-sided estimates (`corrected_order`), with other constants.
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open SingleFiber
open FiberMix (Between Kernel Spectral.z)
open ReflectedFiber.Gaussian (fmMoves)

variable {m n : ℕ} {D : MoveData m n} (S : SingleFiber D)

/-- The number of feasible signed moves, as a real number. -/
def deg (x : S.State) : ℝ := Walk.degree x

variable {S} in
theorem deg_le (x : S.State) : deg S x ≤ 2 * D.s := by
  unfold deg
  exact_mod_cast Walk.degree_le x

open Classical in
variable {S} in
theorem deg_eq_sum (x : S.State) : deg S x = ∑ y, if S.graph.Adj x y then (1 : ℝ) else 0 := by
  rw [deg, Walk.degree_eq_card_adj, sum_boole]

variable {S} in
theorem one_le_deg (h : 1 < S.card) (x : S.State) : 1 ≤ deg S x := by
  classical
  have := S.one_lt_card_iff.1 h
  obtain ⟨y, hy⟩ := S.connected.preconnected.exists_adj_of_nontrivial x
  have : 0 < Walk.degree x := by
    rw [Walk.degree_eq_card_adj]
    exact card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  unfold deg
  exact_mod_cast this

/-! ### The walk on feasible neighbors -/

open Classical in
/-- Propose a feasible neighbor, uniformly. -/
def neighbor : Matrix S.State S.State ℝ := fun x y => if S.graph.Adj x y then (deg S x)⁻¹ else 0

/-- The same with holding probability `1 / 2`. -/
def lazyNeighbor : Matrix S.State S.State ℝ := (1 / 2 : ℝ) • (1 + neighbor S)

/-- The law proportional to the degree. -/
def degreeLaw (x : S.State) : ℝ := deg S x / ∑ y, deg S y

variable {S}

theorem sum_neighbor (h : 1 < S.card) (x : S.State) : ∑ y, neighbor S x y = 1 := by
  classical
  have h1 := one_le_deg h x
  have e (y : S.State) : neighbor S x y =
      (deg S x)⁻¹ * if S.graph.Adj x y then (1 : ℝ) else 0 := by
    unfold neighbor
    split_ifs <;> simp
  rw [sum_congr rfl fun y _ => e y, ← mul_sum, ← deg_eq_sum]
  exact inv_mul_cancel₀ (by linarith)

theorem sum_deg_pos (h : 1 < S.card) : 0 < ∑ y, deg S y :=
  sum_pos (fun y _ => zero_lt_one.trans_le (one_le_deg h y)) univ_nonempty

/-- `d x q(x, y) = 1` on every oriented edge, hence detailed balance for the degree. -/
theorem neighbor_detailed_balance (h : 1 < S.card) (x y : S.State) :
    degreeLaw S x * neighbor S x y = degreeLaw S y * neighbor S y x := by
  classical
  have hx := one_le_deg h x
  have hy := one_le_deg h y
  unfold degreeLaw neighbor
  simp only [S.graph.adj_comm y x]
  split_ifs
  · field_simp
  · simp

theorem sum_degreeLaw (h : 1 < S.card) : ∑ x, degreeLaw S x = 1 := by
  simp only [degreeLaw, ← sum_div]
  exact div_self (sum_deg_pos h).ne'

theorem degreeLaw_nonneg (h : 1 < S.card) (x : S.State) : 0 ≤ degreeLaw S x :=
  div_nonneg (zero_le_one.trans (one_le_deg h x)) (sum_deg_pos h).le

theorem vecMul_lazyNeighbor_iff {μ : S.State → ℝ} :
    μ ᵥ* lazyNeighbor S = μ ↔ μ ᵥ* neighbor S = μ := by
  rw [lazyNeighbor, vecMul_smul, vecMul_add, vecMul_one]
  constructor <;> intro e <;> ext w <;> have h2 := congrFun e w <;>
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h2 ⊢ <;> linarith

/-- The degree law is stationary. -/
theorem degreeLaw_vecMul (h : 1 < S.card) : degreeLaw S ᵥ* neighbor S = degreeLaw S := by
  ext y
  simp only [vecMul, dotProduct]
  rw [sum_congr rfl fun x _ => neighbor_detailed_balance h x y, ← mul_sum, sum_neighbor h, mul_one]

/-- The uniform law is stationary if and only if the graph is regular. -/
theorem uniform_neighbor_iff (h : 1 < S.card) :
    (fun _ => (S.card : ℝ)⁻¹) ᵥ* neighbor S = (fun _ => (S.card : ℝ)⁻¹) ↔
      ∀ x y : S.State, deg S x = deg S y := by
  classical
  have hM : (S.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 S.card_pos.ne')
  have hd (x : S.State) := zero_lt_one.trans_le (one_le_deg h x)
  constructor
  · intro e
    -- the reciprocal degree is harmonic
    have h1 (y : S.State) : ∑ x, neighbor S x y = 1 := by
      have := congrFun e y
      simp only [vecMul, dotProduct, ← mul_sum] at this
      exact mul_left_cancel₀ hM (this.trans (mul_one _).symm)
    obtain ⟨o, ho⟩ := Finite.exists_min fun x => deg S x
    have hstep (y : S.State) (hy : deg S y = deg S o) (x : S.State) (hxy : S.graph.Adj y x) :
        deg S x = deg S o := by
      have h2 : ∑ x, ((if S.graph.Adj y x then (deg S o)⁻¹ else 0) - neighbor S x y) = 0 := by
        rw [sum_sub_distrib, h1, sub_eq_zero]
        have := sum_neighbor h y
        simpa only [neighbor, hy] using this
      have h3 (x : S.State) :
          0 ≤ (if S.graph.Adj y x then (deg S o)⁻¹ else 0) - neighbor S x y := by
        unfold neighbor
        simp only [S.graph.adj_comm x y]
        split_ifs
        · exact sub_nonneg.2 (inv_anti₀ (hd o) (ho x))
        · simp
      have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => h3 x).1 h2 x (mem_univ x)
      rw [neighbor, ite_eq_left hxy, ite_eq_left hxy.symm, sub_eq_zero] at h4
      exact (inv_injective h4).symm
    have hall (x : S.State) : deg S x = deg S o := by
      obtain ⟨p⟩ := S.preconnected x o
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact hstep _ (ih ho hstep) _ hadj.symm
    exact fun x y => (hall x).trans (hall y).symm
  · intro e
    have hu (x : S.State) : (S.card : ℝ)⁻¹ = degreeLaw S x := by
      rw [degreeLaw, sum_congr rfl fun y _ => e y x, sum_const, card_univ, nsmul_eq_mul,
        div_mul_cancel_right₀ (hd x).ne']
      rfl
    rw [show (fun _ : S.State => (S.card : ℝ)⁻¹) = degreeLaw S from funext hu]
    exact degreeLaw_vecMul h

/-- A walk with stationary law `μ` does not approach the uniform law: at every time the worst
distance is at least the distance of the two laws. -/
theorem le_worstTV_of_stationary {Q : Matrix S.State S.State ℝ} {μ : S.State → ℝ}
    (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (hμ : μ ᵥ* Q = μ) (t : ℕ) :
    1 / 2 * ∑ y, |μ y - (S.card : ℝ)⁻¹| ≤ S.worstTV Q t := by
  have ht : μ ᵥ* Q ^ t = μ := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, hμ]
  have e (y : S.State) : μ y - (S.card : ℝ)⁻¹ = ∑ x, μ x * ((Q ^ t) x y - (S.card : ℝ)⁻¹) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    congr 1
    exact (congrFun ht y).symm
  calc 1 / 2 * ∑ y, |μ y - (S.card : ℝ)⁻¹|
      ≤ 1 / 2 * ∑ y, ∑ x, μ x * |(Q ^ t) x y - (S.card : ℝ)⁻¹| := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by norm_num)
        rw [e]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (h0 x)]
    _ = ∑ x, μ x * S.tv Q t x := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, tv]
        ring
    _ ≤ ∑ x, μ x * S.worstTV Q t :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (tv_le_worstTV t x) (h0 x)
    _ = S.worstTV Q t := by rw [← sum_mul, h1, one_mul]

/-- The feasible-neighbor walk stays away from the uniform law on every irregular fiber. -/
theorem neighbor_bias (h : 1 < S.card) (t : ℕ) :
    1 / 2 * ∑ y, |degreeLaw S y - (S.card : ℝ)⁻¹| ≤ S.worstTV (lazyNeighbor S) t :=
  le_worstTV_of_stationary (degreeLaw_nonneg h) (sum_degreeLaw h)
    (vecMul_lazyNeighbor_iff.2 (degreeLaw_vecMul h)) t

/-! ### The correction -/

variable (S) in
open Classical in
/-- The off-diagonal weights `1 / (2 max (d x, d y))`. -/
def correctedOff (x y : S.State) : ℝ :=
  if S.graph.Adj x y then 1 / (2 * max (deg S x) (deg S y)) else 0

theorem correctedOff_nonneg (h : 1 < S.card) (x y : S.State) : 0 ≤ correctedOff S x y := by
  have := one_le_deg h x
  unfold correctedOff
  split_ifs
  · exact div_nonneg zero_le_one (by linarith [le_max_left (deg S x) (deg S y)])
  · exact le_rfl

theorem correctedOff_comm (x y : S.State) : correctedOff S x y = correctedOff S y x := by
  classical
  exact if_congr (S.graph.adj_comm x y) (by rw [max_comm]) rfl

theorem correctedOff_self (x : S.State) : correctedOff S x x = 0 :=
  ite_eq_right (S.graph.irrefl (v := x))

/-- Half holding, a uniform feasible neighbor, acceptance with probability `min (1, d x / d y)`. -/
theorem correctedOff_eq (h : 1 < S.card) (x y : S.State) :
    correctedOff S x y = 1 / 2 * (neighbor S x y * min 1 (deg S x / deg S y)) := by
  have hx := one_le_deg h x
  have hy := one_le_deg h y
  unfold correctedOff neighbor
  split_ifs
  · rcases le_total (deg S x) (deg S y) with hle | hle
    · rw [max_eq_right hle, min_eq_right ((div_le_one (by linarith)).2 hle)]
      field_simp
    · rw [max_eq_left hle, min_eq_left ((one_le_div (by linarith)).2 hle)]
      field_simp
  · simp

theorem sum_correctedOff_le (h : 1 < S.card) (x : S.State) :
    ∑ y, correctedOff S x y ≤ 1 / 2 := by
  have hx := one_le_deg h x
  calc ∑ y, correctedOff S x y ≤ ∑ y, 1 / 2 * neighbor S x y := by
        refine sum_le_sum fun y _ => ?_
        rw [correctedOff_eq h]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ?_ (min_le_left _ _)) (by norm_num)
        unfold neighbor
        split_ifs
        · exact inv_nonneg.2 (by linarith)
        · exact le_rfl
    _ = 1 / 2 := by rw [← mul_sum, sum_neighbor h, mul_one]

/-- The corrected feasible-neighbor walk. -/
def corrected (h : 1 < S.card) : Kernel S.State where
  mat x y := if x = y then 1 - ∑ z, correctedOff S x z else correctedOff S x y
  nonneg x y := by
    split_ifs
    · linarith [sum_correctedOff_le h x]
    · exact correctedOff_nonneg h x y
  row_sum x := by
    have e (y : S.State) : (if x = y then 1 - ∑ z, correctedOff S x z else correctedOff S x y) =
        (if x = y then 1 - ∑ z, correctedOff S x z else 0) + correctedOff S x y := by
      split_ifs with hxy
      · subst hxy; rw [correctedOff_self, add_zero]
      · rw [zero_add]
    rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ x)]
    ring
  symm x y := by
    by_cases hxy : x = y
    · rw [hxy]
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), correctedOff_comm]

theorem corrected_of_ne (h : 1 < S.card) {x y : S.State} (hxy : x ≠ y) :
    corrected h x y = correctedOff S x y := ite_eq_right hxy

theorem corrected_self (h : 1 < S.card) (x : S.State) :
    corrected h x x = 1 - ∑ z, correctedOff S x z := ite_eq_left rfl

/-- The displayed weights `1 / (2 max (d x, d y))` on edges. -/
theorem corrected_of_adj (h : 1 < S.card) {x y : S.State} (hxy : S.graph.Adj x y) :
    corrected h x y = 1 / (2 * max (deg S x) (deg S y)) :=
  (corrected_of_ne h hxy.ne).trans (ite_eq_left hxy)

theorem corrected_of_not_adj (h : 1 < S.card) {x y : S.State} (hne : x ≠ y)
    (hxy : ¬ S.graph.Adj x y) : corrected h x y = 0 :=
  (corrected_of_ne h hne).trans (ite_eq_right hxy)

/-- On edges the weights are between `1 / (4 s)` and `1 / 2`. -/
theorem corrected_mem (h : 1 < S.card) {x y : S.State} (hxy : S.graph.Adj x y) :
    1 / (4 * (D.s : ℝ)) ≤ corrected h x y ∧ corrected h x y ≤ 1 / 2 := by
  have hx := one_le_deg h x
  have hm := max_le (deg_le x) (deg_le y)
  have hm1 := hx.trans (le_max_left _ (deg S y))
  rw [corrected_of_adj h hxy]
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le two_pos (by linarith)

/-- The uniform law is stationary for the corrected walk. -/
theorem uniform_vecMul_corrected (h : 1 < S.card) :
    (fun _ => (S.card : ℝ)⁻¹) ᵥ* (corrected h).mat = fun _ => (S.card : ℝ)⁻¹ := by
  ext y
  simp only [vecMul, dotProduct, ← mul_sum]
  exact (congrArg _ ((corrected h).col_sum y)).trans (mul_one _)

/-! ### Comparison of energies -/

/-- The two energies on any set of states are comparable, with constants `1` and `2 s`. -/
theorem energy_corrected (h : 1 < S.card) (T : Finset S.State) (f : S.State → ℝ) :
    FiberMix.E S.kernelP T f ≤ FiberMix.E (corrected h) T f ∧
      FiberMix.E (corrected h) T f ≤ 2 * D.s * FiberMix.E S.kernelP T f := by
  have hs := Walk.s_cast_pos D
  have key (x y : S.State) : S.P x y * (f x - f y) ^ 2 ≤ corrected h x y * (f x - f y) ^ 2 ∧
      corrected h x y * (f x - f y) ^ 2 ≤ 2 * D.s * (S.P x y * (f x - f y) ^ 2) := by
    by_cases hne : x = y
    · subst hne; simp
    by_cases hxy : S.graph.Adj x y
    · have hP : S.P x y = 1 / (4 * (D.s : ℝ)) := MoveData.P_of_adj hxy
      obtain ⟨h1, h2⟩ := corrected_mem h hxy
      refine ⟨hP ▸ mul_le_mul_of_nonneg_right h1 (sq_nonneg _), ?_⟩
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (h2.trans_eq ?_) (sq_nonneg _)
      rw [hP]
      field_simp
      norm_num
    · have hP : S.P x y = 0 := MoveData.P_of_not_adj hne hxy
      rw [hP, corrected_of_not_adj h hne hxy]
      simp
  unfold FiberMix.E
  constructor
  · exact div_le_div_of_nonneg_right
      (sum_le_sum fun x _ => sum_le_sum fun y _ => (key x y).1) zero_le_two
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun y _ => (key x y).2

/-- The spectrum of the corrected walk is nonnegative: it is half-lazy. -/
theorem corrected_nonneg_spectrum (h : 1 < S.card) (i) : 0 ≤ Spectral.z (corrected h) i := by
  let K : Kernel S.State :=
    { mat := fun x y => 2 * corrected h x y - if x = y then 1 else 0
      nonneg := fun x y => by
        split_ifs with hxy
        · subst hxy
          rw [corrected_self]
          linarith [sum_correctedOff_le h x]
        · linarith [(corrected h).nonneg x y]
      row_sum := fun x => by
        rw [sum_sub_distrib, ← mul_sum, (corrected h).row_sum x, sum_ite_eq,
          ite_eq_left (mem_univ x)]
        norm_num
      symm := fun x y => by simp only [(corrected h).symm x y, eq_comm] }
  have := S.one_lt_card_iff.1 h
  refine (FiberMix.lazy_spectrum K (corrected h) fun f x => ?_).1 i
  have e : (K.mat *ᵥ f) x = 2 * ((corrected h).mat *ᵥ f) x - f x := by
    simp only [mulVec, dotProduct, K, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, mul_sum, mul_assoc]
  rw [e]
  ring

/-- **The corrected feasible-neighbor walk has the same order.** The constants depend on the matrix
and the fixed list only. The absolute gap, `mix (1 / 4)` and, for large widths, `mix ε` satisfy the
estimates of `th:main`. -/
theorem corrected_order (D : MoveData m n) : ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
    ∀ (S : SingleFiber D) (h : 1 < S.card), RawWeights.Estimates S (corrected h) c C d₀ := by
  obtain ⟨_, _, CP, _, _, hCP, hgeo⟩ := FiberMix.geometry D.A (fmMoves D)
  obtain ⟨CU, hCU, hup⟩ := FiberMix.gapUpper_P D.A (fmMoves D)
  have hs := Walk.s_cast_pos D
  have hL : (0 : ℝ) < FiberMix.L (fmMoves D) := by
    exact_mod_cast (FiberMix.one_le_L (fmMoves D) : 0 < _)
  have hCU0 : (0 : ℝ) < CU := by exact_mod_cast hCU
  set G : ℝ := 2 * D.s * (2 * (FiberMix.L (fmMoves D) : ℝ) ^ 2 * (CU : ℝ) ^ 4)
  have hG : 0 < G := by positivity
  obtain ⟨c, C, d₀, _, _, _, hc, hC, hd, _, _, _, H⟩ :=
    FiberMix.main_of_localPI D.A (fmMoves D) (CP := CP) hG
  refine ⟨c, C, d₀, hc, hC, hd, fun S h => ?_⟩
  have := S.one_lt_card_iff.1 h
  have hPI : FiberMix.LocalPIKernel (fmMoves D) (S.slice h) (corrected h) CP := by
    intro r f hr _ x
    have h1 := ((hgeo (S.slice h)).2 x r (zero_lt_one.trans_le hr)).2 f
    rw [kernelP_slice] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (energy_corrected h _ f).1
      (mul_nonneg (zero_le_one.trans hCP) (sq_nonneg r)))
  have hgap : FiberMix.gap (corrected h) * (S.width : ℝ) ^ 2 ≤ G := by
    -- compare the Rayleigh quotients at the minimizer for `P`
    obtain ⟨f, -, hv, he, -⟩ := FiberMix.gap_attained S.kernelP
    have h1 := FiberMix.rayleigh (corrected h) f
    rw [hv, mul_one] at h1
    have h2 := h1.trans (energy_corrected h univ f).2
    rw [he] at h2
    have h3 := hup (S.slice h)
    rw [kernelP_slice, width_slice] at h3
    calc _ ≤ 2 * D.s * FiberMix.gap S.kernelP * (S.width : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = 2 * D.s * (FiberMix.gap S.kernelP * (S.width : ℝ) ^ 2) := by ring
      _ ≤ G := mul_le_mul_of_nonneg_left h3 (by positivity)
  obtain ⟨hB, -, hT, -⟩ := H (S.slice h) (corrected h) (corrected_nonneg_spectrum h) hPI hgap
  have hgg := FiberMix.gap_eq_absGap_of_nonneg (corrected h) (corrected_nonneg_spectrum h)
  have time (ε Y : ℝ) (h' : FiberMix.Time (corrected h) ε c C Y) :
      Between c C (S.mixTime (corrected h).mat ε : ℝ) Y := by
    obtain ⟨t, hit, bound⟩ := h'
    rw [((hit_iff (S := S) (corrected h)).1 hit).2]
    exact bound
  refine ⟨⟨_, Clocks.isGreatest_rho (corrected h), ?_⟩, time _ _ hT.1,
    fun hw ε hp hq => time _ _ (hT.2 hw ε hp hq)⟩
  change Between c C (FiberMix.absGap (corrected h)) _
  rw [← hgg]
  exact hB

end ReflectedFiber.Assumptions
