import ReflectedFiber.Applications.Clocks.Fiber
import ReflectedFiber.Contracts
import Mathlib.Tactic.FinCases

/-!
# A missing wedge at the boundary: the fibers

`paper/arithmetic.tex`, "A missing wedge at the boundary". The variables are `(j, k, a, b, s)` with
`j + k = L - 1`, `a + b = h - 1` and `s = j - a + σ`. The paper takes the offset `σ = 0`. For
`σ = h - 1` the last coordinate imposes no condition, and the same matrix and moves give the full
rectangular strip `0 ≤ a < h`, `0 ≤ j < L`.

* `data`, `mem_fiber`, `state`, `exists_state`: the fibers in the free coordinates `(j, a)`.
* `reachable`: every fiber is connected.
* `card_wedge`: `M + h (h - 1) / 2 = h L` for `h ≤ L`. `card_strip`: `M = h L`.
* `width_wedge`: the width is `L - 1`.
* `Strips`, `Strips.family`, `Strips.limit`: families with `h = o(L)`; the limit body is a segment.
-/

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Dilation.Wedge

/-! ### The fibers -/

/-- The step along the strip. -/
def moveB : Fin 5 → ℤ := ![1, -1, 0, 0, 1]

/-- The step across the strip. -/
def moveU : Fin 5 → ℤ := ![0, 0, 1, -1, -1]

/-- The diagonal step. -/
def moveW : Fin 5 → ℤ := ![1, -1, 1, -1, 0]

/-- The matrix and the three moves. -/
def data : MoveData 3 5 where
  A := !![1, 1, 0, 0, 0; 0, 0, 1, 1, 0; -1, 0, 1, 0, 1]
  moves := {moveB, moveU, moveW}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- The right hand side for length `L`, width `h` and offset `σ`. -/
def rhs (L h σ : ℕ) : Fin 3 → ℤ := ![(L : ℤ) - 1, (h : ℤ) - 1, σ]

variable {L h σ : ℕ}

theorem mem_fiber {z : Fin 5 → ℤ} : z ∈ data.fiber (rhs L h σ) ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ 0 ≤ z 4) ∧
      z 0 + z 1 = L - 1 ∧ z 2 + z 3 = h - 1 ∧ z 4 = z 0 - z 2 + σ := by
  have : z ∈ data.fiber (rhs L h σ) ↔ (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ 0 ≤ z 4) ∧
      z 0 + z 1 = L - 1 ∧ z 2 + z 3 = h - 1 ∧ -z 0 + z 2 + z 4 = σ := by
    simp [MoveData.mem_fiber, data, rhs, funext_iff, dotProduct, Fin.sum_univ_five,
      Fin.forall_fin_succ]
  rw [this]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h3, by omega⟩

/-- The vector with the free coordinates `(j, a)`. -/
def vec (L h σ j a : ℕ) : Fin 5 → ℤ := ![j, L - 1 - j, a, h - 1 - a, j - a + σ]

theorem vec_mem {j a : ℕ} (hj : j < L) (ha : a < h) (haj : a ≤ j + σ) :
    vec L h σ j a ∈ data.fiber (rhs L h σ) := by
  rw [mem_fiber]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [vec] <;> omega

/-- The state with the free coordinates `(j, a)`. -/
def state {j a : ℕ} (hj : j < L) (ha : a < h) (haj : a ≤ j + σ) : data.fiber (rhs L h σ) :=
  ⟨_, vec_mem hj ha haj⟩

theorem exists_vec {z : Fin 5 → ℤ} (hz : z ∈ data.fiber (rhs L h σ)) :
    ∃ j a : ℕ, j < L ∧ a < h ∧ a ≤ j + σ ∧ z = vec L h σ j a := by
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, e1, e2, e3⟩ := mem_fiber.1 hz
  refine ⟨(z 0).toNat, (z 2).toNat, by omega, by omega, by omega, funext fun i => ?_⟩
  fin_cases i <;> simp [vec] <;> omega

theorem exists_state (z : data.fiber (rhs L h σ)) : ∃ (j a : ℕ) (hj : j < L) (ha : a < h)
    (haj : a ≤ j + σ), z = state hj ha haj := by
  obtain ⟨j, a, hj, ha, haj, e⟩ := exists_vec z.2
  exact ⟨j, a, hj, ha, haj, Subtype.ext e⟩

theorem finite_fiber : (data.fiber (rhs L h σ)).Finite :=
  (Set.finite_Icc (0 : Fin 5 → ℤ) fun _ => L + h + σ).subset fun z hz => by
    obtain ⟨⟨h0, h1, h2, h3, h4⟩, e1, e2, e3⟩ := mem_fiber.1 hz
    refine ⟨hz.1, fun i => ?_⟩
    fin_cases i <;> simp <;> omega

/-! ### Connectivity -/

theorem reach_bottom {j : ℕ} (hj : j < L) (a : ℕ) (ha : a < h) (haj : a ≤ j + σ) :
    (data.fiberGraph (rhs L h σ)).Reachable
      (state hj (Nat.zero_lt_of_lt ha) (Nat.zero_le _)) (state hj ha haj) := by
  induction a with
  | zero => exact .refl _
  | succ a ih =>
    refine (ih (by omega) (by omega)).trans (SimpleGraph.Adj.reachable (.inl ?_))
    have e : (state hj ha haj).1 - (state hj (by omega : a < h) (by omega : a ≤ j + σ)).1 = moveU := by
      funext i
      fin_cases i <;> simp [state, vec, moveU]
    rw [e]
    simp [data]

theorem reach_zero (hh : 0 < h) (j : ℕ) (hj : j < L) :
    (data.fiberGraph (rhs L h σ)).Reachable (state (Nat.zero_lt_of_lt hj) hh (Nat.zero_le _))
      (state hj hh (Nat.zero_le _)) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (.inl ?_))
    have e : (state hj hh (Nat.zero_le (j + 1 + σ))).1 -
        (state (by omega : j < L) hh (Nat.zero_le (j + σ))).1 = moveB := by
      funext i
      fin_cases i <;> simp [state, vec, moveB]
    rw [e]
    simp [data]

/-- Every point moves down to the bottom row and then along it. -/
theorem reachable (hh : 0 < h) : (data.fiberGraph (rhs L h σ)).Preconnected := by
  intro x y
  obtain ⟨j, a, hj, ha, haj, rfl⟩ := exists_state x
  obtain ⟨j', a', hj', ha', haj', rfl⟩ := exists_state y
  exact ((reach_zero hh j hj).trans (reach_bottom hj a ha haj)).symm.trans
    ((reach_zero hh j' hj').trans (reach_bottom hj' a' ha' haj'))

/-- One fiber as a `SingleFiber`. -/
def fiber (hL : 0 < L) (hh : 0 < h) (σ : ℕ) : SingleFiber data :=
  ⟨rhs L h σ, finite_fiber, ⟨_, vec_mem hL hh (Nat.zero_le _)⟩, reachable hh⟩

/-! ### Counting -/

theorem card_eq_ncard {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) :
    S.card = (D.fiber S.rhs).ncard := by
  rw [SingleFiber.card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

/-- The number of states, row by row. -/
theorem card_eq_sum : (data.fiber (rhs L h σ)).ncard = ∑ a ∈ Finset.range h, (L - (a - σ)) := by
  classical
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range h).sigma fun a => Finset.Ico (a - σ) L
  have hinj : Function.Injective fun p : Σ _ : ℕ, ℕ => vec L h σ p.2 p.1 := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ e
    have e0 := congrFun e 0
    have e2 := congrFun e 2
    simp only [vec, Matrix.cons_val] at e0 e2
    obtain rfl : j = j' := by exact_mod_cast e0
    obtain rfl : a = a' := by exact_mod_cast e2
    rfl
  have hT : data.fiber (rhs L h σ) = T.image fun p => vec L h σ p.2 p.1 := by
    ext z
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro hz
      obtain ⟨j, a, hj, ha, haj, rfl⟩ := exists_vec hz
      exact ⟨⟨a, j⟩, ⟨ha, by dsimp only; omega, hj⟩, rfl⟩
    · rintro ⟨⟨a, j⟩, ⟨ha, haj, hj⟩, rfl⟩
      exact vec_mem hj ha (by dsimp only at haj ⊢; omega)
  rw [hT, ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  exact Finset.sum_congr rfl fun a _ => Nat.card_Ico _ _

/-- **The wedge** has `h (h - 1) / 2` states fewer than the strip: `M = h L - h (h - 1) / 2`. -/
theorem card_wedge (hhL : h ≤ L) :
    (data.fiber (rhs L h 0)).ncard + h * (h - 1) / 2 = h * L := by
  rw [card_eq_sum, ← Finset.sum_range_id, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun a ha => show L - (a - 0) + a = L by
      have := Finset.mem_range.1 ha; omega]
  simp

/-- **The strip** `σ = h - 1` has `h L` states. -/
theorem card_strip : (data.fiber (rhs L h (h - 1))).ncard = h * L := by
  rw [card_eq_sum, Finset.sum_congr rfl fun a ha => show L - (a - (h - 1)) = L by
      have := Finset.mem_range.1 ha; omega]
  simp

/-- The column of the corner `j = 0` of the wedge contains a single state. -/
theorem corner_unique {z : Fin 5 → ℤ} (hz : z ∈ data.fiber (rhs L h 0)) (h0 : z 0 = 0) :
    z = vec L h 0 0 0 := by
  obtain ⟨j, a, hj, ha, haj, rfl⟩ := exists_vec hz
  have : j = 0 := by simpa [vec] using h0
  subst this
  obtain rfl : a = 0 := by omega
  rfl

/-- **The width of the wedge** is `L - 1`. -/
theorem width_wedge (hL : 0 < L) (hh : 0 < h) : (fiber hL hh 0).width = L - 1 := by
  refine le_antisymm (Finset.sup_le fun x _ => Finset.sup_le fun y _ =>
    Geometry.supAbs_le_iff.2 fun i => ?_) ?_
  · obtain ⟨⟨h0, h1, h2, h3, h4⟩, e1, e2, e3⟩ := mem_fiber.1 x.2
    obtain ⟨⟨h0', h1', h2', h3', h4'⟩, e1', e2', e3'⟩ := mem_fiber.1 y.2
    rw [Pi.sub_apply, abs_le]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · have h1 := SingleFiber.supAbs_le_width (S := fiber hL hh 0)
      (state (by omega : L - 1 < L) hh (Nat.zero_le _)) (state hL hh (Nat.zero_le _))
    have h2 := Geometry.abs_le_supAbs ((state (σ := 0) (by omega : L - 1 < L) hh (Nat.zero_le _)).1 -
      (state (σ := 0) hL hh (Nat.zero_le _)).1) 0
    have h3 : ((state (σ := 0) (by omega : L - 1 < L) hh (Nat.zero_le _)).1 -
      (state (σ := 0) hL hh (Nat.zero_le _)).1) 0 = ((L - 1 : ℕ) : ℤ) := by simp [state, vec]
    rw [h3] at h2
    have h4 := (le_abs_self _).trans h2
    omega

/-! ### Families of thin strips -/

/-- Lengths `L k → ∞`, widths `h k = o(L k)` and offsets `σ k < h k`. The offset `0` is the wedge
and `h k - 1` is the rectangular strip. The widths may be bounded or not. -/
structure Strips where
  len : ℕ → ℕ
  wid : ℕ → ℕ
  off : ℕ → ℕ
  len_pos : ∀ k, 0 < len k
  wid_pos : ∀ k, 0 < wid k
  off_lt : ∀ k, off k < wid k
  tendsto_len : Tendsto len atTop atTop
  thin : Tendsto (fun k => (wid k : ℝ) / len k) atTop (𝓝 0)

variable (G : Strips)

/-- The fibers of a sequence of strips, with scale `L k`. -/
def Strips.family : FiberFamily data where
  scale := G.len
  scale_pos := G.len_pos
  tendsto_scale := G.tendsto_len
  rhs k := rhs (G.len k) (G.wid k) (G.off k)
  finite _ := finite_fiber
  nonempty k := ⟨_, vec_mem (G.len_pos k) (G.wid_pos k) (Nat.zero_le _)⟩
  preconnected k := reachable (G.wid_pos k)

theorem Strips.eventually_le : ∀ᶠ k in atTop, G.wid k ≤ G.len k := by
  filter_upwards [G.thin.eventually_lt_const one_pos] with k hk
  have hL : (0 : ℝ) < G.len k := Nat.cast_pos.2 (G.len_pos k)
  rw [div_lt_one hL] at hk
  exact_mod_cast hk.le

/-- States are close to the bottom row. -/
theorem dist_le (x y : ℝ) (a : ℝ) {r : ℝ} (hxy : |x - y| ≤ r) (h0 : 0 ≤ a) (ha : a ≤ r) :
    dist (x • toE moveB + a • toE moveU) (y • toE moveB) ≤ 3 * r := by
  have hr : 0 ≤ r := h0.trans ha
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  obtain ⟨h1, h2⟩ := abs_le.1 hxy
  simp only [moveB, moveU, Fin.sum_univ_five, Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply,
    toE_apply, smul_eq_mul, Matrix.cons_val]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ r + (x - y)), mul_nonneg h0 (sub_nonneg.2 ha),
    sq_nonneg (x - y + a)]

theorem scaled_state {k j a : ℕ} (hj : j < G.len k) (ha : a < G.wid k) (haj : a ≤ j + G.off k) :
    (G.len k : ℝ)⁻¹ • (toE (state hj ha haj).1 -
      toE (vec (G.len k) (G.wid k) (G.off k) 0 0)) =
      ((j : ℝ) / G.len k) • toE moveB + ((a : ℝ) / G.len k) • toE moveU := by
  ext i
  fin_cases i <;> simp [state, vec, moveB, moveU] <;> ring

/-- **The limit body** is the segment from `0` to `moveB`. Its length does not depend on the widths
or on the missing corner, since the bottom row is always present. -/
def Strips.limit : ScalingLimit G.family where
  base k := ⟨_, vec_mem (G.len_pos k) (G.wid_pos k) (Nat.zero_le _)⟩
  K := (fun x : ℝ => x • toE moveB) '' Icc 0 1
  isCompact := isCompact_Icc.image (by fun_prop)
  nontrivial := by
    refine ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), _,
      mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), fun h => ?_⟩
    simpa [moveB] using congrArg (fun x : E 5 => x 0) h
  tendsto_hausdorffEDist := by
    let r (k : ℕ) : ℝ := (G.wid k : ℝ) / G.len k
    have hl : Tendsto (fun k => ENNReal.ofReal (3 * r k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (G.thin.const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) fun k => ?_
    have hL : (0 : ℝ) < G.len k := Nat.cast_pos.2 (G.len_pos k)
    have hw : (1 : ℝ) ≤ G.wid k := by exact_mod_cast G.wid_pos k
    have hr1 : 1 / (G.len k : ℝ) ≤ r k := div_le_div_of_nonneg_right hw hL.le
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨j, a, hj, ha, haj, rfl⟩ := exists_state z
      refine ⟨_, mem_image_of_mem _ (x := (j : ℝ) / G.len k)
        ⟨by positivity, (div_le_one hL).2 (by exact_mod_cast hj.le)⟩, ?_⟩
      refine (congrArg (edist · _) (scaled_state G hj ha haj)).trans_le ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal (dist_le _ _ _ ?_ (by positivity) ?_)
      · rw [sub_self, abs_zero]; positivity
      · exact div_le_div_of_nonneg_right (by exact_mod_cast ha.le) hL.le
    · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      obtain ⟨j, hj, hjx⟩ : ∃ j < G.len k, |(j : ℝ) - x * G.len k| ≤ 1 := by
        have h1 := Nat.floor_le (mul_nonneg hx0 hL.le)
        have h2 := Nat.lt_floor_add_one (x * G.len k)
        rcases lt_or_ge ⌊x * G.len k⌋₊ (G.len k) with h | h
        · exact ⟨_, h, abs_le.2 ⟨by linarith, by linarith⟩⟩
        · refine ⟨G.len k - 1, Nat.sub_lt (G.len_pos k) one_pos, ?_⟩
          have h3 : (G.len k : ℝ) ≤ x * G.len k := (Nat.cast_le.2 h).trans h1
          have h4 : x * G.len k ≤ G.len k := mul_le_of_le_one_left hL.le hx1
          rw [Nat.cast_sub (show 1 ≤ G.len k from G.len_pos k), abs_le]
          push_cast
          constructor <;> linarith
      refine ⟨_, ⟨state hj (G.wid_pos k) (Nat.zero_le _), rfl⟩, ?_⟩
      refine (congrArg (edist _ ·) (scaled_state G hj (G.wid_pos k) (Nat.zero_le _))).trans_le ?_
      rw [edist_comm, edist_dist]
      refine ENNReal.ofReal_le_ofReal (dist_le _ _ _ ?_ (by positivity) (by
        rw [Nat.cast_zero, zero_div]; positivity))
      refine le_trans ?_ hr1
      rw [show (j : ℝ) / G.len k - x = ((j : ℝ) - x * G.len k) / G.len k by field_simp, abs_div,
        abs_of_pos hL]
      exact div_le_div_of_nonneg_right hjx hL.le

theorem Strips.moveB_mem : toE moveB ∈ G.limit.V :=
  G.limit.K_subset_V ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩

/-- `V` is the line spanned by `moveB`. -/
theorem Strips.exists_smul (v : G.limit.V) : ∃ s : ℝ, s • (⟨_, G.moveB_mem⟩ : G.limit.V) = v := by
  have h : G.limit.V ≤ Submodule.span ℝ {toE moveB} := Submodule.span_le.2 (by
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (h v.2)
  exact ⟨s, Subtype.ext hs⟩

end ReflectedFiber.Dilation.Wedge
