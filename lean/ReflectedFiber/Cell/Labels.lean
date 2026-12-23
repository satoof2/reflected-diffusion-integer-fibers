module

public import ReflectedFiber.Cell.Abstract
public import ReflectedFiber.Columns
public import ReflectedFiber.Contracts
public import ReflectedFiber.Geometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-!
# The labels of a fiber form a label system

The hypotheses of `Cell.LabelSystem` for the transverse labels of `ReflectedFiber.Columns`:

* `card_le_of_close`: a label is determined by its coordinates in `I`, so a bounded region contains
  a bounded number of labels.
* `walk_sq_le`, `eventually_local_energy`: increments along a fixed displacement are controlled by
  increments along the moves, by local replacement in a complete column.
* `tendsto_slab`: if the maximum of a coordinate diverges, only a vanishing fraction of the labels
  has a bounded value of it. This replaces the comparison of volumes in "A common set of
  translations" of `paper/cells.tex`. The labels are moved towards a maximizer by conformal rounding,
  and every such map has bounded multiplicity.
* `labelSystem`: the conclusion.
-/

@[expose] public section

open Filter Finset Topology
open ReflectedFiber.Columns ReflectedFiber.Geometry

namespace ReflectedFiber.Cell

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F} (c : Chart S)

/-- The value of the coordinate `i ∈ I` on the states with label `a`. -/
def slack (k : ℕ) (a : Fin c.e → ℤ) (i : Fin n) : ℤ := (S.base k).1 i + comb c.U a i

theorem slack_lab {k : ℕ} (z : F.State k) {i : Fin n} (hi : i ∈ tight S) :
    slack c k (c.lab k z) i = z.1 i := by
  have h := congrFun (c.point_col_lab k z) i
  rw [Chart.point, Pi.add_apply, Pi.add_apply, (c.comb_B_mem_intW (c.col k z)).2 i hi,
    add_zero] at h
  exact h

theorem slack_add (k : ℕ) (a δ : Fin c.e → ℤ) (i : Fin n) :
    slack c k (a + δ) i = slack c k a i + comb c.U δ i := by
  rw [slack, comb_add, Pi.add_apply, ← add_assoc, slack]

theorem slack_nonneg {k : ℕ} {a : Fin c.e → ℤ} (ha : a ∈ c.labels k) {i : Fin n}
    (hi : i ∈ tight S) : 0 ≤ slack c k a i := c.tight_nonneg ha i hi

theorem mulVec_comb_U (a : Fin c.e → ℤ) : D.A.mulVec (comb c.U a) = 0 := by
  rw [comb, Matrix.mulVec_sum]
  exact sum_eq_zero fun t _ => by rw [Matrix.mulVec_smul, c.U_mem, smul_zero]

/-- Labels are determined by their coordinates in `I`. -/
theorem slack_injective {k : ℕ} {a a' : Fin c.e → ℤ}
    (h : ∀ i ∈ tight S, slack c k a i = slack c k a' i) : a = a' := by
  rw [← sub_eq_zero, ← c.comb_U_mem_intW_iff]
  refine ⟨fun r => congrFun (mulVec_comb_U c (a - a')) r, fun i hi => ?_⟩
  have := h i hi
  rw [comb_sub, Pi.sub_apply]
  simp only [slack] at this
  omega

/-- A region of bounded size contains a bounded number of labels. -/
theorem card_le_of_close {k : ℕ} (T : Finset (Fin c.e → ℤ)) (u : Fin n → ℤ) (K : ℕ)
    (h : ∀ a ∈ T, ∀ i ∈ tight S, |slack c k a i - u i| ≤ K) : #T ≤ (2 * K + 1) ^ n := by
  classical
  have hc : #(Finset.Icc (fun _ : Fin n => -(K : ℤ)) fun _ => (K : ℤ)) = (2 * K + 1) ^ n := by
    rw [Pi.card_Icc, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  rw [← hc]
  refine card_le_card_of_injOn (fun a i => if i ∈ tight S then slack c k a i - u i else 0)
    (fun a ha => ?_) fun a _ a' _ haa' => slack_injective c (k := k) fun i hi => ?_
  · refine mem_coe.2 (mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩) <;> dsimp only <;> split_ifs with hi
    · exact (abs_le.1 (h a ha i hi)).1
    · omega
    · exact (abs_le.1 (h a ha i hi)).2
    · omega
  · have := congrFun haa' i
    simpa [hi] using this

/-! ### Moves -/

open Classical in
/-- The change `σ_g` of the label along a move, in `g = B r_g + U σ_g`. -/
noncomputable def sigma (g : Fin n → ℤ) : Fin c.e → ℤ :=
  if h : D.A.mulVec g = 0 then (c.exists_comb g h).choose_spec.choose else 0

theorem exists_move_eq {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    ∃ r, g = comb c.B r + comb c.U (sigma c g) := by
  have h := D.mulVec_eq_zero g hg
  rw [sigma, dite_eq_left h]
  exact ⟨_, (c.exists_comb g h).choose_spec.choose_spec⟩

theorem comb_sigma {g : Fin n → ℤ} (hg : g ∈ D.moves) {i : Fin n} (hi : i ∈ tight S) :
    comb c.U (sigma c g) i = g i := by
  obtain ⟨r, hr⟩ := exists_move_eq c hg
  have h := congrFun hr i
  rw [Pi.add_apply, (c.comb_B_mem_intW r).2 i hi, zero_add] at h
  exact h.symm

theorem lab_add {k : ℕ} {z w : F.State k} {g : Fin n → ℤ} (hg : g ∈ D.moves)
    (h : w.1 - z.1 = g) : c.lab k w = c.lab k z + sigma c g := by
  obtain ⟨r, hr⟩ := exists_move_eq c hg
  refine (c.col_lab_of_point (j := c.col k z + r) ?_).2
  rw [← sub_add_cancel w.1 z.1, h, ← c.point_col_lab k z, Chart.point, Chart.point, comb_add,
    comb_add]
  conv_rhs => rw [hr]
  abel

theorem lab_mem (k : ℕ) (z : F.State k) : c.lab k z ∈ c.labels k := c.mem_labels.2 ⟨z, rfl⟩

/-- The part of the energy of `χ` carried by the edge types that start in `P`. -/
noncomputable def energyIn (k : ℕ) (P : Finset (Fin c.e → ℤ)) (χ : (Fin c.e → ℤ) → ℝ) : ℝ :=
  ∑ g ∈ D.moves, ∑ a ∈ c.labels k with a + sigma c g ∈ c.labels k,
    if a ∈ P then (χ (a + sigma c g) - χ a) ^ 2 else 0

theorem energyIn_nonneg (k : ℕ) (P : Finset (Fin c.e → ℤ)) (χ : (Fin c.e → ℤ) → ℝ) :
    0 ≤ energyIn c k P χ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem sq_le_energyIn {k : ℕ} {P : Finset (Fin c.e → ℤ)} (χ : (Fin c.e → ℤ) → ℝ)
    {z w : F.State k} {g : Fin n → ℤ} (hg : g ∈ D.moves) (h : w.1 - z.1 = g)
    (hz : c.lab k z ∈ P) : (χ (c.lab k w) - χ (c.lab k z)) ^ 2 ≤ energyIn c k P χ := by
  have hw := lab_add c hg h
  have h1 : c.lab k z ∈ {a ∈ c.labels k | a + sigma c g ∈ c.labels k} :=
    mem_filter.2 ⟨lab_mem c k z, hw ▸ lab_mem c k w⟩
  have nn (g a) : (0 : ℝ) ≤ if a ∈ P then (χ (a + sigma c g) - χ a) ^ 2 else 0 := by
    split_ifs <;> positivity
  refine le_trans ?_ (single_le_sum (fun g _ => sum_nonneg fun a _ => nn g a) hg)
  refine le_trans ?_ (single_le_sum (fun a _ => nn g a) h1)
  rw [ite_eq_left hz, hw]

/-- The increment of a potential along a walk between states. -/
theorem walk_sq_le {k : ℕ} (P : Finset (Fin c.e → ℤ)) (χ : (Fin c.e → ℤ) → ℝ) {x y : F.State k}
    (w : (F.graph k).Walk x y) {T : ℕ} (hT : w.length ≤ T) (hP : ∀ z ∈ w.support, c.lab k z ∈ P) :
    (χ (c.lab k y) - χ (c.lab k x)) ^ 2 ≤ (T : ℝ) ^ 2 * energyIn c k P χ := by
  have h0 := energyIn_nonneg c k P χ
  have key : |χ (c.lab k y) - χ (c.lab k x)| ≤ w.length * √(energyIn c k P χ) := by
    clear hT
    induction w with
    | nil => simp
    | @cons x v y hxv w ih =>
      have h1 := ih fun z hz => hP z (by simp [hz])
      have hx := hP x (by simp)
      have hv := hP v (by simp)
      have h2 : |χ (c.lab k v) - χ (c.lab k x)| ≤ √(energyIn c k P χ) := by
        refine Real.abs_le_sqrt ?_
        rcases hxv with h | h
        · exact sq_le_energyIn c χ h rfl hx
        · rw [← neg_sub, neg_sq]
          exact sq_le_energyIn c χ h rfl hv
      have h3 := abs_sub_le (χ (c.lab k y)) (χ (c.lab k v)) (χ (c.lab k x))
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith
  calc (χ (c.lab k y) - χ (c.lab k x)) ^ 2 = |χ (c.lab k y) - χ (c.lab k x)| ^ 2 := (sq_abs _).symm
    _ ≤ (T * √(energyIn c k P χ)) ^ 2 := by
      refine pow_le_pow_left₀ (abs_nonneg _) (key.trans ?_) 2
      gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt h0]

/-- If every label lies in at most `N` of the sets `P i`, the energies in these sets add up to at
most `N` times the whole energy. -/
theorem sum_energyIn_le {α : Type*} (I : Finset α) (k : ℕ) (P : α → Finset (Fin c.e → ℤ))
    (χ : (Fin c.e → ℤ) → ℝ) {N : ℝ} (hN : ∀ a ∈ c.labels k, (#{i ∈ I | a ∈ P i} : ℝ) ≤ N) :
    ∑ i ∈ I, energyIn c k (P i) χ ≤ N * energy D.moves (sigma c) (c.labels k) 0 χ := by
  simp only [energyIn, energy, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Pi.zero_apply, zero_add]
  exact mul_le_mul_of_nonneg_right (hN a (mem_filter.1 ha).1) (sq_nonneg _)

/-! ### Complete columns -/

/-- For large `k` there is a column that contains every label of size at most `r k = o(L)`
satisfying the constraints in `I`. -/
theorem eventually_exists_column {r : ℕ → ℝ}
    (hr : Tendsto (fun k => r k / F.scale k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ j, ∀ a, ‖a‖ ≤ r k → (∀ i ∈ tight S, 0 ≤ slack c k a i) →
      c.point k j a ∈ D.fiber (F.rhs k) := by
  obtain ⟨x, hx⟩ := c.interior_body_nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hT : Metric.closedBall x (δ / 2) ⊆ interior c.body :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  filter_upwards [c.eventually_point_mem (isCompact_closedBall x (δ / 2)) hT hr,
    c.eventually_exists_col_near (half_pos hδ)] with k hk hcol
  obtain ⟨z, hz⟩ := hcol x (interior_subset hx)
  exact ⟨c.col k z, fun a ha hI => hk (c.col k z) a hz.le ha hI⟩

theorem tendsto_width_add (C : ℝ) :
    Tendsto (fun k => (c.width k + C) / F.scale k) atTop (𝓝 0) := by
  have h := c.tendsto_width.add ((tendsto_scale_real (F := F)).const_div_atTop C)
  rw [add_zero] at h
  exact h.congr fun k => (add_div _ _ _).symm

theorem point_sub_point (k : ℕ) (j) (a a' : Fin c.e → ℤ) :
    c.point k j a - c.point k j a' = comb c.U (a - a') := by
  rw [Chart.point, Chart.point, comb_sub]
  abel

/-- A bounded displacement of a label is a label if the constraints in `I` hold. -/
theorem eventually_add_mem (δ : Fin c.e → ℤ) : ∀ᶠ k in atTop, ∀ a ∈ c.labels k,
    (∀ i ∈ tight S, 0 ≤ slack c k (a + δ) i) → a + δ ∈ c.labels k := by
  filter_upwards [eventually_exists_column c (tendsto_width_add c ‖δ‖)] with k ⟨j, hj⟩ a ha h
  have := hj (a + δ) ((norm_add_le _ _).trans (by gcongr; exact c.norm_le_width ha)) h
  exact c.mem_labels.2 ⟨⟨_, this⟩, (c.col_lab_of_point rfl).2⟩

/-- All labels occur in a common column. -/
theorem eventually_exists_complete : ∀ᶠ k in atTop, ∃ j, ∀ a ∈ c.labels k,
    c.point k j a ∈ D.fiber (F.rhs k) := by
  filter_upwards [eventually_exists_column c c.tendsto_width] with k ⟨j, hj⟩
  exact ⟨j, fun a ha => hj a (c.norm_le_width ha) fun i hi => slack_nonneg c ha hi⟩

/-- Increments along a fixed displacement are controlled by the increments along the moves. -/
theorem eventually_local_energy (δ : Fin c.e → ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
    ∀ χ : (Fin c.e → ℤ) → ℝ, shiftEnergy (c.labels k) δ χ ≤
      C * energy D.moves (sigma c) (c.labels k) 0 χ := by
  classical
  obtain ⟨T, -, hT⟩ := local_replacement D (supAbs (comb c.U δ))
  let K := moveBound D * T
  refine ⟨(T : ℝ) ^ 2 * ((2 * K + 1) ^ n : ℕ), by positivity, ?_⟩
  filter_upwards [eventually_exists_complete c] with k ⟨j, hj⟩ χ
  let P (a : Fin c.e → ℤ) : Finset (Fin c.e → ℤ) :=
    {a' ∈ c.labels k | ∀ i ∈ tight S, |slack c k a i - slack c k a' i| ≤ K}
  have h1 : ∀ a ∈ {a ∈ c.labels k | a + δ ∈ c.labels k},
      (χ (a + δ) - χ a) ^ 2 ≤ (T : ℝ) ^ 2 * energyIn c k (P a) χ := by
    intro a ha
    rw [mem_filter] at ha
    let x : F.State k := ⟨_, hj a ha.1⟩
    let y : F.State k := ⟨_, hj _ ha.2⟩
    have hx : c.lab k x = a := (c.col_lab_of_point rfl).2
    have hy : c.lab k y = a + δ := (c.col_lab_of_point rfl).2
    obtain ⟨w, hw, hs⟩ := hT _ x y (by
      rw [supAbs_sub_comm]
      change supAbs (c.point k j (a + δ) - c.point k j a) ≤ _
      rw [point_sub_point, add_sub_cancel_left]) (F.preconnected k x y)
    rw [← hy, ← hx]
    refine walk_sq_le c _ χ w hw fun z hz => mem_filter.2 ⟨lab_mem c k z, fun i hi => ?_⟩
    rw [slack_lab c _ hi, slack_lab c _ hi]
    exact (abs_le_supAbs (x.1 - z.1) i).trans (Int.ofNat_le.2 (hs z hz))
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left (sum_energyIn_le c _ k P χ fun a' _ => ?_) (by positivity)
  exact Nat.cast_le.2 (card_le_of_close c _ (slack c k a') K fun a ha =>
    (mem_filter.1 (mem_filter.1 ha).2).2)

/-! ### Labels with a small coordinate -/

/-- If the maximum of the coordinate `i ∈ I` diverges, almost all labels have a large value of it. -/
theorem tendsto_slab {i : Fin n} (hi : i ∈ tight S)
    (hdiv : Tendsto (fun k => F.coordMax k i) atTop atTop) (N : ℕ) :
    Tendsto (fun k => (#{a ∈ c.labels k | slack c k a i ≤ N} / #(c.labels k) : ℝ)) atTop
      (𝓝 0) := by
  classical
  obtain ⟨J, hJ⟩ := conformal_rounding D
  let R := (2 * (4 * J) + 1) ^ n
  rw [Metric.tendsto_atTop']
  refine fun ε hε => eventually_atTop.1 ?_ |>.imp fun N hN k hk => hN k hk.le
  obtain ⟨q, hq⟩ := exists_nat_gt ((R : ℝ) / ε)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  have hq0' : 0 < q := Nat.cast_pos.1 hq0
  filter_upwards [hdiv.eventually_ge_atTop (2 * q * (N + 2 * J + 1))] with k hk
  have hpos : (0 : ℝ) < #(c.labels k) := Nat.cast_pos.2 (card_pos.2 (c.labels_nonempty k))
  suffices h : q * #{a ∈ c.labels k | slack c k a i ≤ N} ≤ R * #(c.labels k) by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
    have h' : (q : ℝ) * #{a ∈ c.labels k | slack c k a i ≤ N} ≤ R * #(c.labels k) := by
      exact_mod_cast h
    rw [div_lt_iff₀ hε] at hq
    nlinarith
  obtain ⟨zm, -, hzm⟩ := exists_mem_eq_sup' (univ_nonempty (α := F.State k)) fun z => z.1 i
  change F.coordMax k i = zm.1 i at hzm
  rw [hzm] at hk
  choose! rep hrep using fun a (ha : a ∈ c.labels k) => c.mem_labels.1 ha
  choose ζ _ _ hζ using fun a => hJ _ (rep a) zm
  -- the fraction of the way to the maximizer
  let θ (j : ℕ) : ℝ := j / (2 * q)
  have hθ {j : ℕ} (hj : j < q) : 0 ≤ θ j ∧ θ j ≤ 1 / 2 := by
    refine ⟨by positivity, ?_⟩
    have : (j : ℝ) ≤ q := by exact_mod_cast hj.le
    simp only [θ]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  let u (j : ℕ) : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one (θ j)
  have hu {j : ℕ} (hj : j < q) : (u j : ℝ) = θ j := by
    have : θ j ∈ Set.Icc (0 : ℝ) 1 := ⟨(hθ hj).1, by linarith [(hθ hj).2]⟩
    simp only [u, Set.projIcc_of_mem _ this]
  let f (p : ℕ × (Fin c.e → ℤ)) : Fin c.e → ℤ := c.lab k (ζ p.2 (u p.1))
  have hf {j : ℕ} (hj : j < q) {a : Fin c.e → ℤ} (ha : a ∈ c.labels k) {i' : Fin n}
      (hi' : i' ∈ tight S) : |(slack c k (f (j, a)) i' : ℝ) -
        ((1 - θ j) * slack c k a i' + θ j * zm.1 i')| ≤ J := by
    have h := hζ a (u j) i'
    rw [hu hj] at h
    rw [slack_lab c _ hi']
    have hs := slack_lab c (rep a) hi'
    rw [hrep a ha] at hs
    rw [hs]
    exact h
  rw [← card_range q, ← card_product]
  refine card_le_mul_card_image_of_maps_to (f := f) (fun p _ => lab_mem c k _) R fun b _ => ?_
  rcases Finset.eq_empty_or_nonempty
    {p ∈ range q ×ˢ {a ∈ c.labels k | slack c k a i ≤ N} | f p = b} with he | ⟨⟨j₀, a₀⟩, h₀⟩
  · rw [he]; simp
  simp only [mem_filter, mem_product, mem_range] at h₀
  obtain ⟨⟨hj₀, ha₀, hN₀⟩, rfl⟩ := h₀
  have hlt {j j' : ℕ} {a a' : Fin c.e → ℤ} (hj : j < q) (hj' : j' < q) (ha : a ∈ c.labels k)
      (ha' : a' ∈ c.labels k) (haN : slack c k a i ≤ N) (hff : f (j, a) = f (j', a')) :
      ¬ j < j' := fun hjj => by
    have h1 := abs_le.1 (hf hj ha hi)
    have h2 := abs_le.1 (hf hj' ha' hi)
    rw [hff] at h1
    have b1 : (slack c k a i : ℝ) ≤ N := by exact_mod_cast haN
    have b0 : (0 : ℝ) ≤ slack c k a i := by exact_mod_cast slack_nonneg c ha hi
    have b2 : (0 : ℝ) ≤ slack c k a' i := by exact_mod_cast slack_nonneg c ha' hi
    have b3 : (2 * q * (N + 2 * J + 1) : ℝ) ≤ zm.1 i := by exact_mod_cast hk
    have t1 := hθ hj
    have t2 := hθ hj'
    have b4 : (N + 2 * J + 1 : ℝ) ≤ (θ j' - θ j) * zm.1 i := by
      have h3 : (1 : ℝ) / (2 * q) ≤ θ j' - θ j := by
        simp only [θ]
        rw [← sub_div]
        gcongr
        have : ((j + 1 : ℕ) : ℝ) ≤ j' := by exact_mod_cast hjj
        push_cast at this
        linarith
      calc (N + 2 * J + 1 : ℝ) = 1 / (2 * q) * (2 * q * (N + 2 * J + 1)) := by field_simp
        _ ≤ _ := mul_le_mul h3 b3 (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans h3)
    have b5 : (1 - θ j) * slack c k a i ≤ N := by nlinarith
    have b6 : 0 ≤ (1 - θ j') * slack c k a' i := mul_nonneg (by linarith) b2
    nlinarith
  have hfib : ∀ p ∈ {p ∈ range q ×ˢ {a ∈ c.labels k | slack c k a i ≤ N} | f p = f (j₀, a₀)},
      p.1 = j₀ ∧ p.2 ∈ c.labels k ∧ f p = f (j₀, a₀) := by
    rintro ⟨j, a⟩ hp
    simp only [mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨hj, ha, haN⟩, hp⟩ := hp
    exact ⟨le_antisymm (not_lt.1 (hlt hj₀ hj ha₀ ha hN₀ hp.symm))
      (not_lt.1 (hlt hj hj₀ ha ha₀ haN hp)), ha, hp⟩
  rw [← card_image_of_injOn (f := Prod.snd) fun p hp p' hp' h =>
    Prod.ext ((hfib p hp).1.trans (hfib p' hp').1.symm) h]
  refine card_le_of_close c (k := k) _ (slack c k a₀) (4 * J) fun a ha i' hi' => ?_
  obtain ⟨⟨j, a'⟩, hp, rfl⟩ := mem_image.1 ha
  obtain ⟨h1, h2, h3⟩ := hfib _ hp
  dsimp only at h1 h2 ⊢
  subst h1
  have g1 := abs_le.1 (hf hj₀ h2 hi')
  have g2 := abs_le.1 (hf hj₀ ha₀ hi')
  rw [h3] at g1
  have t := (hθ hj₀).2
  have t0 := (hθ hj₀).1
  have g3 : |(1 - θ j) * ((slack c k a' i' : ℝ) - slack c k a₀ i')| ≤ 2 * J :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ j)] at g3
  have g4 : |(slack c k a' i' : ℝ) - slack c k a₀ i'| ≤ 4 * J := by
    nlinarith [abs_nonneg ((slack c k a' i' : ℝ) - slack c k a₀ i')]
  exact_mod_cast g4

/-! ### The label system -/

variable (Λ : BoundedLabels F)

/-- A coordinate with bounded maximum vanishes on `K`. -/
theorem H_subset_tight (S : ScalingLimit F) : Λ.H ⊆ tight S := by
  intro i hi
  rw [mem_tight]
  intro x hx
  obtain ⟨B, hB⟩ := Λ.bounded i hi
  have hle (k : ℕ) (z : F.State k) : z.1 i ≤ B :=
    (le_sup' (fun z : F.State k => z.1 i) (mem_univ z)).trans (hB k)
  refine abs_nonpos_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨k, hk, hk'⟩ := ((eventually_exists_scaled_near S (half_pos hε)).and
    (((tendsto_scale_real (F := F)).const_div_atTop (B : ℝ)).eventually_lt_const
      (half_pos hε))).exists
  obtain ⟨z, hz⟩ := hk x hx
  have h1 := (abs_apply_sub_le (S.scaled k z) x i).trans_lt hz
  have h2 : |S.scaled k z i| ≤ B / F.scale k := by
    rw [S.scaled_apply, abs_div, abs_of_pos (F.scale_cast_pos k)]
    refine div_le_div_of_nonneg_right (abs_le.2 ?_) (F.scale_cast_pos k).le
    have a1 : ((0 : ℤ) : ℝ) ≤ z.1 i := Int.cast_le.2 (z.2.1 i)
    have a2 : ((0 : ℤ) : ℝ) ≤ (S.base k).1 i := Int.cast_le.2 ((S.base k).2.1 i)
    have a3 : (z.1 i : ℝ) ≤ B := Int.cast_le.2 (hle k z)
    have a4 : ((S.base k).1 i : ℝ) ≤ B := Int.cast_le.2 (hle k _)
    rw [Int.cast_zero] at a1 a2
    exact ⟨by linarith, by linarith⟩
  have h3 := abs_sub_abs_le_abs_sub (x i) (S.scaled k z i)
  rw [abs_sub_comm] at h3
  linarith

/-- The bounded coordinates of a displacement of the label. -/
def proj (H : Finset (Fin n)) : (Fin c.e → ℤ) →+ (H → ℤ) :=
  AddMonoidHom.mk' (fun a => restr H (comb c.U a)) fun a a' => by rw [comb_add]; rfl

theorem proj_sigma {g : Fin n → ℤ} (hg : g ∈ D.moves) : proj c Λ.H (sigma c g) = restr Λ.H g :=
  funext fun i => comb_sigma c hg (H_subset_tight Λ S i.2)

theorem proj_lab (k : ℕ) (z : F.State k) :
    proj c Λ.H (c.lab k z) + (restr Λ.H (S.base k).1 - Λ.shift k) = restr Λ.H z.1 - Λ.shift k := by
  funext i
  have := slack_lab c z (H_subset_tight Λ S i.2)
  simp only [slack] at this
  simp only [proj, restr, AddMonoidHom.mk'_apply, Pi.add_apply, Pi.sub_apply]
  omega

theorem restr_sub_shift_mem {k : ℕ} (z : F.State k) : restr Λ.H z.1 - Λ.shift k ∈ Λ.Y := by
  classical
  have h : restr Λ.H z.1 ∈ Λ.Y.image (· + Λ.shift k) :=
    Λ.image_eq k ▸ mem_image_of_mem _ (mem_univ z)
  obtain ⟨y, hy, h⟩ := mem_image.1 h
  rwa [← h, add_sub_cancel_right]

/-- **The labels of the fibers form a label system.** -/
theorem labelSystem : LabelSystem (proj c Λ.H) D.moves (sigma c) c.labels
    (fun k => restr Λ.H (S.base k).1 - Λ.shift k) Λ.Y where
  image_eq k := by
    classical
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨z, rfl⟩ := c.mem_labels.1 ha
      rw [proj_lab]
      exact restr_sub_shift_mem Λ z
    · intro hy
      have h : y + Λ.shift k ∈ univ.image fun z : F.State k => restr Λ.H z.1 := by
        rw [Λ.image_eq k]
        exact mem_image_of_mem _ hy
      obtain ⟨z, -, hz⟩ := mem_image.1 h
      exact ⟨_, lab_mem c k z, by rw [proj_lab, hz, add_sub_cancel_right]⟩
  loss δ y hy hyδ := by
    classical
    let N := supAbs (comb c.U δ)
    have h0 : Tendsto (fun k => ∑ i ∈ tight S \ Λ.H,
        (#{a ∈ c.labels k | slack c k a i ≤ N} / #(c.labels k) : ℝ)) atTop (𝓝 0) := by
      rw [← sum_const_zero (s := tight S \ Λ.H)]
      refine tendsto_finsetSum _ fun i hi => ?_
      rw [Finset.mem_sdiff] at hi
      exact tendsto_slab c hi.1 (Λ.diverging i hi.2) N
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h0
    filter_upwards [eventually_add_mem c δ] with k hk
    rw [← sum_div]
    gcongr
    rw [← Nat.cast_sum, Nat.cast_le]
    refine (card_le_card fun a ha => ?_).trans card_biUnion_le
    rw [mem_filter] at ha
    obtain ⟨ha, hay, haδ⟩ := ha
    by_contra hcon
    refine haδ (hk a ha fun i hi => ?_)
    rw [slack_add]
    by_cases hiH : i ∈ Λ.H
    · -- the layer `y + π δ` occurs in the fiber
      have h : y + proj c Λ.H δ + Λ.shift k ∈ univ.image fun z : F.State k => restr Λ.H z.1 := by
        rw [Λ.image_eq k]
        exact mem_image_of_mem _ hyδ
      obtain ⟨z, -, hz⟩ := mem_image.1 h
      have h1 := congrFun hz ⟨i, hiH⟩
      have h2 : 0 ≤ z.1 i := z.2.1 i
      have h3 := congrFun hay ⟨i, hiH⟩
      simp only [proj, restr, AddMonoidHom.mk'_apply, Pi.add_apply, Pi.sub_apply] at h1 h3
      simp only [slack]
      omega
    · have h1 : (N : ℤ) < slack c k a i := by
        by_contra h
        exact hcon (mem_biUnion.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, hiH⟩, mem_filter.2 ⟨ha, not_lt.1 h⟩⟩)
      have h2 := abs_le.1 (abs_le_supAbs (comb c.U δ) i)
      omega
  local_energy := eventually_local_energy c

end ReflectedFiber.Cell
