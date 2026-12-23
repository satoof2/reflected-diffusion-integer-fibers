module

public import ReflectedFiber.Contracts
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Every period from four variables: the fibers and the cell problem

The third section of `paper/arithmetic.tex`: for `d ≥ 2` the fibers
`d (x + y) + u = L + d`, `u + v = d` with the moves `B = (1, -1, 0, 0)`, `U = (-1, 0, d, -d)` and
`B + U`.

* `family`: the fibers for all `L ≥ 1`; they are finite, nonempty and connected.
* `labels`: along `L ≡ r + 1 mod d` the bounded coordinates are `u, v`, with projection
  `{(u, d - u) : u ≡ L mod d}`.
* `speed_one`, `speed_two`: the cell problem gives `1 / 12` for one layer (`d ∤ L`) and `5 / 48` for
  two layers (`d ∣ L`).
-/

public section

open Filter Finset Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Period

open Contract

/-- The horizontal move. -/
def moveB : Fin 4 → ℤ := ![1, -1, 0, 0]

/-- The first move between the layers. -/
def moveU (d : ℕ) : Fin 4 → ℤ := ![-1, 0, d, -d]

/-- The second move between the layers, `B + U`. -/
def moveW (d : ℕ) : Fin 4 → ℤ := ![0, -1, d, -d]

theorem moveB_add_moveU (d : ℕ) : moveB + moveU d = moveW d := by
  funext i; fin_cases i <;> simp [moveB, moveU, moveW]

/-- The matrix and the three moves. -/
def data (d : ℕ) : MoveData 2 4 where
  A := !![(d : ℤ), d, 1, 0; 0, 0, 1, 1]
  moves := {moveB, moveU d, moveW d}
  moves_nonempty := by simp
  ne_zero g hg := by
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [moveB, moveU, moveW, funext_iff, Fin.forall_fin_succ]
  mulVec_eq_zero g hg := by
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [moveB, moveU, moveW, funext_iff, Fin.forall_fin_succ]
  neg_notMem g hg := by
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [moveB, moveU, moveW, funext_iff, Fin.forall_fin_succ]

/-- The slope `b`. -/
def slope : Fin 2 → ℤ := ![1, 0]

/-- The shift `c`. -/
def offs (d : ℕ) : Fin 2 → ℤ := ![d, d]

/-- The right-hand side at `L = k + 1`. -/
def rhs (d k : ℕ) : Fin 2 → ℤ := ![(k + 1 : ℕ) + d, d]

theorem mem_fiber {d k : ℕ} {z : Fin 4 → ℤ} : z ∈ (data d).fiber (rhs d k) ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3) ∧
      d * (z 0 + z 1) + z 2 = k + 1 + d ∧ z 2 + z 3 = d := by
  simp [MoveData.mem_fiber, data, rhs, funext_iff, dotProduct, Fin.sum_univ_four,
    Fin.forall_fin_succ, mul_add]

theorem moveB_mem (d : ℕ) : moveB ∈ (data d).moves := by simp [data]
theorem moveW_mem (d : ℕ) : moveW d ∈ (data d).moves := by simp [data]

/-- Horizontal moves lead to the column `x = 0`. -/
theorem reach_zero {d k : ℕ} (a : ℕ) : ∀ z : (data d).fiber (rhs d k), z.1 0 = a →
    ∃ w, w.1 0 = 0 ∧ w.1 2 = z.1 2 ∧ ((data d).fiberGraph (rhs d k)).Reachable w z := by
  induction a with
  | zero => exact fun z hz => ⟨z, by simpa using hz, rfl, .refl _⟩
  | succ a ih =>
    intro z hz
    obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := mem_fiber.1 z.2
    push_cast at hz
    have hw : z.1 - moveB ∈ (data d).fiber (rhs d k) := mem_fiber.2 (by
      simp only [Pi.sub_apply, moveB, Matrix.cons_val]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by linear_combination h4, by omega⟩)
    obtain ⟨w, hw0, hw2, hr⟩ := ih ⟨_, hw⟩ (by simp [moveB, hz])
    refine ⟨w, hw0, hw2.trans (by simp [moveB]), hr.trans (SimpleGraph.Adj.reachable (.inl ?_))⟩
    simpa using moveB_mem d

theorem ext_of {d k : ℕ} (hd : 0 < d) {z w : (data d).fiber (rhs d k)} (h0 : z.1 0 = w.1 0)
    (h2 : z.1 2 = w.1 2) : z = w := by
  obtain ⟨-, h4, h5⟩ := mem_fiber.1 z.2
  obtain ⟨-, h4', h5'⟩ := mem_fiber.1 w.2
  have h1 : z.1 1 = w.1 1 := by
    have hd' : (d : ℤ) ≠ 0 := by omega
    refine mul_left_cancel₀ hd' ?_
    linear_combination h4 - h4' - d * h0 - h2
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change z.1 3 = w.1 3; omega

/-- The two layers are joined in the column `x = 0`. -/
theorem reach_layers {d k : ℕ} (hd : 0 < d) (z w : (data d).fiber (rhs d k)) (hz : z.1 0 = 0)
    (hw : w.1 0 = 0) (h : z.1 2 ≤ w.1 2) :
    ((data d).fiberGraph (rhs d k)).Reachable z w := by
  obtain ⟨⟨-, h1, h2, h3⟩, h4, h5⟩ := mem_fiber.1 z.2
  obtain ⟨⟨-, h1', h2', h3'⟩, h4', h5'⟩ := mem_fiber.1 w.2
  rcases h.eq_or_lt with h | h
  · rw [ext_of hd (hz.trans hw.symm) h]
  · rw [hz] at h4
    rw [hw] at h4'
    have hd' : (0 : ℤ) < d := by omega
    have e : (d : ℤ) * (z.1 1 - w.1 1) = w.1 2 - z.1 2 := by linear_combination h4 - h4'
    have e1 : z.1 1 - w.1 1 = 1 := by
      have a1 : 0 < z.1 1 - w.1 1 := by
        by_contra! hcon
        nlinarith
      have a2 : z.1 1 - w.1 1 < 2 := by
        by_contra! hcon
        nlinarith
      omega
    rw [e1, mul_one] at e
    refine SimpleGraph.Adj.reachable (.inl ?_)
    have : w.1 - z.1 = moveW d := by
      funext i
      fin_cases i <;> simp [moveW] <;> omega
    rw [this]
    exact moveW_mem d

/-- The fibers for `L = k + 1`. -/
def family (d : ℕ) (hd : 0 < d) : FiberFamily (data d) where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  rhs := rhs d
  finite k := by
    refine (Set.finite_Icc (0 : Fin 4 → ℤ) fun _ => k + 1 + d).subset fun z hz => ?_
    obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := mem_fiber.1 hz
    have hd' : (1 : ℤ) ≤ d := by omega
    refine ⟨hz.1, fun i => ?_⟩
    fin_cases i
    · change z 0 ≤ _; nlinarith
    · change z 1 ≤ _; nlinarith
    · change z 2 ≤ (k : ℤ) + 1 + d; omega
    · change z 3 ≤ (k : ℤ) + 1 + d; omega
  nonempty k := by
    obtain ⟨q, ρ, h1, h2⟩ : ∃ q ρ : ℕ, d * q + ρ = k + 1 ∧ ρ < d :=
      ⟨_, _, Nat.div_add_mod (k + 1) d, Nat.mod_lt _ hd⟩
    have h1' : (d : ℤ) * q + ρ = k + 1 := by exact_mod_cast h1
    refine ⟨![0, q + 1, ρ, d - ρ], ?_⟩
    rw [mem_fiber]
    simp only [Matrix.cons_val]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, by linear_combination h1', by ring⟩
  preconnected k z w := by
    obtain ⟨z', hz0, -, hz⟩ := reach_zero (z.1 0).toNat z (Int.toNat_of_nonneg (z.2.1 0)).symm
    obtain ⟨w', hw0, -, hw⟩ := reach_zero (w.1 0).toNat w (Int.toNat_of_nonneg (w.2.1 0)).symm
    refine hz.symm.trans (SimpleGraph.Reachable.trans ?_ hw)
    rcases le_total (z'.1 2) (w'.1 2) with h | h
    · exact reach_layers hd _ _ hz0 hw0 h
    · exact (reach_layers hd _ _ hw0 hz0 h).symm

theorem isAffine (d : ℕ) (hd : 0 < d) : IsAffine (family d hd) slope (offs d) 1 where
  scale_eq _ := rfl
  rhs_eq k i := by fin_cases i <;> simp [family, rhs, slope, offs]

/-! ### Labels -/

/-- The indices of `u` and `v`. -/
def exH : Finset (Fin 4) := {2, 3}

/-- The point `(u, v)` of the joint projection. -/
def pt (u v : ℤ) : exH → ℤ := fun i => if i.1 = 2 then u else v

theorem restr_eq (z : Fin 4 → ℤ) : restr exH z = pt (z 2) (z 3) := by
  funext ⟨i, hi⟩
  simp only [exH, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl <;> simp [restr, pt]

theorem pt_inj {u v u' v' : ℤ} : pt u v = pt u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa [pt] using congrFun h ⟨2, by simp [exH]⟩
  · simpa [pt] using congrFun h ⟨3, by simp [exH]⟩

theorem pt_add (u v u' v' : ℤ) : pt u v + pt u' v' = pt (u + u') (v + v') := by
  funext i; simp only [pt, Pi.add_apply]; split_ifs <;> rfl

/-- The state in the layer `u` with all of `x + y` in one of the two coordinates. -/
theorem exists_state {d k : ℕ} (hd : 0 < d) {u : ℤ} (h0 : 0 ≤ u) (h1 : u ≤ d)
    (h : (d : ℤ) ∣ k + 1 - u) : ∃ a : ℤ, (k + 1 : ℤ) ≤ d * a ∧
      ![a, 0, u, d - u] ∈ (data d).fiber (rhs d k) ∧
      ![0, a, u, d - u] ∈ (data d).fiber (rhs d k) := by
  obtain ⟨a, ha⟩ := h
  have hd' : (0 : ℤ) < d := by omega
  have hp : (k + 1 : ℤ) ≤ d * (a + 1) := by linarith
  have ha0 : 0 ≤ a + 1 := by
    by_contra! hcon
    nlinarith
  refine ⟨a + 1, hp, ?_, ?_⟩ <;>
  · rw [mem_fiber]
    simp only [Matrix.cons_val]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, by linear_combination -ha, by ring⟩

theorem residue_strictMono {d : ℕ} (hd : 0 < d) (r : ℕ) : StrictMono fun j => r + j * d :=
  fun i j hij => by
    have := Nat.mul_lt_mul_of_pos_right hij hd
    dsimp only
    omega

/-- The labels along `L ≡ r + 1 mod d`. -/
def labels {d : ℕ} (hd : 0 < d) (r : ℕ) (Y : Finset (exH → ℤ))
    (hY : ∀ y, y ∈ Y ↔ ∃ u : ℤ, 0 ≤ u ∧ u ≤ d ∧ (d : ℤ) ∣ r + 1 - u ∧ y = pt u (d - u)) :
    BoundedLabels ((family d hd).subseq _ (residue_strictMono hd r)) where
  H := exH
  bounded i hi := ⟨d, fun j => sup'_le _ _ fun z _ => by
    obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := mem_fiber.1 z.2
    simp only [exH, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega⟩
  diverging i hi := by
    have hd' : (0 : ℤ) < d := by omega
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    obtain ⟨a, ha, hx, hy⟩ := exists_state (d := d) (k := r + j * d) (u := ((r + 1) % d : ℕ)) hd
      (by omega) (by exact_mod_cast (Nat.mod_lt _ hd).le) (by
        have h1 : ((r + 1 : ℕ) : ℤ) = d * ((r + 1) / d : ℕ) + ((r + 1) % d : ℕ) := by
          exact_mod_cast (Nat.div_add_mod (r + 1) d).symm
        refine ⟨((r + 1) / d : ℕ) + j, ?_⟩
        push_cast at h1 ⊢
        linear_combination h1)
    have hja : (j : ℤ) ≤ a := by
      push_cast at ha
      by_contra! hcon
      nlinarith
    let G := (family d hd).subseq _ (residue_strictMono hd r)
    have key (z : G.State j) (i : Fin 4) : z.1 i ≤ G.coordMax j i :=
      le_sup' (fun z : G.State j => z.1 i) (mem_univ z)
    fin_cases i
    · exact hja.trans (key ⟨_, hx⟩ 0)
    · exact hja.trans (key ⟨_, hy⟩ 1)
    · simp [exH] at hi
    · simp [exH] at hi
  Y := Y
  shift := 0
  image_eq j := by
    have hdvd (u : ℤ) : (d : ℤ) ∣ ((r + j * d : ℕ) : ℤ) + 1 - u ↔ (d : ℤ) ∣ r + 1 - u := by
      have : ((r + j * d : ℕ) : ℤ) + 1 - u = (r + 1 - u) + d * j := by push_cast; ring
      rw [this, dvd_add_left (dvd_mul_right _ _)]
    ext y
    simp only [mem_image, mem_univ, true_and, Pi.zero_apply, add_zero, exists_eq_right, hY]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := mem_fiber.1 z.2
      refine ⟨z.1 2, h2, by omega, (hdvd _).1 ⟨z.1 0 + z.1 1 - 1, by linear_combination -h4⟩, ?_⟩
      rw [restr_eq, pt_inj]
      exact ⟨rfl, by omega⟩
    · rintro ⟨u, hu0, hu1, hu, rfl⟩
      obtain ⟨a, -, hx, -⟩ := exists_state (k := r + j * d) hd hu0 hu1 ((hdvd u).2 hu)
      exact ⟨⟨_, hx⟩, by rw [restr_eq]; rfl⟩

/-- One layer: `d ∤ L`. -/
theorem mem_one {d r : ℕ} (hd : 0 < d) (hr : ¬ d ∣ r + 1) (y : exH → ℤ) :
    y ∈ ({pt ((r + 1) % d : ℕ) (d - ((r + 1) % d : ℕ))} : Finset (exH → ℤ)) ↔
      ∃ u : ℤ, 0 ≤ u ∧ u ≤ d ∧ (d : ℤ) ∣ r + 1 - u ∧ y = pt u (d - u) := by
  have hm := Nat.mod_lt (r + 1) hd
  have h1 := (Nat.div_add_mod (r + 1) d).symm
  have h0 : (r + 1) % d ≠ 0 := fun h => hr (Nat.dvd_of_mod_eq_zero h)
  generalize (r + 1) / d = q at h1
  generalize (r + 1) % d = ρ at h0 h1 hm ⊢
  replace h1 : (r : ℤ) + 1 = d * q + ρ := by exact_mod_cast h1
  rw [mem_singleton]
  constructor
  · rintro rfl
    exact ⟨ρ, by omega, by omega, ⟨q, by linear_combination h1⟩, rfl⟩
  · rintro ⟨u, hu0, hu1, ⟨a, ha⟩, rfl⟩
    have hd' : (0 : ℤ) < d := by omega
    have hm' : (ρ : ℤ) < d := by exact_mod_cast hm
    have e : (d : ℤ) * (a - q) = ρ - u := by
      linear_combination h1 - ha
    have e0 : a - q = 0 := by
      have a1 : -1 < a - q := by
        by_contra! hcon
        nlinarith [Int.natCast_pos.2 (Nat.pos_of_ne_zero h0)]
      have a2 : a - q < 1 := by
        by_contra! hcon
        nlinarith
      omega
    rw [e0, mul_zero] at e
    rw [show u = ρ by omega]

/-- Two layers: `d ∣ L`. -/
theorem mem_two {d r : ℕ} (hd : 0 < d) (hr : d ∣ r + 1) (y : exH → ℤ) :
    y ∈ ({pt 0 d, pt d 0} : Finset (exH → ℤ)) ↔
      ∃ u : ℤ, 0 ≤ u ∧ u ≤ d ∧ (d : ℤ) ∣ r + 1 - u ∧ y = pt u (d - u) := by
  have hr' : (d : ℤ) ∣ r + 1 := by exact_mod_cast hr
  rw [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, le_rfl, by omega, by simpa using hr', by simp⟩
    · exact ⟨d, by omega, le_rfl, dvd_sub hr' (dvd_refl _), by simp⟩
  · rintro ⟨u, hu0, hu1, hu, rfl⟩
    have h1 : (d : ℤ) ∣ u := by simpa using dvd_sub hr' hu
    rcases hu0.eq_or_lt with h | h
    · left; rw [← h, sub_zero]
    · right; rw [le_antisymm hu1 (Int.le_of_dvd h h1), sub_self]

/-! ### The cell problem -/

theorem prob_eq {d : ℕ} (hd : 0 < d) : (data d).prob = 1 / 12 := by
  have hd' : (d : ℤ) ≠ 0 := by omega
  have : (data d).moves.card = 3 := by
    rw [data, card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      simp [moveB, moveU, moveW, funext_iff, Fin.forall_fin_succ]
  rw [MoveData.prob, MoveData.s, this]
  norm_num

theorem sum_moves {d : ℕ} (f : (Fin 4 → ℤ) → ℝ) :
    ∑ g ∈ (data d).moves, f g = f moveB + f (moveU d) + f (moveW d) := by
  rw [data, sum_insert, sum_insert, sum_singleton, add_assoc] <;>
    simp [moveB, moveU, moveW, funext_iff, Fin.forall_fin_succ]

theorem restr_B : restr exH moveB = pt 0 0 := by rw [restr_eq]; simp [moveB]
theorem restr_U (d : ℕ) : restr exH (moveU d) = pt d (-d) := by rw [restr_eq]; simp [moveU]
theorem restr_W (d : ℕ) : restr exH (moveW d) = pt d (-d) := by rw [restr_eq]; simp [moveW]

theorem inner_W (d : ℕ) (l : E 4) :
    ⟪l, toE (moveW d)⟫ = ⟪l, toE moveB⟫ + ⟪l, toE (moveU d)⟫ := by
  rw [← inner_add_right]
  congr 1
  ext i
  simp [← moveB_add_moveU d]

theorem inner_B_eq {V : Submodule ℝ (E 4)} (hB : toE moveB ∈ V) {l : E 4} {v : V}
    (h : V.orthogonalProjectionOnto l = v) : ⟪l, toE moveB⟫ = ⟪(v : E 4), toE moveB⟫ := by
  rw [← h]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := V) ⟨_, hB⟩ l).symm

theorem cost_one {d : ℕ} (hd : 0 < d) (u v : ℤ) (l : E 4) (f : (exH → ℤ) → ℝ) :
    (data d).cellCost exH {pt u v} l f = ⟪l, toE moveB⟫ ^ 2 := by
  have hd' : d ≠ 0 := hd.ne'
  rw [MoveData.cellCost, sum_moves]
  simp only [sum_filter, sum_singleton, restr_B, restr_U, restr_W, pt_add, mem_singleton, pt_inj]
  simp [hd']

theorem cost_two {d : ℕ} (hd : 0 < d) (l : E 4) (f : (exH → ℤ) → ℝ) :
    (data d).cellCost exH {pt 0 d, pt d 0} l f = 2 * ⟪l, toE moveB⟫ ^ 2 +
      (⟪l, toE (moveU d)⟫ + f (pt d 0) - f (pt 0 d)) ^ 2 +
      (⟪l, toE moveB⟫ + ⟪l, toE (moveU d)⟫ + f (pt d 0) - f (pt 0 d)) ^ 2 := by
  have hd' : d ≠ 0 := hd.ne'
  have hne : pt 0 d ≠ pt d 0 := fun h => hd' (by have := (pt_inj.1 h).1; omega)
  have hne' : (d : ℤ) + d ≠ 0 := by omega
  rw [MoveData.cellCost, sum_moves, inner_W]
  simp only [sum_filter, sum_pair hne, restr_B, restr_U, restr_W, pt_add, mem_insert,
    mem_singleton, pt_inj]
  simp [hd', hne']
  ring

/-- One layer: the speed is `1 / 12`. -/
theorem speed_one {d : ℕ} (hd : 0 < d) {V : Submodule ℝ (E 4)} (hB : toE moveB ∈ V) (u w : ℤ)
    {v : V} {x : ℝ} (h : IsLeast ((data d).cellValues V exH {pt u w} v) x) :
    x = 1 / 12 * ⟪(v : E 4), toE moveB⟫ ^ 2 := by
  obtain ⟨l, f, hl, rfl⟩ := h.1
  rw [cost_one hd, prob_eq hd, inner_B_eq hB hl]
  simp

/-- Two layers: the speed is `5 / 48`. -/
theorem speed_two {d : ℕ} (hd : 0 < d) {V : Submodule ℝ (E 4)} (hB : toE moveB ∈ V)
    {v : V} {x : ℝ} (h : IsLeast ((data d).cellValues V exH {pt 0 d, pt d 0} v) x) :
    x = 5 / 48 * ⟪(v : E 4), toE moveB⟫ ^ 2 := by
  have hd' : d ≠ 0 := hd.ne'
  have hne : pt 0 d ≠ pt d 0 := fun h => hd' (by have := (pt_inj.1 h).1; omega)
  have hcard : (({pt 0 d, pt d 0} : Finset (exH → ℤ)).card : ℝ) = 2 := by
    rw [card_pair hne]; norm_num
  refine le_antisymm ?_ ?_
  · -- the potential with `f₁ - f₀ = -⟨v, U⟩ - ⟨v, B⟩ / 2`
    let f : (exH → ℤ) → ℝ := fun y => if y = pt d 0 then
      -⟪(v : E 4), toE (moveU d)⟫ - ⟪(v : E 4), toE moveB⟫ / 2 else 0
    refine (h.2 ⟨v, f, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, rfl⟩).trans
      (le_of_eq ?_)
    have h1 : f (pt d 0) = -⟪(v : E 4), toE (moveU d)⟫ - ⟪(v : E 4), toE moveB⟫ / 2 :=
      ite_eq_left rfl
    have h0 : f (pt 0 d) = 0 := ite_eq_right hne
    rw [cost_two hd, prob_eq hd, hcard, h1, h0]
    ring
  · obtain ⟨l, f, hl, rfl⟩ := h.1
    rw [cost_two hd, prob_eq hd, hcard, ← inner_B_eq hB hl]
    nlinarith [sq_nonneg (⟪l, toE (moveU d)⟫ + f (pt d 0) - f (pt 0 d) + ⟪l, toE moveB⟫ / 2)]

end ReflectedFiber.Period
