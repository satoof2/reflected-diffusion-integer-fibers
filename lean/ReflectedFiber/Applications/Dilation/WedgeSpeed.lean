import ReflectedFiber.Applications.Dilation.Wedge

/-!
# A missing wedge at the boundary: the cell problem

`paper/arithmetic.tex`, "A missing wedge at the boundary". In a complete column of width `h` the
minimum of the cell problem is `(3 - 1 / h) / 24`; without bounded coordinates it is `1 / 8`, which is
the value at `1 / h = 0`.

* `speed_fixed`, `speed_wide`: the two cell problems.
* `Strips.fixedLabels`, `Strips.wideLabels`: the labels of constant and of diverging width.
* `Strips.exists_labels`: if `1 / h → ρ`, a tail of the family has labels for which every effective
  matrix satisfies `⟨C v, v⟩ = (3 - ρ) / 24 ⟨v, moveB⟩²`.
-/

noncomputable section

open Filter Finset Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Dilation.Wedge

variable {h : ℕ}

/-- The coordinates that are bounded when the width is. -/
def short : Finset (Fin 5) := {2, 3}

theorem mem_short {i : Fin 5} : i ∈ short ↔ i = 2 ∨ i = 3 := by simp [short]

/-- The label of the row `a`. -/
def row (h a : ℕ) : short → ℤ := fun i => if i.val = 2 then (a : ℤ) else (h : ℤ) - 1 - a

/-- The labels of a complete column. -/
def rows (h : ℕ) : Finset (short → ℤ) := (range h).image (row h)

theorem row_injective (h : ℕ) : Function.Injective (row h) := by
  intro a b e
  simpa [row] using congrFun e ⟨2, by simp [short]⟩

theorem card_rows (h : ℕ) : (rows h).card = h := by
  rw [rows, card_image_of_injective _ (row_injective h), card_range]

theorem prob_eq : data.prob = 1 / 12 := by
  rw [MoveData.prob, show data.s = 3 by decide]
  norm_num

theorem sum_moves (f : (Fin 5 → ℤ) → ℝ) :
    ∑ g ∈ data.moves, f g = f moveB + f moveU + f moveW := by
  change ∑ g ∈ ({moveB, moveU, moveW} : Finset _), f g = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

private theorem restr_B : restr short moveB = 0 := by
  funext ⟨i, hi⟩
  rw [mem_short] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem restr_W : restr short moveW = restr short moveU := by
  funext ⟨i, hi⟩
  rw [mem_short] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem row_add (h a : ℕ) : row h a + restr short moveU = row h (a + 1) := by
  funext ⟨i, hi⟩
  rw [mem_short] at hi
  rcases hi with rfl | rfl <;> simp [row, restr, moveU]
  ring

theorem inner_W (l : E 5) : ⟪l, toE moveW⟫ = ⟪l, toE moveB⟫ + ⟪l, toE moveU⟫ := by
  rw [← inner_add_right]
  congr 1
  ext i
  fin_cases i <;> norm_num [moveB, moveU, moveW]

private theorem sum_step (h : ℕ) (f : (short → ℤ) → ℝ) :
    ∑ y ∈ rows (h + 1) with y + restr short moveU ∈ rows (h + 1), f y =
      ∑ a ∈ range h, f (row (h + 1) a) := by
  rw [sum_filter, rows, sum_image (row_injective _).injOn, sum_range_succ]
  simp only [row_add, Finset.mem_image, (row_injective _).eq_iff, Finset.mem_range,
    exists_eq_right, Nat.add_lt_add_iff_right, lt_self_iff_false, ite_false, add_zero]
  exact sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)

/-- The cell functional of a complete column. -/
theorem cost_fixed (h : ℕ) (l : E 5) (f : (short → ℤ) → ℝ) :
    data.cellCost short (rows (h + 1)) l f =
      (h + 1 : ℝ) * ⟪l, toE moveB⟫ ^ 2 + ∑ a ∈ range h,
        ((⟪l, toE moveU⟫ + f (row (h + 1) (a + 1)) - f (row (h + 1) a)) ^ 2 +
          (⟪l, toE moveB⟫ + ⟪l, toE moveU⟫ + f (row (h + 1) (a + 1)) - f (row (h + 1) a)) ^ 2) := by
  rw [MoveData.cellCost, sum_moves, restr_B, restr_W, sum_step, sum_step, add_assoc,
    ← sum_add_distrib]
  congr 1
  · simp [card_rows]
  · exact sum_congr rfl fun a _ => by rw [row_add, inner_W]

/-- The cell functional without bounded coordinates. -/
theorem cost_wide (l : E 5) (f : ((∅ : Finset (Fin 5)) → ℤ) → ℝ) :
    data.cellCost ∅ {0} l f = ⟪l, toE moveB⟫ ^ 2 + ⟪l, toE moveU⟫ ^ 2 +
      (⟪l, toE moveB⟫ + ⟪l, toE moveU⟫) ^ 2 := by
  rw [MoveData.cellCost, sum_moves, sum_filter, sum_filter, sum_filter]
  simp [show ∀ g, restr (∅ : Finset (Fin 5)) g = 0 from fun _ => Subsingleton.elim _ _, inner_W]

theorem inner_B_eq {V : Submodule ℝ (E 5)} (hB : toE moveB ∈ V) {l : E 5} {v : V}
    (h : V.orthogonalProjectionOnto l = v) : ⟪l, toE moveB⟫ = ⟪(v : E 5), toE moveB⟫ := by
  rw [← h]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := V) ⟨_, hB⟩ l).symm

/-- **A complete column of width `h`**: the minimum is `(3 - 1 / h) / 24`, attained at a potential
with constant increments. -/
theorem speed_fixed (h0 : 0 < h) {V : Submodule ℝ (E 5)} (hB : toE moveB ∈ V) {v : V} {x : ℝ}
    (hx : IsLeast (data.cellValues V short (rows h) v) x) :
    x = (3 - (h : ℝ)⁻¹) / 24 * ⟪(v : E 5), toE moveB⟫ ^ 2 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have e : (3 - ((h + 1 : ℕ) : ℝ)⁻¹) / 24 * ⟪(v : E 5), toE moveB⟫ ^ 2 =
      1 / 12 / ((h + 1 : ℕ) : ℝ) * ((h + 1 : ℝ) * ⟪(v : E 5), toE moveB⟫ ^ 2 +
        h * (⟪(v : E 5), toE moveB⟫ ^ 2 / 2)) := by
    push_cast
    field_simp
    ring
  rw [Nat.succ_eq_add_one, e]
  refine le_antisymm ?_ ?_
  · let c : ℝ := -⟪(v : E 5), toE moveU⟫ - ⟪(v : E 5), toE moveB⟫ / 2
    let f : (short → ℤ) → ℝ := fun y => c * y ⟨2, by simp [short]⟩
    refine (hx.2 ⟨v, f, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, rfl⟩).trans
      (le_of_eq ?_)
    have hf (a : ℕ) : f (row (h + 1) a) = c * a := by simp [f, row]
    rw [cost_fixed, prob_eq, card_rows]
    congr 2
    rw [sum_congr rfl fun a _ => show _ = ⟪(v : E 5), toE moveB⟫ ^ 2 / 2 by
      rw [hf, hf]; push_cast; simp only [c]; ring]
    simp
  · obtain ⟨l, f, hl, rfl⟩ := hx.1
    rw [cost_fixed, prob_eq, card_rows, ← inner_B_eq hB hl]
    gcongr
    have : (h : ℝ) * (⟪l, toE moveB⟫ ^ 2 / 2) = ∑ _a ∈ range h, ⟪l, toE moveB⟫ ^ 2 / 2 := by simp
    rw [this]
    refine sum_le_sum fun a _ => ?_
    nlinarith [sq_nonneg (2 * (⟪l, toE moveU⟫ + f (row (h + 1) (a + 1)) - f (row (h + 1) a)) +
      ⟪l, toE moveB⟫)]

/-- **Diverging width**: the minimum is `1 / 8 = 3 / 24`. -/
theorem speed_wide {V : Submodule ℝ (E 5)} (hB : toE moveB ∈ V)
    (hV : ∀ v : V, ∃ s : ℝ, s • toE moveB = (v : E 5)) {v : V} {x : ℝ}
    (hx : IsLeast (data.cellValues V ∅ {0} v) x) :
    x = 3 / 24 * ⟪(v : E 5), toE moveB⟫ ^ 2 := by
  refine le_antisymm ?_ ?_
  · -- a multiplier orthogonal to `V`
    let p : E 5 := toE moveU + (3 : ℝ)⁻¹ • toE moveB
    have pB : ⟪p, toE moveB⟫ = 0 := by
      simp [p, moveB, moveU, PiLp.inner_apply, Fin.sum_univ_five]; norm_num
    have pU : ⟪p, toE moveU⟫ = 8 / 3 := by
      simp [p, moveB, moveU, PiLp.inner_apply, Fin.sum_univ_five]; norm_num
    let c : ℝ := (-⟪(v : E 5), toE moveB⟫ / 2 - ⟪(v : E 5), toE moveU⟫) * (3 / 8)
    have hp : V.orthogonalProjectionOnto ((v : E 5) + c • p) = v := by
      rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V) (v := p)).2, smul_zero, add_zero]
      refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
      obtain ⟨s, hs⟩ := hV ⟨u, hu⟩
      rw [← show s • toE moveB = u from hs, real_inner_smul_right, pB, mul_zero]
    refine (hx.2 ⟨_, 0, hp, rfl⟩).trans (le_of_eq ?_)
    rw [cost_wide, prob_eq, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, pB, pU]
    simp only [c, Finset.card_singleton, Nat.cast_one]
    ring
  · obtain ⟨l, f, hl, rfl⟩ := hx.1
    rw [cost_wide, prob_eq, ← inner_B_eq hB hl]
    simp only [Finset.card_singleton, Nat.cast_one]
    nlinarith [sq_nonneg (2 * ⟪l, toE moveU⟫ + ⟪l, toE moveB⟫)]

/-! ### Labels -/

variable (G : Strips)

/-- The strips from index `k₀` on. -/
def Strips.tail (k₀ : ℕ) : Strips where
  len k := G.len (k + k₀)
  wid k := G.wid (k + k₀)
  off k := G.off (k + k₀)
  len_pos _ := G.len_pos _
  wid_pos _ := G.wid_pos _
  off_lt _ := G.off_lt _
  tendsto_len := (tendsto_add_atTop_iff_nat k₀).2 G.tendsto_len
  thin := (tendsto_add_atTop_iff_nat (f := fun k => (G.wid k : ℝ) / G.len k) k₀).2 G.thin

variable {G}

theorem Strips.le_coordMax {k j a : ℕ} (hj : j < G.len k) (ha : a < G.wid k)
    (haj : a ≤ j + G.off k) (i : Fin 5) :
    vec (G.len k) (G.wid k) (G.off k) j a i ≤ G.family.coordMax k i :=
  Finset.le_sup' (fun z : G.family.State k => z.1 i)
    (Finset.mem_univ (α := G.family.State k) (state hj ha haj))

private theorem tendsto_len' (G : Strips) : Tendsto (fun k => (G.len k : ℤ) - 1) atTop atTop :=
  tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.comp G.tendsto_len)

private theorem diverging_long (G : Strips) {i : Fin 5} (hi : i ∉ short) :
    Tendsto (fun k => G.family.coordMax k i) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_len' G)
  have hL := G.len_pos k
  have hw := G.wid_pos k
  have h1 := G.le_coordMax (Nat.sub_lt hL one_pos) hw (Nat.zero_le _) i
  have h2 := G.le_coordMax hL hw (Nat.zero_le _) i
  fin_cases i <;> simp [short, vec] at hi h1 h2 ⊢ <;> omega

/-- The labels of constant width. -/
def Strips.fixedLabels (hw : ∀ k, G.wid k = h) (hle : ∀ k, G.wid k ≤ G.len k) :
    BoundedLabels G.family where
  H := short
  bounded i hi := by
    refine ⟨h, fun k => Finset.sup'_le _ _ fun z _ => ?_⟩
    obtain ⟨⟨h0, h1, h2, h3, h4⟩, e1, e2, e3⟩ := mem_fiber.1 z.2
    have := hw k
    rw [mem_short] at hi
    rcases hi with rfl | rfl <;> omega
  diverging i hi := diverging_long G hi
  Y := rows h
  shift := 0
  image_eq k := by
    classical
    ext f
    simp only [Pi.zero_apply, add_zero, Finset.image_id', Finset.mem_image, Finset.mem_univ,
      true_and, rows, Finset.mem_range]
    have hr {j a : ℕ} (hj : j < G.len k) (ha : a < G.wid k) (haj : a ≤ j + G.off k) :
        restr short (state hj ha haj).1 = row h a := by
      funext ⟨i, hi⟩
      rw [mem_short] at hi
      rcases hi with rfl | rfl <;> simp [row, restr, state, vec, hw k]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨j, a, hj, ha, haj, rfl⟩ := exists_state z
      exact ⟨a, hw k ▸ ha, (hr hj ha haj).symm⟩
    · rintro ⟨a, ha, rfl⟩
      have h1 := hle k
      have h2 := hw k
      have h3 := G.len_pos k
      exact ⟨state (j := G.len k - 1) (a := a) (by omega) (by omega) (by omega), hr _ _ _⟩

/-- No bounded coordinate for diverging width. -/
def Strips.wideLabels (hw : Tendsto G.wid atTop atTop) (hle : ∀ k, G.wid k ≤ G.len k) :
    BoundedLabels G.family where
  H := ∅
  bounded := by simp
  diverging i _ := by
    by_cases hi : i ∈ short
    · refine tendsto_atTop_mono (fun k => ?_)
        (tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.comp hw))
      have h1 := G.len_pos k
      have h2 := G.wid_pos k
      have h3 := hle k
      have h4 := G.le_coordMax (k := k) (j := G.len k - 1) (a := G.wid k - 1) (by omega) (by omega)
        (by omega) i
      have h5 := G.le_coordMax h1 h2 (Nat.zero_le _) i
      rw [mem_short] at hi
      rcases hi with rfl | rfl <;> simp [vec] at h4 h5 ⊢ <;> omega
    · exact diverging_long G hi
  Y := {0}
  shift := 0
  image_eq k := by
    classical
    ext f
    simp [Subsingleton.elim f 0, show ∀ z : G.family.State k, restr ∅ z.1 = 0 from
      fun _ => Subsingleton.elim _ _]

/-- **The effective matrix.** If `1 / h → ρ`, then `D = (3 - ρ) / 24` in the direction of the strip.
For `ρ > 0` the width is eventually constant, for `ρ = 0` it diverges. -/
theorem Strips.exists_labels (G : Strips) {ρ : ℝ}
    (hρ : Tendsto (fun k => (G.wid k : ℝ)⁻¹) atTop (𝓝 ρ)) :
    ∃ (k₀ : ℕ) (Λ : BoundedLabels (G.tail k₀).family), ∀ C, IsEffective (G.tail k₀).limit Λ C →
      ∀ v : (G.tail k₀).limit.V,
        ⟪C v, v⟫ = (3 - ρ) / 24 * ⟪v, (⟨_, (G.tail k₀).moveB_mem⟩ : (G.tail k₀).limit.V)⟫ ^ 2 := by
  have h0 : 0 ≤ ρ := ge_of_tendsto' hρ fun k => by positivity
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 G.eventually_le
  rcases h0.eq_or_lt with rfl | hpos
  · have hw : Tendsto G.wid atTop atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      have h1 : Tendsto (fun k => (G.wid k : ℝ)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hρ, .of_forall fun k =>
          mem_Ioi.2 (inv_pos.2 (Nat.cast_pos.2 (G.wid_pos k)))⟩
      simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h1
    refine ⟨k₁, Strips.wideLabels (G := G.tail k₁) ((tendsto_add_atTop_iff_nat k₁).2 hw)
      (fun k => hk₁ _ (Nat.le_add_left _ _)), fun C hC v => ?_⟩
    rw [sub_zero]
    exact speed_wide (G.tail k₁).moveB_mem
      (fun v => (Strips.exists_smul _ v).imp fun s hs => congrArg Subtype.val hs) (hC.formula v)
  · -- a convergent sequence of integers is eventually constant
    have h1 : Tendsto (fun k => (G.wid k : ℝ)) atTop (𝓝 ρ⁻¹) := by
      simpa using hρ.inv₀ hpos.ne'
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h1 (1 / 2) (by norm_num))
    have hc (k : ℕ) (hk : k₂ ≤ k) : G.wid k = G.wid k₂ := by
      have h2 := dist_triangle_right (G.wid k : ℝ) (G.wid k₂) ρ⁻¹
      have h3 := hk₂ k hk
      have h4 := hk₂ k₂ le_rfl
      rw [Real.dist_eq] at h2
      have h5 : |((G.wid k : ℤ) - G.wid k₂ : ℤ)| < 1 := by
        have : |((G.wid k : ℝ) - G.wid k₂)| < 1 := by linarith
        exact_mod_cast this
      have := Int.abs_lt_one_iff.1 h5
      omega
    have hρ' : ρ = (G.wid k₂ : ℝ)⁻¹ := tendsto_nhds_unique hρ
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k₂, fun k hk => by dsimp only; rw [hc k hk]⟩))
    refine ⟨max k₁ k₂, Strips.fixedLabels (G := G.tail (max k₁ k₂)) (h := G.wid k₂)
      (fun k => hc _ (by omega)) (fun k => hk₁ _ (by omega)), fun C hC v => ?_⟩
    rw [hρ']
    exact speed_fixed (G.wid_pos k₂) (G.tail _).moveB_mem (hC.formula v)

end ReflectedFiber.Dilation.Wedge
