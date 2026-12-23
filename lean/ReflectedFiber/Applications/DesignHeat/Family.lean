import ReflectedFiber.Applications.DesignHeat.Reindex
import ReflectedFiber.Applications.DesignHeat.Heat
import ReflectedFiber.Applications.DesignLattice
import ReflectedFiber.Applications.Multiplicity.LimitBody
import ReflectedFiber.Consequences.NoCutoff

/-!
# The four-factor designs on the clock `N²`

`paper/special.tex`, Chapter "A five-dimensional design constant", §1. The family consists of the
strength-two designs with four binary factors and `N = 4 λ` runs, `λ = k + 2`, with the twenty quartic
moves. The time scale is `N²`.

* `family`, `mixTime_family`: the family and its mixing time, which is that of the walk on `Design`.
* `lim`: the scaling limit, with body `{x ≥ 0 : A x = A q} - q` for `q = 1/16`.
* `contrast`: the coordinates `y = Uᵀ v`; `coe_contrast_symm` is `v = U y / 16`.
* `contrast_state`: on states `y = z / n` with `n = N/8`.
* `body_eq`: the body in these coordinates is `K5`.
* `effective_eq`, `contrast_speed`: the coefficient `2/5` in the table metric and `32/5` in `y`.
-/

noncomputable section

namespace ReflectedFiber.DesignHeat

open Finset FiberMix FiberMix.Walsh Filter Topology Metric Set
open ReflectedFiber.Multiplicity.LimitBody (rowSum rowSum_add rowSum_sub rowSum_smul rowSum_state
  exists_state_near body)
open ReflectedFiber.Columns ReflectedFiber.Consequences
open scoped RealInnerProductSpace

/-! ### The family -/

/-- Labels of the sixteen cells. -/
abbrev cell : Fin (Fintype.card (Sign 4)) ≃ Sign 4 := (Fintype.equivFin _).symm

/-- Labels of the constraints. -/
abbrev con : Fin (Fintype.card (Row 4)) ≃ Row 4 := (Fintype.equivFin _).symm

/-- The dimension of the table space. -/
abbrev cells : ℕ := Fintype.card (Sign 4)

/-- The balance matrix with the twenty quartic moves. -/
abbrev moveData : MoveData (Fintype.card (Row 4)) cells :=
  MoveData.ofMoves (mat cell con (balanceMatrix 4)) (moves oaMoves cell con)

/-- The design with `λ = k + 2` as a slice. -/
abbrev design (k : ℕ) : Slice (balanceMatrix 4) oaMoves := oaSlice (k + 2) (by omega)

/-- **The family of designs**, `N = 4 λ`, `λ = k + 2`. -/
def family : FiberFamily moveData where
  scale k := 4 * (k + 2)
  scale_pos k := by positivity
  tendsto_scale := (tendsto_add_atTop_nat 2).const_mul_atTop' (by norm_num)
  rhs k := (fiber cell con (design k)).rhs
  finite k := (fiber cell con (design k)).finite
  nonempty k := (fiber cell con (design k)).nonempty
  preconnected k := (fiber cell con (design k)).preconnected

theorem scale_family (k : ℕ) : (family.scale k : ℝ) = 4 * ((k + 2 : ℕ) : ℝ) := by
  simp [family]

theorem rhs_family (k : ℕ) (r) :
    family.rhs k r = if (con r).1 = ∅ then 4 * ((k + 2 : ℕ) : ℤ) else 0 := rfl

/-- The mixing time of the family is that of the walk on the designs. -/
theorem mixTime_family (k : ℕ) (ε : ℝ) : family.mixTime k ε = sliceTime (design k) ε :=
  (FiberFamily.mixTime_single family k ε).symm.trans (mixTime_fiber cell con (design k) ε)

/-- Each directed proposal has probability `1/80`. -/
theorem prob_eq : moveData.prob = 1 / 80 := by
  have h : moveData.s = 20 := (card_moves oaMoves cell con).trans card_oaMoves
  rw [MoveData.prob, h]
  norm_num

/-! ### The strict point `1/16` -/

/-- The uniform proportion vector. -/
def center : E cells := WithLp.toLp 2 fun _ => 1 / 16

theorem center_apply (j) : center j = 1 / 16 := rfl

theorem A_apply (r j) : moveData.A r j = chi (con r).1 (cell j) := rfl

theorem rowSum_eq (x : E cells) (r) :
    rowSum moveData x r = ∑ s, (chi (con r).1 s : ℝ) * x (cell.symm s) := by
  rw [rowSum, ← cell.sum_comp]
  simp [A_apply]

theorem rowSum_center (r) : rowSum moveData center r = if (con r).1 = ∅ then 1 else 0 := by
  rw [rowSum_eq]
  simp only [center_apply, ← sum_mul]
  split_ifs with h
  · rw [h]; simp
  · have h1 := sum_chi (Finset.nonempty_iff_ne_empty.2 h)
    have h2 : ∑ s, (chi (con r).1 s : ℝ) = 0 := by exact_mod_cast h1
    rw [h2, zero_mul]

theorem rhs_div_scale (k : ℕ) (r) :
    (family.rhs k r : ℝ) / family.scale k = rowSum moveData center r := by
  rw [rowSum_center, rhs_family, scale_family]
  split_ifs
  · push_cast
    exact div_self (by positivity)
  · simp

theorem positivePoint : PositivePoint family :=
  ⟨1 / 16, by norm_num, .of_forall fun k => ⟨center, fun _ => le_rfl, fun r =>
    (rhs_div_scale k r).symm⟩⟩

/-! ### The scaling limit -/

theorem sum_eq_one {x : E cells} (hx : x ∈ body moveData center) : ∑ j, x j = 1 := by
  let r := con.symm ⟨∅, by simp⟩
  have hr : (con r).1 = ∅ := by simp [r]
  have h := hx.2 r
  rw [rowSum_center, ite_eq_left hr, rowSum] at h
  simpa [A_apply, hr] using h

theorem norm_le_one {x : E cells} (hx : x ∈ body moveData center) : ‖x‖ ≤ 1 := by
  refine (Multiplicity.LimitBody.norm_le_sum_abs x).trans (le_of_eq ?_)
  rw [← sum_eq_one hx]
  exact sum_congr rfl fun j _ => abs_of_nonneg (hx.1 j)

theorem center_mem : center ∈ body moveData center :=
  ⟨fun j => by rw [center_apply]; norm_num, fun _ => rfl⟩

theorem isCompact_table : IsCompact (body moveData center) := by
  refine isCompact_of_isClosed_isBounded ?_
    (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => norm_le_one hx⟩)
  simp only [body, rowSum, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))

theorem state_mem (k : ℕ) (z : family.State k) :
    (family.scale k : ℝ)⁻¹ • toE z.1 ∈ body moveData center := by
  refine ⟨fun j => ?_, fun r => ?_⟩
  · have h1 : (0 : ℝ) ≤ z.1 j := by exact_mod_cast z.2.1 j
    simpa using mul_nonneg (inv_nonneg.2 (family.scale_cast_pos k).le) h1
  · rw [rowSum_state, rhs_div_scale]

/-- Every point of the body is a limit of states, uniformly: interpolate toward the center, then
round in the kernel lattice. -/
theorem eventually_near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ x ∈ body moveData center,
    ∃ z : family.State k, dist ((family.scale k : ℝ)⁻¹ • toE z.1) x < ε := by
  obtain ⟨R, hR0, hR⟩ := exists_state_near moveData
  set s : ℝ := min 1 (ε / 4)
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ ε / 4 := min_le_right _ _
  have h0 := (tendsto_scale_real (F := family)).const_div_atTop R
  filter_upwards [h0.eventually_lt_const (show 0 < s / 16 by positivity),
    h0.eventually_lt_const (show 0 < ε / 4 by positivity)] with k h1 h2 x hx
  let y := (1 - s) • x + s • center
  obtain ⟨z, hz⟩ := hR family k y (fun j => by
      have h3 := mul_nonneg (sub_nonneg.2 hs1) (hx.1 j)
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, center_apply]
      linarith) fun r => by
    rw [rhs_div_scale]
    simp only [y]
    rw [rowSum_add, rowSum_smul, rowSum_smul, hx.2]
    ring
  refine ⟨z, ?_⟩
  have h3 : dist y x ≤ s * 2 := by
    have e : y - x = s • (center - x) := by simp only [y]; module
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hs0.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hs0.le
    linarith [norm_le_one hx, norm_le_one center_mem]
  have := dist_triangle ((family.scale k : ℝ)⁻¹ • toE z.1) y x
  linarith

theorem table_nontrivial : (body moveData center).Nontrivial := by
  obtain ⟨g, hg⟩ := moveData.moves_nonempty
  have hg0 : toE g ≠ 0 := fun h0 => moveData.ne_zero g hg <| funext fun j => by
    have := congrArg (fun x : E cells => x j) h0
    simpa using this
  have hgA (r) : rowSum moveData (toE g) r = 0 := by
    have := congrFun (moveData.mulVec_eq_zero g hg) r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    simp only [rowSum, toE_apply]
    exact_mod_cast this
  have hN : 0 < ‖toE g‖ := norm_pos_iff.2 hg0
  refine ⟨center, center_mem, center + (1 / 16 / ‖toE g‖) • toE g, ⟨fun j => ?_, fun r => ?_⟩,
    fun he => ?_⟩
  · have h1 := (abs_le.1 (PiLp.norm_apply_le (toE g) j)).1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / 16 / ‖toE g‖ by positivity)
    have h3 : 1 / 16 / ‖toE g‖ * -‖toE g‖ = -(1 / 16) := by field_simp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, center_apply]
    linarith
  · rw [rowSum_add, rowSum_smul, hgA, mul_zero, add_zero]
  · have h1 : (1 / 16 / ‖toE g‖) • toE g = 0 := by simpa using he.symm
    exact (smul_ne_zero (show 1 / 16 / ‖toE g‖ ≠ 0 by positivity) hg0) h1

/-- The state nearest to the uniform proportions. -/
theorem exists_base (k : ℕ) : ∃ z : family.State k, ∀ w : family.State k,
    dist ((family.scale k : ℝ)⁻¹ • toE z.1) center ≤
      dist ((family.scale k : ℝ)⁻¹ • toE w.1) center :=
  Finite.exists_min fun z : family.State k => dist ((family.scale k : ℝ)⁻¹ • toE z.1) center

/-- **The scaling limit of the designs**, centered at the uniform proportions. -/
def lim : ScalingLimit family where
  base k := (exists_base k).choose
  K := (fun x => x - center) '' body moveData center
  isCompact := isCompact_table.image (by fun_prop)
  nontrivial := table_nontrivial.image sub_left_injective
  tendsto_hausdorffEDist := by
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨ε, hε0, hεe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
    have hε : 0 < ε := by simpa using hεe.1
    filter_upwards [eventually_near (half_pos hε)] with k h2
    have h0 : dist ((family.scale k : ℝ)⁻¹ • toE (exists_base k).choose.1) center < ε / 2 := by
      obtain ⟨z, hz⟩ := h2 center center_mem
      exact ((exists_base k).choose_spec z).trans_lt hz
    have key (z : family.State k) (x : E cells)
        (hd : dist ((family.scale k : ℝ)⁻¹ • toE z.1) x < ε / 2) :
        edist ((family.scale k : ℝ)⁻¹ • (toE z.1 - toE (exists_base k).choose.1)) (x - center) ≤
          ENNReal.ofReal ε := by
      rw [edist_dist, smul_sub]
      refine ENNReal.ofReal_le_ofReal ((dist_sub_sub_le _ _ _ _).trans ?_)
      linarith
    refine le_trans (hausdorffEDist_le_of_mem_edist ?_ ?_) hεe.2.le
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, mem_image_of_mem _ (state_mem k z), key z _ (by rw [dist_self]; positivity)⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hd⟩ := h2 x hx
      exact ⟨_, ⟨z, rfl⟩, by rw [edist_comm]; exact key z x hd⟩

theorem tendsto_coordMax (i : Fin cells) : Tendsto (fun k => family.coordMax k i) atTop atTop := by
  have hlin : Tendsto (fun k => (family.scale k : ℝ) * (1 / 32)) atTop atTop :=
    (tendsto_scale_real (F := family)).atTop_mul_const (by norm_num)
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_near (show (0 : ℝ) < 1 / 32 by norm_num),
    hlin.eventually_ge_atTop (B : ℝ)] with k hk hB
  obtain ⟨z, hz⟩ := hk center center_mem
  have h1 := (PiLp.norm_apply_le ((family.scale k : ℝ)⁻¹ • toE z.1 - center) i).trans_lt
    (by rw [← dist_eq_norm]; exact hz)
  rw [Real.norm_eq_abs] at h1
  have h2 := (abs_lt.1 h1).1
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply, center_apply] at h2
  have hL := family.scale_cast_pos k
  have h3 : 1 / 32 < (family.scale k : ℝ)⁻¹ * (z.1 i : ℝ) := by linarith
  rw [inv_mul_eq_div, lt_div_iff₀ hL] at h3
  have h4 : (B : ℝ) ≤ z.1 i := by linarith
  have h5 : B ≤ z.1 i := by exact_mod_cast h4
  exact h5.trans (Finset.le_sup' (fun z : family.State k => z.1 i) (Finset.mem_univ z))

/-- No coordinate stays bounded. -/
def labels : BoundedLabels family where
  H := ∅
  bounded i hi := absurd hi (Finset.notMem_empty i)
  diverging i _ := tendsto_coordMax i
  Y := {0}
  shift := 0
  image_eq k := by
    classical
    have hsub : Subsingleton (((∅ : Finset (Fin cells)) : Type) → ℤ) :=
      ⟨fun f g => funext fun i => absurd i.2 (Finset.notMem_empty i.1)⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨z⟩ : Nonempty (family.State k) := (family.nonempty k).to_subtype
    exact ⟨fun _ => ⟨0, rfl, Subsingleton.elim _ _⟩, fun _ => ⟨z, Subsingleton.elim _ _⟩⟩

/-! ### Contrast coordinates -/

/-- The character matrix `U` with real entries. -/
def UR (s : Sign 4) (i : Fin 5) : ℝ := OACoset.U s i

theorem UR_orthogonal (i j : Fin 5) : ∑ s, UR s i * UR s j = if i = j then 16 else 0 := by
  have h := sum_chi_mul (OACoset.Aset i) (OACoset.Aset j)
  simp only [OACoset.Aset_injective.eq_iff] at h
  have h' : ∑ s, OACoset.U s i * OACoset.U s j = if i = j then 16 else 0 := h
  simp only [UR]
  exact_mod_cast h'

/-- The contrast `Uᵀ v`. -/
def contr (v : E cells) (i : Fin 5) : ℝ := ∑ s, UR s i * v (cell.symm s)

theorem mem_V {v : E cells} : v ∈ lim.V ↔ ∀ r, rowSum moveData v r = 0 :=
  mem_V_iff_of_positive lim positivePoint v

/-- Walsh inversion on the kernel: `v = U Uᵀ v / 16`. -/
theorem inversion_V {v : E cells} (hv : v ∈ lim.V) (s : Sign 4) :
    v (cell.symm s) = (∑ i, UR s i * contr v i) / 16 := by
  have h1 : ∑ A : Finset (Fin 4), (chi A s : ℝ) * ∑ t, (chi A t : ℝ) * v (cell.symm t) =
      16 * v (cell.symm s) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul]
    rw [sum_eq_single s]
    · have h := sum_chi_mul_chi_sign s s
      rw [ite_eq_left rfl] at h
      congr 1
      exact_mod_cast h
    · intro t _ hts
      have h := sum_chi_mul_chi_sign s t
      rw [ite_eq_right hts.symm] at h
      have h' : ∑ A : Finset (Fin 4), (chi A s : ℝ) * (chi A t : ℝ) = 0 := by exact_mod_cast h
      rw [h', zero_mul]
    · simp
  have h2 : ∑ A : Finset (Fin 4), (chi A s : ℝ) * ∑ t, (chi A t : ℝ) * v (cell.symm t) =
      ∑ i, UR s i * contr v i := by
    rw [← sum_filter_add_sum_filter_not univ fun A : Finset (Fin 4) => A.card ≤ 2,
      sum_eq_zero, zero_add, OACoset.filter_high_eq,
      sum_image fun _ _ _ _ h => OACoset.Aset_injective h]
    · rfl
    · intro A hA
      have hA := (Finset.mem_filter.1 hA).2
      have h3 := mem_V.1 hv (con.symm ⟨A, hA⟩)
      rw [rowSum_eq, Equiv.apply_symm_apply] at h3
      rw [h3, mul_zero]
  rw [← h2, h1]
  ring

/-- `U y / 16`. -/
def table (y : E 5) : E cells := WithLp.toLp 2 fun j => (∑ i, UR (cell j) i * y i) / 16

theorem table_mem (y : E 5) : table y ∈ lim.V := by
  rw [mem_V]
  intro r
  rw [rowSum_eq]
  simp only [table, Equiv.apply_symm_apply, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm, sum_eq_zero, zero_div]
  intro i _
  have h := sum_chi_mul (con r).1 (OACoset.Aset i)
  rw [ite_eq_right (OACoset.Aset_ne_of_card_le (con r).2 i)] at h
  have h' : ∑ s, (chi (con r).1 s : ℝ) * UR s i = 0 := by
    simp only [UR, OACoset.U]; exact_mod_cast h
  simp only [← mul_assoc, ← sum_mul, h', zero_mul]

theorem contr_table (y : E 5) (i : Fin 5) : contr (table y) i = y i := by
  simp only [contr, table, Equiv.apply_symm_apply, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, UR_orthogonal, ite_mul, zero_mul, sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- **The contrast coordinates** `y = Uᵀ v` on the tangent space. -/
def contrast : lim.V ≃L[ℝ] E 5 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => WithLp.toLp 2 (contr v)
    invFun := fun y => ⟨table y, table_mem y⟩
    map_add' := fun v w => by ext i; simp [contr, mul_add, sum_add_distrib]
    map_smul' := fun c v => by
      ext i
      simp only [contr, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    left_inv := fun v => by
      ext j
      have h := inversion_V v.2 (cell j)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    right_inv := fun y => by ext i; exact contr_table y i }

theorem contrast_apply (v : lim.V) (i : Fin 5) :
    contrast v i = ∑ s, (OACoset.U s i : ℝ) * (v : E cells) (cell.symm s) := rfl

/-- **The centered proportions are `U y / 16`.** -/
theorem coe_contrast_symm (y : E 5) (s : Sign 4) :
    (contrast.symm y : E cells) (cell.symm s) = (∑ i, (OACoset.U s i : ℝ) * y i) / 16 := by
  change (∑ i, UR (cell (cell.symm s)) i * y i) / 16 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- `UᵀU = 16 I`: lengths in the table are a quarter of those in `y`. -/
theorem inner_contrast (v w : lim.V) : ⟪contrast v, contrast w⟫ = 16 * ⟪v, w⟫ := by
  have h1 : ⟪v, w⟫ = ∑ s, (v : E cells) (cell.symm s) * (w : E cells) (cell.symm s) := by
    rw [Submodule.coe_inner, PiLp.inner_apply, ← cell.sum_comp]
    simp [mul_comm]
  have h2 : ⟪contrast v, contrast w⟫ = ∑ i, contr v i * contr w i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]
  have h3 (s : Sign 4) : (v : E cells) (cell.symm s) * (w : E cells) (cell.symm s) =
      (∑ i, contr v i * (UR s i * (w : E cells) (cell.symm s))) / 16 := by
    rw [inversion_V v.2 s, div_mul_eq_mul_div, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [h3, ← sum_div]
  rw [sum_comm]
  simp only [← mul_sum]
  change _ = 16 * ((∑ i, contr v i * contr w i) / 16)
  ring

/-- **From counts to contrast coordinates.** A design `x` with lattice coordinates `z` has
`y = z / n`, `n = N/8 = λ/2`; in the notation of `DesignLattice.design_four_cosets`, `z = y'/2`. -/
theorem contrast_state (k : ℕ) (x : Design 4 ((k + 2 : ℕ) : ℤ)) (i : Fin 5) :
    ∑ s, (OACoset.U s i : ℝ) * ((x.1 s : ℝ) / family.scale k - 1 / 16) =
      (((oaValidEquiv _ x).1 i : ℝ) / 2) / ((family.scale k : ℝ) / 8) := by
  have h1 := UR_orthogonal
  have hx (s : Sign 4) : (x.1 s : ℝ) = (((k + 2 : ℕ) : ℝ) / 2 + ∑ j, (OACoset.U s j : ℝ) *
      (((oaValidEquiv _ x).1 j : ℝ) / 2)) / 2 := by
    have h := (DesignLattice.design_four_cosets _ x).1 s
    rwa [Int.cast_natCast (R := ℝ) (k + 2)] at h
  have hL := family.scale_cast_pos k
  rw [scale_family] at hL ⊢
  have h2 (s : Sign 4) : (OACoset.U s i : ℝ) * ((x.1 s : ℝ) / (4 * ((k + 2 : ℕ) : ℝ)) - 1 / 16) =
      (∑ j, (UR s i * UR s j) * ((oaValidEquiv _ x).1 j : ℝ)) / (16 * ((k + 2 : ℕ) : ℝ)) := by
    have h3 : ∑ j, (UR s i * UR s j) * ((oaValidEquiv _ x).1 j : ℝ) =
        2 * (OACoset.U s i : ℝ) * ∑ j, (OACoset.U s j : ℝ) *
          (((oaValidEquiv _ x).1 j : ℝ) / 2) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp only [UR]; ring
    rw [h3, hx s]
    have : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [h2, ← sum_div]
  rw [sum_comm]
  simp only [← sum_mul, h1, ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
  have : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### The body -/

/-- The sign vectors with product one are the rows of `U`. -/
theorem isSign_iff (u : Fin 5 → ℝ) : IsSign u ↔ ∃ s, UR s = u := by
  constructor
  · rintro ⟨h1, h2⟩
    let N : Finset (Fin 5) := univ.filter fun i => u i = -1
    have hu (i : Fin 5) : u i = if i ∈ N then -1 else 1 := by
      rcases h1 i with h | h <;> simp [N, h]
    have hN : Even N.card := by
      have h3 : ∏ i, u i = (-1) ^ N.card := by
        simp only [hu, prod_ite, prod_const, one_pow, mul_one]
        congr 2
        ext i; simp
      rw [h2] at h3
      exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1) |>.1 h3.symm
    obtain ⟨s, hs⟩ := OACoset.exists_negSet_eq hN
    refine ⟨s, funext fun i => ?_⟩
    rw [UR, OACoset.U_eq_row, hs, OACoset.row, hu i]
    split_ifs <;> simp
  · rintro ⟨s, rfl⟩
    constructor
    · intro i
      rcases chi_eq_one_or (OACoset.Aset i) s with h | h
      · exact .inl (by rw [UR, OACoset.U, h]; simp)
      · exact .inr (by rw [UR, OACoset.U, h]; simp)
    · have h : ∏ i, OACoset.U s i = 1 := by revert s; decide
      simp only [UR]
      exact_mod_cast h

/-- **The limit body in contrast coordinates is `K₅`.** -/
theorem body_eq : Neumann.chart contrast 0 ⁻¹' K5 = lim.body := by
  ext v
  rw [Set.mem_preimage, Neumann.chart_apply, zero_add]
  have h1 (s : Sign 4) : (v : E cells) (cell.symm s) = (∑ i, UR s i * contrast v i) / 16 :=
    inversion_V v.2 s
  have h2 : contrast v ∈ K5 ↔ ∀ s, -(1 / 16) ≤ (v : E cells) (cell.symm s) := by
    constructor
    · intro h s
      have := h (UR s) ((isSign_iff _).2 ⟨s, rfl⟩)
      rw [h1]; linarith
    · intro h u hu
      obtain ⟨s, rfl⟩ := (isSign_iff u).1 hu
      have := h s
      rw [h1] at this; linarith
  rw [h2]
  constructor
  · intro h
    refine ⟨(v : E cells) + center, ⟨fun j => ?_, fun r => ?_⟩, add_sub_cancel_right _ _⟩
    · have := h (cell j)
      rw [Equiv.symm_apply_apply] at this
      rw [PiLp.add_apply, center_apply]; linarith
    · rw [rowSum_add, mem_V.1 v.2 r, zero_add]
  · rintro ⟨x, hx, hxv⟩ s
    have h3 := hx.1 (cell.symm s)
    have hxv : x - center = v := hxv
    rw [← hxv, PiLp.sub_apply, center_apply]
    linarith

/-! ### The effective matrix -/

theorem inner_move (v : lim.V) (q : OAIdx) : ⟪(v : E cells), toE (vec cell (oaMoveOf q))⟫ =
    (contrast v q.1.1.1 + sgn q.2 * contrast v q.1.1.2) / 2 := by
  have h1 : ⟪(v : E cells), toE (vec cell (oaMoveOf q))⟫ =
      ∑ s, (v : E cells) (cell.symm s) * (oaMoveOf q s : ℝ) := by
    rw [PiLp.inner_apply, ← cell.sum_comp]
    simp [vec, mul_comm]
  rw [h1, contrast_apply, contrast_apply, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun s _ => ?_
  have h2 := two_mul_oaMove q.1.1.1 q.1.1.2 q.2 s
  rw [← U_eq_oaCol, ← U_eq_oaCol] at h2
  have h3 : (2 : ℝ) * (oaMoveOf q s : ℝ) = (OACoset.U s q.1.1.1 : ℝ) +
      sgn q.2 * (OACoset.U s q.1.1.2 : ℝ) := by exact_mod_cast h2
  linear_combination (v : E cells) (cell.symm s) / 2 * h3

/-- The sum over the ten pairs and two signs: `∑ (e_i ± e_j)(e_i ± e_j)ᵀ = 8 I`. -/
theorem sum_pairs (a b : Fin 5 → ℝ) :
    ∑ q : OAIdx, (a q.1.1.1 + sgn q.2 * a q.1.1.2) * (b q.1.1.1 + sgn q.2 * b q.1.1.2) =
      8 * ∑ i, a i * b i := by
  rw [Fintype.sum_prod_type]
  have h (p : {p : Fin 5 × Fin 5 // p.1 < p.2}) :
      ∑ e : Bool, (a p.1.1 + sgn e * a p.1.2) * (b p.1.1 + sgn e * b p.1.2) =
        2 * (a p.1.1 * b p.1.1 + a p.1.2 * b p.1.2) := by
    simp [sgn]; ring
  simp only [h]
  rw [← sum_subtype (univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2) (by simp)
    fun p => 2 * (a p.1 * b p.1 + a p.2 * b p.2), sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_five]
  ring

/-- **The effective matrix is `2/5` in the metric of the tables.** -/
theorem effective_eq {C : lim.V →L[ℝ] lim.V} (hC : IsEffective lim labels C) :
    C = (2 / 5 : ℝ) • ContinuousLinearMap.id ℝ lim.V := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [nondegenerateFormula_of_positive lim labels positivePoint hC v w, prob_eq]
  have h1 : ∑ g ∈ moveData.moves, ⟪(v : E cells), toE g⟫ * ⟪(w : E cells), toE g⟫ =
      ∑ q : OAIdx, ⟪(v : E cells), toE (vec cell (oaMoveOf q))⟫ *
        ⟪(w : E cells), toE (vec cell (oaMoveOf q))⟫ := by
    classical
    have h : moveData.moves = Finset.univ.image fun q : OAIdx => vec cell (oaMoveOf q) := by
      ext g
      refine (mem_moves oaMoves cell con).trans ?_
      rw [oaMoves_val]
      simp only [mem_oaMoveSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, h⟩; exact ⟨q, h⟩
      · rintro ⟨q, h⟩; exact ⟨_, ⟨q, rfl⟩, h⟩
    rw [h, sum_image fun _ _ _ _ h => oaMoveOf_injective (vec_injective cell h)]
  have h2 := sum_pairs (contrast v) (contrast w)
  have h3 : ∑ i, contrast v i * contrast w i = 16 * ⟪v, w⟫ := by
    rw [← inner_contrast, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have h4 : ∑ q : OAIdx, ⟪(v : E cells), toE (vec cell (oaMoveOf q))⟫ *
      ⟪(w : E cells), toE (vec cell (oaMoveOf q))⟫ = 32 * ⟪v, w⟫ := by
    have h5 : ∑ q : OAIdx, ⟪(v : E cells), toE (vec cell (oaMoveOf q))⟫ *
        ⟪(w : E cells), toE (vec cell (oaMoveOf q))⟫ =
        (∑ q : OAIdx, (contrast v q.1.1.1 + sgn q.2 * contrast v q.1.1.2) *
          (contrast w q.1.1.1 + sgn q.2 * contrast w q.1.1.2)) / 4 := by
      rw [sum_div]
      exact sum_congr rfl fun q _ => by rw [inner_move, inner_move]; ring
    rw [h5, h2, h3]; ring
  rw [h1, h4, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
  ring

/-- **The generator is `(32/5) Δ` in contrast coordinates.** -/
theorem contrast_speed (w : E 5) : speed5 w = contrast
    (((2 / 5 : ℝ) • ContinuousLinearMap.id ℝ lim.V) ((contrast : lim.V →L[ℝ] E 5).adjoint w)) := by
  obtain ⟨u, rfl⟩ := contrast.surjective w
  have h : (contrast : lim.V →L[ℝ] E 5).adjoint (contrast u) = (16 : ℝ) • u := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (inner_contrast u v).trans (real_inner_smul_left u v 16).symm
  rw [h, speed5_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, map_smul, smul_smul]
  norm_num

end ReflectedFiber.DesignHeat
