/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/{Increment,Contact,Vanish,Slide,Restart,Small}.lean. Used with permission.
`Law` and the statements for arbitrary realizations are new.

`prop:curve`, `prop:vanish` and `prop:small` of `paper/square.tex`. The first two concern the
macroscopic times up to and including `1/2`, the last one the times from `1/2 + ε` to `2`. -/
module
public import ReflectedFiber.Applications.SquareForces
public import ReflectedFiber.Applications.SquareBarriers.Small
public import ReflectedFiber.Applications.SquareBarriers.Law
public import ReflectedFiber.Applications.SquareReflection.Neumann
public import ReflectedFiber.Applications.SquareReflection.Wiener
import all ReflectedFiber.Applications.SquareReflection.Uniform

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareBarriers
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection ReflectedFiber.SquareForces
open Reflection Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

variable {k : ℕ}

/-- `M(s)`, for a path in microscopic time. -/
def largest (Y : ℝ → E k) (s : ℝ) : ℝ := ⨆ p : Cell k, Y (k * s) p / k

/-- `Q(s)`, for a path in microscopic time. -/
def massSize (Y : ℝ → E k) (s : ℝ) : ℝ := (∑ p, Y (k * s) p ^ 2) / (k : ℝ) ^ 3

/-- `z(s)` of `prop:curve`. -/
def curve (δ s : ℝ) : ℝ := 1 + δ - √(2 * s)

/-- The conclusion of `prop:curve` for one path; `H = M + Q/2`. -/
def BelowCurves (δ : ℝ) (Y : ℝ → E k) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) (1 / 2),
    largest Y s + massSize Y s / 2 < curve δ s + curve δ s ^ 2 / 2 ∧
      massSize Y s < curve δ s ^ 2

/-- The conclusion of `prop:small` for one path, simultaneously for all late times and cells. -/
def LateSmall (ε C : ℝ) (Y : ℝ → E k) : Prop :=
  ∀ v ∈ Icc ((1 / 2 + ε) * k) (2 * k), ∀ p : Cell k, Y v p ≤ C * Real.log k

/-! ### The two force estimates in the form used by the contact argument -/

theorem cellRate_of_rowForce {x lam η : ℝ} {Y L : ℝ → E k} (hk : 0 < k) (hl : 0 < lam)
    (h : RowForce x lam η Y L) : RowRate.cellRate x lam η (fun t => Y t) (fun t => L t) := by
  intro u t ht hlen i j hy
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht' : (t : ℝ) ≤ 3 * k := by exact_mod_cast ht
  have e (v : ℝ) : (k : ℝ) * (v / k) = v := mul_div_cancel₀ v hk'.ne'
  have hd : (k : ℝ) * (t / k - u / k) = t - u := by rw [mul_sub, e, e]
  have hpos : 0 < (t : ℝ) - u := (mul_pos hl hk').trans_le hlen
  have := h (u / k) (t / k) (by positivity) ((div_le_iff₀ hk').mpr ht')
    (by rw [← sub_div]; exact (le_div_iff₀ hk').mpr hlen) i j fun s hs => by
      have h1 := (div_le_iff₀' hk').mp hs.1
      have h2 := (le_div_iff₀' hk').mp hs.2
      exact hy ⟨k * s, u.coe_nonneg.trans h1⟩ ⟨h1, h2⟩
  rw [hd, e, e, le_div_iff₀ hpos] at this
  exact this

theorem globalRate_of_tableForce {b m lam η : ℝ} {Y L : ℝ → E k} (hk : 0 < k) (hl : 0 < lam)
    (h : TableForce b m lam η Y L) :
    Average.globalRate b m lam η (fun t => Y t) (fun t => L t) := by
  intro u t ht hlen hy
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht' : (t : ℝ) ≤ 3 * k := by exact_mod_cast ht
  have e (v : ℝ) : (k : ℝ) * (v / k) = v := mul_div_cancel₀ v hk'.ne'
  have hd : (k : ℝ) * (t / k - u / k) = t - u := by rw [mul_sub, e, e]
  have hpos : 0 < (t : ℝ) - u := (mul_pos hl hk').trans_le hlen
  have := h (u / k) (t / k) (by positivity) ((div_le_iff₀ hk').mpr ht')
    (by rw [← sub_div]; exact (le_div_iff₀ hk').mpr hlen) fun s hs => by
      have h1 := (div_le_iff₀' hk').mp hs.1
      have h2 := (le_div_iff₀' hk').mp hs.2
      have := hy ⟨k * s, u.coe_nonneg.trans h1⟩ ⟨h1, h2⟩
      refine ⟨this.1.trans_eq ?_, fun p => (div_le_iff₀' hk').mpr (this.2 p)⟩
      rw [energyQ, norm_sq]
      field_simp
      rfl
  rw [hd, e, e, le_div_iff₀ hpos] at this
  exact this

/-! ### The observables of the manuscript -/

theorem largest_eq (hk : 0 < k) (Y : ℝ → E k) (s : ℝ≥0) :
    largest Y s = Increment.M Y (k * s) := by
  have : Nonempty (Cell k) := ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
  have e : ((k * s : ℝ≥0) : ℝ) = k * s := by push_cast; rfl
  apply le_antisymm
  · refine ciSup_le fun p => ?_
    have := Contact.cell_le Y (k * s) p
    rwa [e] at this
  · obtain ⟨p, hp⟩ := Contact.max_cell hk Y (k * s)
    rw [hp, e]
    exact le_ciSup (f := fun p : Cell k => Y (k * s) p / k) (finite_range _).bddAbove p

theorem massSize_eq (Y : ℝ → E k) (s : ℝ≥0) : massSize Y s = Increment.Q Y (k * s) := by
  have e : ((k * s : ℝ≥0) : ℝ) = k * s := by push_cast; rfl
  rw [massSize, Increment.Q, energyQ, norm_sq, e, div_div]
  ring

theorem belowCurves_of_belowBoth {δ : ℝ} {Y : ℝ → E k} (hk : 0 < k)
    (h : Contact.belowBoth δ Y) : BelowCurves δ Y := by
  intro s hs
  lift s to ℝ≥0 using hs.1
  rw [largest_eq hk, massSize_eq]
  exact h.scaled hk hs.2

theorem lateSmall_of_bounds {ε C : ℝ} {Y : ℝ → E k} (hk : 0 < k) (he : 0 < ε) (hC : 0 < C)
    (hy : ∀ t, Y t ∈ Body k k) (hv : Increment.M Y (k / 2) ≤ ε / 16)
    (hr : Restart.RestartBound k (Restart.W Y) (1 / 4) C) : LateSmall ε (25 / 16 * C) Y := by
  intro v hv' p
  lift v to ℝ≥0 using le_trans (by positivity) hv'.1
  exact (Restart.cell_le Y v p).trans
    (Small.late_bound hk he hC (Small.half_bound hk hy he hv) hr hv')

theorem half_of_belowCurves {η δ : ℝ} {Y : ℝ → E k} (hδ : δ + δ ^ 2 / 2 ≤ η)
    (h : BelowCurves δ Y) (p : Cell k) : Y (k * (1 / 2)) p / k ≤ η := by
  have hk : 0 < k := Fin.pos p.1
  have h1 := (h (1 / 2) ⟨by norm_num, le_rfl⟩).1
  have h2 : curve δ (1 / 2) = δ := by norm_num [curve]
  have h3 : 0 ≤ massSize Y (1 / 2) := by unfold massSize; positivity
  have h4 : Y (k * (1 / 2)) p / k ≤ largest Y (1 / 2) :=
    le_ciSup (f := fun p : Cell k => Y (k * (1 / 2)) p / k) (finite_range _).bddAbove p
  rw [h2] at h1
  linarith

/-! ### Measurability of the two path events -/

theorem measurable_belowCurves (hk : 0 < k) (δ : ℝ) :
    MeasurableSet {p : Path k | BelowCurves δ (physical k p)} := by
  have : Nonempty (Cell k) := ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
  have hc : Continuous fun q : Path k × ℝ => physical (k : ℝ) q.1 (k * q.2) :=
    continuous_physical.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hp (c : Cell k) : Continuous fun q : Path k × ℝ => physical (k : ℝ) q.1 (k * q.2) c :=
    (PiLp.continuous_apply _ _ c).comp hc
  have hQ : Continuous fun q : Path k × ℝ => massSize (physical (k : ℝ) q.1) q.2 := by
    unfold massSize; fun_prop
  have hz : Continuous fun q : Path k × ℝ => curve δ q.2 := by unfold curve; fun_prop
  have e : {p : Path k | BelowCurves δ (physical k p)} = {p | ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (∀ c, physical (k : ℝ) p (k * s) c / k + massSize (physical (k : ℝ) p) s / 2 <
        curve δ s + curve δ s ^ 2 / 2) ∧ massSize (physical (k : ℝ) p) s < curve δ s ^ 2} := by
    ext p
    refine forall₂_congr fun s _ => and_congr_left fun _ => ⟨fun h c => ?_, fun h => ?_⟩
    · exact (add_le_add_left (le_ciSup (f := fun c : Cell k => physical (k : ℝ) p (k * s) c / k)
        (finite_range _).bddAbove c) _).trans_lt h
    · obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
        (f := fun c : Cell k => physical (k : ℝ) p (k * s) c / k)
      have := h c
      unfold largest
      rwa [← hc]
  rw [e]
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr fun p h => ?_)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  obtain ⟨h1, h2⟩ := h s hs
  refine (eventually_all.mpr fun c => ?_).and ?_
  · exact (((hp c).div_const _).add (hQ.div_const _)).continuousAt.eventually_lt
      (hz.add ((hz.pow 2).div_const _)).continuousAt (h1 c)
  · exact hQ.continuousAt.eventually_lt (hz.pow 2).continuousAt h2

theorem measurable_lateSmall (ε C : ℝ) :
    MeasurableSet {p : Path k | LateSmall ε C (physical k p)} := by
  have e : {p : Path k | LateSmall ε C (physical k p)} = ⋂ v ∈ Icc ((1 / 2 + ε) * k) (2 * k),
      ⋂ c, {p | physical (k : ℝ) p v c ≤ C * Real.log k} := by
    ext p; simp only [LateSmall, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine (isClosed_biInter fun v _ => isClosed_iInter fun c => ?_).measurableSet
  exact isClosed_le ((PiLp.continuous_apply _ _ c).comp
    (continuous_physical.comp (continuous_id.prodMk continuous_const))) continuous_const

/-! ### The three propositions -/

section Paths
variable {P : (k : ℕ) → HeatKernel k} {S : ℕ → Type*} {ν : (k : ℕ) → S k → Measure (Driver k)}
  {z : (k : ℕ) → S k → E k} {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}

private theorem highProb_mono_pos {A B : (k : ℕ) → S k → Set (Driver k)} (hA : HighProb ν A)
    (h : ∀ k, 0 < k → ∀ x, A k x ⊆ B k x) : HighProb ν B := by
  intro ε hε
  filter_upwards [hA ε hε, eventually_gt_atTop 0] with k hk h0 x
  exact (measure_mono (compl_subset_compl.mpr (h k h0 x))).trans (hk x)

/-- The three propositions on the paths selected by `forces_of_neumann`. -/
private theorem selected (hP : ∀ k, 2 ≤ k → NeumannSpec k k (P k)) :
    ∃ (μ : (k : ℕ) → Measure (Driver k)) (Z L : (k : ℕ) → BodyStart k → Driver k → ℝ → E k),
      (∀ (k : ℕ) (z : BodyStart k), ReflectedRealization k (P k) (μ k) z.1 (Z k z) (L k z)) ∧
      (∀ δ : ℝ, 0 < δ → HighProb (fun k (_ : BodyStart k) => μ k)
        (fun k z => {w | BelowCurves δ (Z k z w)})) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → HighProb (fun k (_ : BodyStart k) => μ k)
        (fun k z => {w | LateSmall ε C (Z k z w)}) := by
  choose μ _ hμ using fun k => exists_rawBM_driver k
  obtain ⟨Z, L, h, hA, hB, hC⟩ := forces_of_neumann hP fun k _ => hμ k
  have hcurve (δ : ℝ) (hd : 0 < δ) : HighProb (fun k (_ : BodyStart k) => μ k)
      (fun k z => {w | Contact.belowBoth δ (Z k z w)}) :=
    Contact.comparison (P := fun k _ => P k) h
      (fun x l η hv => highProb_mono_pos (hA x l η hv.1 hv.2.1 hv.2.2.1 hv.2.2.2)
        fun _ hk _ _ hw => cellRate_of_rowForce hk hv.2.2.1 hw)
      (fun b m l η hv => highProb_mono_pos (hB b m l η hv.1 hv.2.1 hv.2.2.1 hv.2.2.2)
        fun _ hk _ _ hw => globalRate_of_tableForce hk hv.2.2.1 hw) hd
  refine ⟨μ, Z, L, h, fun δ hd => highProb_mono_pos (hcurve δ hd)
    fun _ hk _ _ hw => belowCurves_of_belowBoth hk hw, ?_⟩
  obtain ⟨C₀, hC₀, hcost⟩ := hC 0 (3 / 4) (1 / 16) le_rfl one_pos (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C, hC, hr⟩ := Restart.restart_of_cost (K := fun k _ => P k) h hC₀ hcost
  refine ⟨25 / 16 * C, by positivity, fun ε he => ?_⟩
  have hd : 0 < min 1 (ε / 32) := lt_min one_pos (by positivity)
  refine highProb_mono_pos (highProb_inter (hcurve _ hd) hr) fun k hk s w hw => ?_
  refine lateSmall_of_bounds hk he hC ((h k s).inside w) ?_ hw.2
  have h1 := Small.half_lt hk hw.1
  have h2 := min_le_left 1 (ε / 32)
  have h3 := min_le_right 1 (ε / 32)
  nlinarith

/-- A path event of high probability for one choice of realizations has high probability for
every other choice. -/
private theorem highProb_transfer {μ : (k : ℕ) → Measure (Driver k)}
    {Z' L' : (k : ℕ) → BodyStart k → Driver k → ℝ → E k}
    (h' : ∀ (k : ℕ) (z : BodyStart k), ReflectedRealization k (P k) (μ k) z.1 (Z' k z) (L' k z))
    (h : ∀ k : ℕ, 2 ≤ k → ∀ s, ReflectedRealization k (P k) (ν k s) (z k s) (Z k s) (L k s))
    {R : (k : ℕ) → (ℝ → E k) → Prop}
    (hR : ∀ k, 2 ≤ k → MeasurableSet {p : Path k | R k (physical k p)})
    (hh : HighProb (fun k (_ : BodyStart k) => μ k) (fun k z => {w | R k (Z' k z w)})) :
    HighProb ν (fun k s => {w | R k (Z k s w)}) := by
  intro ε hε
  filter_upwards [hh ε hε, eventually_ge_atTop 2] with k hk h2 s
  have hz : z k s ∈ Body k k := (h k h2 s).initial 0 ▸ (h k h2 s).inside 0 0
  exact (failure_eq (h k h2 s) (h' k ⟨z k s, h2, hz⟩) (hR k h2)).trans_le (hk _)

/-- `prop:curve`, for all reflected motions with the Neumann kernels of the bodies of scale `k`.
The starts, drivers and pushes are arbitrary and may vary with the index in `S k`. -/
theorem simultaneous_comparison (hP : ∀ k, 2 ≤ k → NeumannSpec k k (P k))
    (h : ∀ k : ℕ, 2 ≤ k → ∀ s, ReflectedRealization k (P k) (ν k s) (z k s) (Z k s) (L k s))
    {δ : ℝ} (hd : 0 < δ) : HighProb ν (fun k s => {w | BelowCurves δ (Z k s w)}) := by
  obtain ⟨μ, Z', L', h', hc, -⟩ := selected hP
  exact highProb_transfer h' h (R := fun _ => BelowCurves δ)
    (fun k hk => measurable_belowCurves (by omega) δ) (hc δ hd)

/-- `prop:small`, for all reflected motions with the Neumann kernels of the bodies of scale `k`.
The constant is chosen before `ε`, and it only depends on the kernels. -/
theorem small_cells (hP : ∀ k, 2 ≤ k → NeumannSpec k k (P k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℕ → Type*} {ν : (k : ℕ) → S k → Measure (Driver k)}
      {z : (k : ℕ) → S k → E k} {Z L : (k : ℕ) → S k → Driver k → ℝ → E k},
      (∀ k : ℕ, 2 ≤ k → ∀ s, ReflectedRealization k (P k) (ν k s) (z k s) (Z k s) (L k s)) →
      ∀ ε : ℝ, 0 < ε → HighProb ν (fun k s => {w | LateSmall ε C (Z k s w)}) := by
  obtain ⟨μ, Z', L', h', -, C, hC, hs⟩ := selected hP
  exact ⟨C, hC, fun h ε he => highProb_transfer h' h (R := fun _ => LateSmall ε C)
    (fun _ _ => measurable_lateSmall ε C) (hs ε he)⟩

end Paths

theorem measurable_exceeds (k : ℕ) (η : ℝ) : MeasurableSet {y : E k | ∃ p, η < y p} := by
  have e : {y : E k | ∃ p, η < y p} = ⋃ p, {y | η < y p} := by ext; simp
  rw [e]
  exact MeasurableSet.iUnion fun p =>
    measurableSet_lt measurable_const (PiLp.continuous_apply _ _ p).measurable

/-- Fixed-time events of the kernel from every start, read on one family of realizations. -/
private theorem law_le {P : HeatKernel k} {μ : Measure (Driver k)} {x : V k}
    {Z L : Driver k → ℝ → E k} (h : ReflectedRealization k P μ (translate k x) Z L)
    (v : ℝ≥0) (c : ℝ) {R : (ℝ → E k) → Prop} (hR : ∀ w, R (Z w) → ∀ p, Z w v p ≤ c) :
    affineHeatLaw P k v x {y | ∃ p, c < y p} ≤ μ {w | R (Z w)}ᶜ := by
  obtain ⟨b, -, hb, hlaw, -⟩ := h.law
  obtain rfl : b = x := translate_injective hb
  have hz : Measurable fun w => Z w v := (h.measurable _).fst
  rw [← hlaw, Measure.map_apply hz (measurable_exceeds k c)]
  exact measure_mono fun w ⟨p, hp⟩ hw => (hR w hw p).not_gt hp

/-- `prop:vanish`: at time `1/(2k)` the largest cell of the process on the unit body tends to zero
in probability, uniformly over all starting tables. `x` is the centered starting table. -/
theorem vanish {K : (k : ℕ) → HeatKernel k} (hK : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ => ⨆ x ∈ relativeBody k 1,
      affineHeatLaw (K k) 1 (1 / (2 * k)) x {y | ∃ p, η < y p}) atTop (𝓝 0) := by
  have hex (k : ℕ) : ∃ P : HeatKernel k, 2 ≤ k → NeumannSpec k k P := by
    by_cases hk : 2 ≤ k
    · obtain ⟨P, hP⟩ := exists_neumannSpec (k := k) (a := k) (by omega)
        (Nat.cast_pos.mpr (by omega))
      exact ⟨P, fun _ => hP⟩
    · exact ⟨K k, fun h => (hk h).elim⟩
  choose P hP using hex
  obtain ⟨μ, Z, L, h, hc, -⟩ := selected hP
  let δ := min 1 (η / 2)
  have hd : 0 < δ := lt_min one_pos (half_pos hη)
  have hδ : δ + δ ^ 2 / 2 ≤ η := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ η / 2 := min_le_right _ _
    nlinarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hc δ hd ε hε, eventually_ge_atTop 2] with k hk h2
  refine iSup₂_le fun x hx => ?_
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx' : (k : ℝ) • x ∈ relativeBody k k := by
    rw [mem_relativeBody] at hx ⊢
    intro p
    have := mul_nonneg hk'.le (hx p)
    change 0 ≤ (k : ℝ) / k + k * x.val p
    calc (0 : ℝ) ≤ k * (1 / k + x.val p) := this
      _ = _ := by ring
  have hl := (hK k h2).affine_dimensionless (hP k h2) (neumannUnique (by omega) one_pos) h2
    (1 / 2) hx
  rw [div_div] at hl
  have hs : Measurable fun y : E k => (k : ℝ) • y := (continuous_id.const_smul (k : ℝ)).measurable
  have e : (fun y : E k => (k : ℝ) • y) ⁻¹' {y | ∃ p, η * k < y p} = {y | ∃ p, η < y p} := by
    ext y
    change (∃ p, η * k < (k : ℝ) * y p) ↔ ∃ p, η < y p
    simp only [mul_comm η, mul_lt_mul_iff_right₀ hk']
  rw [← e, ← Measure.map_apply hs (measurable_exceeds _ _), hl]
  refine (law_le (h k ⟨translate k ((k : ℝ) • x), h2, hx'⟩) _ _ (R := BelowCurves δ)
    fun w hw p => ?_).trans (hk _)
  have := (div_le_iff₀ hk').mp (half_of_belowCurves hδ hw p)
  simpa using this

/-- `prop:small` read at one late time, for the kernels of the bodies of scale `k` and uniformly
over the time and the centered starting table. -/
theorem small_law {P : (k : ℕ) → HeatKernel k} (hP : ∀ k, 2 ≤ k → NeumannSpec k k (P k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ => ⨆ v : ℝ≥0, ⨆ (_ : (v : ℝ) ∈ Icc ((1 / 2 + ε) * k) (2 * k)),
        ⨆ x ∈ relativeBody k k,
          affineHeatLaw (P k) k v x {y | ∃ p, C * Real.log k < y p}) atTop (𝓝 0) := by
  obtain ⟨μ, Z, L, h, -, C, hC, hs⟩ := selected hP
  refine ⟨C, hC, fun ε he => ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro b hb
  filter_upwards [hs ε he b hb, eventually_ge_atTop 2] with k hk h2
  exact iSup₂_le fun v hv => iSup₂_le fun x hx =>
    (law_le (h k ⟨translate k x, h2, hx⟩) v _ (R := LateSmall ε C)
      fun w hw p => hw v hv p).trans (hk _)

/-- `prop:curve` and `prop:small` with the kernels, drivers and reflected paths all constructed,
as convergence to zero of the worst failure probability over the starting tables. -/
theorem exists_barriers : ∃ (P : (k : ℕ) → HeatKernel k) (μ : (k : ℕ) → Measure (Driver k)),
    (∀ k, 2 ≤ k → NeumannSpec k k (P k)) ∧
    ∃ Z L : (k : ℕ) → BodyStart k → Driver k → ℝ → E k,
      (∀ (k : ℕ) (z : BodyStart k), ReflectedRealization k (P k) (μ k) z.1 (Z k z) (L k z)) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun k => ⨆ z : BodyStart k,
        μ k {w | BelowCurves δ (Z k z w)}ᶜ) atTop (𝓝 0)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun k => ⨆ z : BodyStart k,
        μ k {w | LateSmall ε C (Z k z w)}ᶜ) atTop (𝓝 0) := by
  obtain ⟨P, μ₀, hP, -⟩ := exists_ito
  obtain ⟨μ, Z, L, h, hc, C, hC, hs⟩ := selected hP
  exact ⟨P, μ, hP, Z, L, h, fun δ hd => highProb_iff_tendsto_iSup.mp (hc δ hd), C, hC,
    fun ε he => highProb_iff_tendsto_iSup.mp (hs ε he)⟩

end ReflectedFiber.SquareBarriers
