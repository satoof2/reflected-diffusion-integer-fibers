import ReflectedFiber.Applications.TransferModels.FlowLimit

/-!
# Edge-disjoint cycles, one cycle, and a bridge with two routes

Chapter 48 (`paper/special.tex`, "Network constraints") and Chapter 14 (`paper/families.tex`,
"A bridge and two routes").

* `tendsto_disjoint`: if the simple cycles are `d` pairwise edge-disjoint cycles, the limit body in
  the cycle parameters is a box and the coefficient is `1 / (4 d)` in every parameter.
* `tendsto_oneCycle`: for one cycle with parameter interval of limiting length `a`,
  `T_L(ε) / L² → 4 a² H(ε)`, where `H` is the time of `∂²` on the unit interval.
* `bridge_two_routes`: the example of Chapter 14, for every limiting capacity `U ≥ H` of the bridge,
  including a saturated bridge.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels.Flows

open FiberMix FiberMix.Network NetworkWidth

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {N : Network V E}

/-! ### Pairwise edge-disjoint cycles -/

/-- `B` contains one orientation of every simple cycle, and different members have no common arc. -/
structure DisjointCycles (N : Network V E) (B : Finset (E → ℤ)) : Prop where
  cycles : ∀ g, g ∈ N.cycleVecs ↔ g ∈ B ∨ -g ∈ B
  neg_notMem : ∀ g ∈ B, -g ∉ B
  disjoint : ∀ g ∈ B, ∀ g' ∈ B, g ≠ g' → ∀ e, g e = 0 ∨ g' e = 0

variable {B : Finset (E → ℤ)}

namespace DisjointCycles

theorem mem_cycle (h : DisjointCycles N B) {g : E → ℤ} (hg : g ∈ B) : g ∈ N.cycleVecs :=
  (h.cycles g).2 (.inl hg)

theorem value (h : DisjointCycles N B) {g : E → ℤ} (hg : g ∈ B) (e : E) :
    g e = 0 ∨ g e = 1 ∨ g e = -1 := by
  obtain ⟨c, rfl⟩ := N.mem_cycleVecs.1 (h.mem_cycle hg)
  exact c.vec_mem e

theorem exists_arc (h : DisjointCycles N B) {g : E → ℤ} (hg : g ∈ B) : ∃ e, g e ≠ 0 :=
  Function.ne_iff.1 (N.cycleVecs_ne_zero (h.mem_cycle hg))

/-- A sum over all signed cycles of an even function. -/
theorem sum_even (h : DisjointCycles N B) {M : Type*} [AddCommGroup M] [Module ℝ M] (f : (E → ℤ) → M)
    (hf : ∀ g, f (-g) = f g) : ∑ g ∈ N.cycleVecs, f g = (2 : ℝ) • ∑ g ∈ B, f g := by
  have h1 : N.cycleVecs = B ∪ B.image Neg.neg := by
    ext g
    rw [h.cycles, Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl ⟨fun hg => ⟨_, hg, neg_neg g⟩, ?_⟩
    rintro ⟨g', hg', rfl⟩
    rwa [neg_neg]
  have hd : Disjoint B (B.image Neg.neg) := by
    refine Finset.disjoint_left.2 fun g hg hg' => ?_
    obtain ⟨g', hg₁, rfl⟩ := Finset.mem_image.1 hg'
    exact h.neg_notMem _ hg₁ hg
  rw [h1, sum_union hd, sum_image fun _ _ _ _ e => neg_injective e, two_smul]
  simp only [hf]

theorem card (h : DisjointCycles N B) : (N.cycleVecs.card : ℝ) = 2 * B.card := by
  have := h.sum_even (fun _ => (1 : ℝ)) fun _ => rfl
  simpa using this

theorem nonempty (h : DisjointCycles N B) (hne : N.cycleVecs.Nonempty) : B.Nonempty := by
  obtain ⟨g, hg⟩ := hne
  rcases (h.cycles g).1 hg with h | h <;> exact ⟨_, h⟩

/-- The circulation with the given cycle parameters. -/
def comb (h : DisjointCycles N B) : EuclideanSpace ℝ B →ₗ[ℝ] circ N where
  toFun t := ⟨∑ g : B, t g • vec g.1,
    (circ N).sum_mem fun g _ => (circ N).smul_mem _ (cycle_mem_circ (h.mem_cycle g.2))⟩
  map_add' s t := Subtype.ext (by simp [add_smul, sum_add_distrib])
  map_smul' a t := Subtype.ext (by simp [mul_smul, smul_sum])

theorem comb_coe (h : DisjointCycles N B) (t : EuclideanSpace ℝ B) (e : E) :
    (h.comb t : EuclideanSpace ℝ E) e = ∑ g : B, t g * (g.1 e : ℝ) := by
  change (∑ g : B, t g • vec g.1 : EuclideanSpace ℝ E) e = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- At an arc of the cycle `g` only the parameter of `g` enters. -/
theorem comb_apply (h : DisjointCycles N B) (t : EuclideanSpace ℝ B) (g : B) {e : E} (he : g.1 e ≠ 0) :
    (h.comb t : EuclideanSpace ℝ E) e = t g * (g.1 e : ℝ) := by
  rw [h.comb_coe]
  refine Finset.sum_eq_single g (fun g' _ hg' => ?_) (by simp)
  have := (h.disjoint g'.1 g'.2 g.1 g.2 (fun h => hg' (Subtype.ext h)) e).resolve_right he
  rw [this, Int.cast_zero, mul_zero]

theorem comb_injective (h : DisjointCycles N B) : Function.Injective h.comb := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => PiLp.ext fun g => ?_
  obtain ⟨e, he⟩ := h.exists_arc g.2
  have h1 := h.comb_apply t g he
  rw [ht] at h1
  have h2 : (g.1 e : ℝ) ≠ 0 := Int.cast_ne_zero.2 he
  exact (mul_eq_zero.1 h1.symm).resolve_right h2

theorem comb_surjective (h : DisjointCycles N B) : Function.Surjective h.comb := by
  classical
  have key : ∀ y ∈ Submodule.span ℝ (vec '' (N.cycleVecs : Set (E → ℤ))),
      ∃ t, (h.comb t : EuclideanSpace ℝ E) = y := by
    have hB (g : B) : (h.comb (EuclideanSpace.single g 1) : EuclideanSpace ℝ E) = vec g.1 := by
      ext e
      rw [h.comb_coe]
      simp
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      rcases (h.cycles g).1 hg with hg | hg
      · exact ⟨_, hB ⟨g, hg⟩⟩
      · refine ⟨-EuclideanSpace.single ⟨-g, hg⟩ 1, ?_⟩
        rw [map_neg, Submodule.coe_neg, hB]
        ext e; simp
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      exact ⟨s + t, by rw [map_add, Submodule.coe_add, hs, ht]⟩
    | smul c a _ ha =>
      obtain ⟨s, hs⟩ := ha
      exact ⟨c • s, by rw [map_smul, Submodule.coe_smul, hs]⟩
  intro z
  obtain ⟨t, ht⟩ := key z (circ_le_span z.2)
  exact ⟨t, Subtype.ext ht⟩

/-- The cycle parameters as linear coordinates. They are orthogonal but not normalized. -/
def params (h : DisjointCycles N B) : EuclideanSpace ℝ B ≃L[ℝ] circ N :=
  (LinearEquiv.ofBijective h.comb ⟨h.comb_injective, h.comb_surjective⟩).toContinuousLinearEquiv

theorem params_apply (h : DisjointCycles N B) (t : EuclideanSpace ℝ B) : h.params t = h.comb t := rfl

/-- **The coefficient is `1 / (4 d)` in every cycle parameter.** -/
theorem coefficient (h : DisjointCycles N B) (z : circ N) : cycleOp N z =
    h.params (((1 / (4 * (B.card : ℝ))) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ B))
      ((h.params : EuclideanSpace ℝ B →L[ℝ] circ N).adjoint z)) := by
  classical
  have hadj (g : B) : ((h.params : EuclideanSpace ℝ B →L[ℝ] circ N).adjoint z) g =
      ⟪(z : EuclideanSpace ℝ E), vec g.1⟫ := by
    have h1 := ContinuousLinearMap.adjoint_inner_left
      (h.params : EuclideanSpace ℝ B →L[ℝ] circ N) (EuclideanSpace.single g 1) z
    rw [real_inner_comm, EuclideanSpace.inner_single_left] at h1
    have h2 : ((h.params (EuclideanSpace.single g 1) : circ N) : EuclideanSpace ℝ E) = vec g.1 := by
      ext e
      rw [h.params_apply, h.comb_coe]
      simp
    rw [← h2, ← Submodule.coe_inner]
    simpa using h1
  refine Subtype.ext ?_
  rw [cycleOp_apply, h.sum_even (fun g => ⟪(z : EuclideanSpace ℝ E), vec g⟫ • vec g) fun g => by
    have : vec (-g) = -vec g := by ext; simp
    rw [this, inner_neg_right, neg_smul_neg]]
  rw [h.card, smul_smul]
  ext e
  rw [h.params_apply, h.comb_coe, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    mul_sum, ← Finset.sum_coe_sort B]
  refine sum_congr rfl fun g _ => ?_
  change _ = 1 / (4 * (B.card : ℝ)) *
    ((h.params : EuclideanSpace ℝ B →L[ℝ] circ N).adjoint z) g * (g.1 e : ℝ)
  rw [hadj, PiLp.smul_apply, smul_eq_mul, vec_apply]
  ring

/-- **Strict capacity intervals give a box** in the cycle parameters. The origin, which corresponds
to the strict flow `x`, lies in the interior. -/
theorem exists_box (h : DisjointCycles N B) {l u x : E → ℝ} (hw : ∀ e, l e ≤ x e ∧ x e ≤ u e)
    (hs : ∀ e, OnCycle N e → l e < x e ∧ x e < u e) :
    ∃ lo hi : B → ℝ, (∀ g, lo g < 0 ∧ 0 < hi g) ∧
      ∀ t, h.params t ∈ flowBody N l u x ↔ ∀ g, lo g ≤ t g ∧ t g ≤ hi g := by
  classical
  let supp (g : B) : Finset E := {e | g.1 e ≠ 0}
  have hne (g : B) : (supp g).Nonempty := by
    obtain ⟨e, he⟩ := h.exists_arc g.2
    exact ⟨e, by simpa [supp] using he⟩
  let a (g : B) (e : E) : ℝ := if g.1 e = 1 then l e - x e else x e - u e
  let b (g : B) (e : E) : ℝ := if g.1 e = 1 then u e - x e else x e - l e
  have hon (g : B) {e : E} (he : e ∈ supp g) : l e < x e ∧ x e < u e :=
    hs e ⟨g.1, h.mem_cycle g.2, by simpa [supp] using he⟩
  refine ⟨fun g => (supp g).sup' (hne g) (a g), fun g => (supp g).inf' (hne g) (b g), fun g => ⟨?_, ?_⟩,
    fun t => ?_⟩
  · refine (Finset.sup'_lt_iff _).2 fun e he => ?_
    have := hon g he
    simp only [a]
    split_ifs <;> linarith
  · refine (Finset.lt_inf'_iff _).2 fun e he => ?_
    have := hon g he
    simp only [b]
    split_ifs <;> linarith
  · simp only [Finset.sup'_le_iff, Finset.le_inf'_iff]
    have hval (g : B) {e : E} (he : e ∈ supp g) :
        (l e ≤ x e + (h.params t : EuclideanSpace ℝ E) e ∧
          x e + (h.params t : EuclideanSpace ℝ E) e ≤ u e) ↔ a g e ≤ t g ∧ t g ≤ b g e := by
      have he' : g.1 e ≠ 0 := by simpa [supp] using he
      rw [h.params_apply, h.comb_apply t g he']
      rcases h.value g.2 e with h0 | h1 | h1
      · exact absurd h0 he'
      · simp only [a, b, h1, ite_true, Int.cast_one, mul_one]
        constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
      · have h2 : ¬((-1 : ℤ) = 1) := by decide
        simp only [a, b, h1, h2, ite_false, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    constructor
    · exact fun ht g => ⟨fun e he => ((hval g he).1 (ht e)).1, fun e he => ((hval g he).1 (ht e)).2⟩
    · intro ht e
      by_cases he : ∃ g : B, e ∈ supp g
      · obtain ⟨g, hg⟩ := he
        exact (hval g hg).2 ⟨(ht g).1 e hg, (ht g).2 e hg⟩
      · have h0 : (h.params t : EuclideanSpace ℝ E) e = 0 := by
          rw [h.params_apply, h.comb_coe]
          refine Finset.sum_eq_zero fun g _ => ?_
          have : g.1 e = 0 := by
            by_contra h1
            exact he ⟨g, by simpa [supp] using h1⟩
          rw [this, Int.cast_zero, mul_zero]
        rw [h0, add_zero]
        exact hw e

end DisjointCycles

theorem isPosDef_smul_id {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : ℝ}
    (hc : 0 < c) : Body.IsPosDef (c • ContinuousLinearMap.id ℝ W) where
  symm v w := by simp [real_inner_smul_left, real_inner_smul_right]
  pos v hv := by
    have := mul_pos hc (real_inner_self_pos.2 hv)
    simpa [real_inner_smul_left] using this

variable {𝓕 : Family N} {β : V → ℝ} {l u x : E → ℝ}

/-- **Edge-disjoint cycles.** If the simple cycles are `d` pairwise edge-disjoint cycles, there is a
box in the `d` cycle parameters such that `T_L(ε) / L²` converges to the mixing time of
`(1 / (4 d)) Δ` with Neumann reflection on this box. -/
theorem tendsto_disjoint (hne : N.cycleVecs.Nonempty) (h : StrictLimit 𝓕 β l u x)
    (hB : DisjointCycles N B) : ∃ lo hi : B → ℝ, (∀ g, lo g < 0 ∧ 0 < hi g) ∧
      (∀ t, hB.params t ∈ flowBody N l u x ↔ ∀ g, lo g ≤ t g ∧ t g ≤ hi g) ∧
      (∃ q, Body.IsHeatKernel {t : EuclideanSpace ℝ B | ∀ g, lo g ≤ t g ∧ t g ≤ hi g}
        ((1 / (4 * (B.card : ℝ))) • ContinuousLinearMap.id ℝ _) q) ∧
      ∀ q, Body.IsHeatKernel {t : EuclideanSpace ℝ B | ∀ g, lo g ≤ t g ∧ t g ≤ hi g}
          ((1 / (4 * (B.card : ℝ))) • ContinuousLinearMap.id ℝ _) q →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          Tendsto (fun k => ((𝓕.fibers hne).mixTime k ε : ℝ) / (𝓕.scale k : ℝ) ^ 2) atTop
            (𝓝 (Body.mixTime {t : EuclideanSpace ℝ B | ∀ g, lo g ≤ t g ∧ t g ≤ hi g} q ε)) := by
  obtain ⟨lo, hi, h0, hbox⟩ := hB.exists_box h.weak h.strict
  obtain ⟨S, C, Φ, hL⟩ := exists_limit hne h
  obtain ⟨h1, h2, h3⟩ := flowBody_regular hL
  obtain ⟨⟨q₀, hq₀⟩, hlim⟩ := tendsto_mixTime hne h
  have hpre : Neumann.chart hB.params 0 ⁻¹' flowBody N l u x =
      {t : EuclideanSpace ℝ B | ∀ g, lo g ≤ t g ∧ t g ≤ hi g} := by
    ext t
    rw [Set.mem_preimage, Neumann.chart_apply, zero_add, hbox]
    rfl
  have hc : (0 : ℝ) < B.card := by exact_mod_cast (hB.nonempty hne).card_pos
  refine ⟨lo, hi, h0, hbox,
    ⟨_, hpre ▸ Neumann.isHeatKernel_comp_chart hB.params 0 hB.coefficient hq₀⟩,
    fun q hq ε hε hε1 => ?_⟩
  have h4 := mixTime_chart hB.params 0 h1 h2 h3
    (isPosDef_smul_id (show 0 < 1 / (4 * (B.card : ℝ)) by positivity)) hB.coefficient hq₀
    (q' := q) (by rw [hpre]; exact hq) ε
  rw [hpre] at h4
  rw [← h4]
  exact hlim q₀ hq₀ ε hε hε1

/-! ### One cycle -/

/-- **One independent cycle.** If the only cycles are `±g` and the feasible parameters form an
interval of limiting length `a`, then `T_L(ε) / L² → 4 a² H(ε)`. Here `H(ε)` is the mixing time of
`∂²` with Neumann reflection on the unit interval, for any heat kernel `q`. -/
theorem tendsto_oneCycle (hne : N.cycleVecs.Nonempty) (h : StrictLimit 𝓕 β l u x) {g : E → ℤ}
    (hg : ∀ g', g' ∈ N.cycleVecs ↔ g' = g ∨ g' = -g) {t₀ a : ℝ}
    (hint : ∀ t, (∀ e, l e ≤ x e + t * g e ∧ x e + t * g e ≤ u e) ↔ t ∈ Icc t₀ (t₀ + a))
    {q : ℝ → ℝ → ℝ → ℝ} (hq : Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) q)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => ((𝓕.fibers hne).mixTime k ε : ℝ) / (𝓕.scale k : ℝ) ^ 2) atTop
      (𝓝 (4 * a ^ 2 * Body.mixTime (Icc (0 : ℝ) 1) q ε)) := by
  have hgm : g ∈ N.cycleVecs := (hg g).2 (.inl rfl)
  have hg0 := N.cycleVecs_ne_zero hgm
  have hneg : g ≠ -g := fun h2 => hg0 (funext fun e => by
    have := congrFun h2 e
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    omega)
  have hvec : vec (-g) = -vec g := by ext; simp
  let c : circ N := ⟨vec g, cycle_mem_circ hgm⟩
  have hc0 : c ≠ 0 := fun h2 => hg0 (funext fun e => by
    have : (vec g) e = 0 := by
      have := congrArg (fun z : circ N => (z : EuclideanSpace ℝ E) e) h2
      exact this
    rw [vec_apply] at this
    exact Int.cast_eq_zero.1 this)
  have hspan (z : circ N) : ∃ t : ℝ, t • c = z := by
    have h2 : ∀ y ∈ Submodule.span ℝ (vec '' (N.cycleVecs : Set (E → ℤ))), ∃ t : ℝ, t • vec g = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g', hg', rfl⟩ := hy
        rcases (hg g').1 hg' with rfl | rfl
        · exact ⟨1, one_smul _ _⟩
        · exact ⟨-1, by rw [hvec, neg_one_smul]⟩
      | zero => exact ⟨0, zero_smul _ _⟩
      | add a b _ _ ha hb =>
        obtain ⟨s, rfl⟩ := ha
        obtain ⟨t, rfl⟩ := hb
        exact ⟨s + t, add_smul _ _ _⟩
      | smul r a _ ha =>
        obtain ⟨s, rfl⟩ := ha
        exact ⟨r * s, mul_smul _ _ _⟩
    obtain ⟨t, ht⟩ := h2 z (circ_le_span z.2)
    exact ⟨t, Subtype.ext ht⟩
  -- the interval has positive length
  have ha : 0 < a := by
    have hz : (0 : ℝ) ∈ Icc t₀ (t₀ + a) := (hint 0).1 fun e => by simpa using h.weak e
    obtain ⟨S, C, Φ, hL⟩ := exists_limit hne h
    obtain ⟨-, -, z, hz'⟩ := flowBody_regular hL
    by_contra hna
    have h2 : flowBody N l u x ⊆ {0} := by
      intro w hw
      obtain ⟨t, rfl⟩ := hspan w
      have h3 := (hint t).1 fun e => hw e
      have : t = 0 := by linarith [h3.1, h3.2, hz.1, hz.2]
      rw [this, zero_smul]; rfl
    have h3 : Nontrivial (circ N) := ⟨⟨c, 0, hc0⟩⟩
    have h4 := interior_mono h2 hz'
    rw [interior_singleton] at h4
    exact h4
  let e : ℝ ≃L[ℝ] circ N := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ (circ N) (a • c))
      ⟨fun s t hst => by
        have h2 : s • a • c = t • a • c := hst
        exact smul_left_injective ℝ (smul_ne_zero ha.ne' hc0) h2, fun z => by
        obtain ⟨t, rfl⟩ := hspan z
        refine ⟨t / a, ?_⟩
        change (t / a) • a • c = t • c
        rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩)
  have he (s : ℝ) : e s = s • a • c := rfl
  have hcard : (N.cycleVecs.card : ℝ) = 2 := by
    have : N.cycleVecs = {g, -g} := by ext g'; simp [hg]
    rw [this, Finset.card_pair hneg]; norm_num
  have hadj (z : circ N) : (e : ℝ →L[ℝ] circ N).adjoint z = a * ⟪z, c⟫ := by
    have h2 := ContinuousLinearMap.adjoint_inner_left (e : ℝ →L[ℝ] circ N) (1 : ℝ) z
    have h3 : (e : ℝ →L[ℝ] circ N) 1 = a • c := by
      change e 1 = _
      rw [he, one_smul]
    have h4 : ⟪z, a • c⟫ = a * ⟪z, c⟫ := real_inner_smul_right z c a
    rw [h3] at h2
    rw [← h4, ← h2]
    simp
  have hcoef (z : circ N) : cycleOp N z =
      e (((1 / (4 * a ^ 2)) • ContinuousLinearMap.id ℝ ℝ) ((e : ℝ →L[ℝ] circ N).adjoint z)) := by
    have h2 : cycleOp N z = (1 / 4 * ⟪z, c⟫) • c := by
      refine Subtype.ext ?_
      have : N.cycleVecs = {g, -g} := by ext g'; simp [hg]
      rw [cycleOp_apply, hcard, this, sum_pair hneg, hvec, inner_neg_right, neg_smul_neg, ← two_smul ℝ,
        smul_smul, smul_smul]
      change _ = (1 / 4 * ⟪(z : EuclideanSpace ℝ E), vec g⟫) • vec g
      congr 1
      ring
    rw [h2, hadj, he]
    change _ = ((1 / (4 * a ^ 2)) • (a * ⟪z, c⟫)) • a • c
    rw [smul_smul]
    congr 1
    rw [smul_eq_mul]
    field_simp
  obtain ⟨S, C, Φ, hL⟩ := exists_limit hne h
  obtain ⟨k1, k2, k3⟩ := flowBody_regular hL
  obtain ⟨⟨q₀, hq₀⟩, hlim⟩ := tendsto_mixTime hne h
  have hpre : Neumann.chart e (t₀ • c) ⁻¹' flowBody N l u x = Icc (0 : ℝ) 1 := by
    ext s
    have h2 : Neumann.chart e (t₀ • c) s = (t₀ + s * a) • c := by
      rw [Neumann.chart_apply, he, smul_smul, add_smul]
    rw [Set.mem_preimage, h2]
    refine (hint (t₀ + s * a)).trans ?_
    rw [Set.mem_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h3, h4⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hp : 0 < 1 / (4 * a ^ 2) := by positivity
  have h4 := mixTime_chart e (t₀ • c) k1 k2 k3 (isPosDef_smul_id hp) hcoef hq₀
    (q' := fun t => q (1 / (4 * a ^ 2) * t))
    (by rw [hpre]; exact Period.isHeatKernel_smul hq hp) ε
  rw [hpre, Period.mixTime_smul hp] at h4
  have h5 : 4 * a ^ 2 * Body.mixTime (Icc (0 : ℝ) 1) q ε = Body.mixTime (flowBody N l u x) q₀ ε := by
    rw [h4]; field_simp
  rw [h5]
  exact hlim q₀ hq₀ ε h0 h1

/-- The heat kernel of `∂²` on the unit interval exists. -/
theorem exists_unitKernel :
    ∃ q, Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) q := by
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (convex_Icc 0 1) (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
    (C := ContinuousLinearMap.id ℝ ℝ)
    (by simpa using isPosDef_smul_id (W := ℝ) one_pos)
  exact ⟨q, hq⟩

/-! ### A bridge and two routes -/

/-- **The example of Chapter 14.** Let `H_k`, `p_k`, `q_k`, `U_k` divided by `L_k` converge to
`h`, `p`, `q`, `U` with `max 0 (h - q) < min p h`. Then `T_L(ε) / L² → 4 a² H(ε)` with
`a = min p h - max 0 (h - q)`. The capacity of the bridge does not enter; `U = h` is allowed. -/
theorem bridge_two_routes (𝓕 : Family bridgeNet) {Hk pk qk Uk : ℕ → ℤ}
    (hs : ∀ k, 𝓕.supply k = bridgeSupply (Hk k)) (hl : ∀ k, 𝓕.lower k = 0)
    (hu : ∀ k, 𝓕.upper k = bridgeCap (pk k) (qk k) (Uk k)) {h p q U : ℝ}
    (hH : Tendsto (fun k => (Hk k : ℝ) / 𝓕.scale k) atTop (𝓝 h))
    (hp : Tendsto (fun k => (pk k : ℝ) / 𝓕.scale k) atTop (𝓝 p))
    (hq : Tendsto (fun k => (qk k : ℝ) / 𝓕.scale k) atTop (𝓝 q))
    (hU : Tendsto (fun k => (Uk k : ℝ) / 𝓕.scale k) atTop (𝓝 U))
    (hpos : max 0 (h - q) < min p h) :
    ∃ hne : bridgeNet.cycleVecs.Nonempty, arcVariance bridgeNet 4 = 0 ∧
      ∀ κ, Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ → ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun k => ((𝓕.fibers hne).mixTime k ε : ℝ) / (𝓕.scale k : ℝ) ^ 2) atTop
          (𝓝 (4 * (min p h - max 0 (h - q)) ^ 2 * Body.mixTime (Icc (0 : ℝ) 1) κ ε)) := by
  have hne : bridgeNet.cycleVecs.Nonempty := by
    rw [two_routes_cycles]; exact Finset.insert_nonempty _ _
  have hg (g : Fin 5 → ℤ) : g ∈ bridgeNet.cycleVecs ↔
      g = ![1, 1, -1, -1, 0] ∨ g = -![1, 1, -1, -1, 0] := by
    have : (-![1, 1, -1, -1, 0] : Fin 5 → ℤ) = ![-1, -1, 1, 1, 0] := by
      funext i; fin_cases i <;> rfl
    rw [two_routes_cycles, this, Finset.mem_insert, Finset.mem_singleton]
  have hoff : ¬OnCycle bridgeNet 4 := by
    rintro ⟨g, hgm, h4⟩
    rcases (hg g).1 hgm with rfl | rfl <;> simp at h4
  -- the midpoint of the parameter interval
  set lo := max 0 (h - q) with hlo
  set hi := min p h with hhi
  let m := (lo + hi) / 2
  have b1 : 0 ≤ lo := le_max_left _ _
  have b2 : h - q ≤ lo := le_max_right _ _
  have b3 : hi ≤ p := min_le_left _ _
  have b4 : hi ≤ h := min_le_right _ _
  have m1 : lo < m := by simp only [m]; linarith
  have m2 : m < hi := by simp only [m]; linarith
  have hhU : h ≤ U := by
    refine le_of_tendsto_of_tendsto' hH hU fun k => ?_
    obtain ⟨x⟩ := 𝓕.feasible k
    have hx : bridgeNet.Feasible (bridgeSupply (Hk k)) 0 (bridgeCap (pk k) (qk k) (Uk k)) x.1 := by
      rw [← hs, ← hl k, ← hu]; exact x.2
    rw [bridgeNet_feasible_iff] at hx
    have : (Hk k : ℝ) ≤ Uk k := by exact_mod_cast hx.2.2.2.2.2.2.2
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
  have hlim : StrictLimit 𝓕 ![h, 0, 0, 0, -h] 0 ![p, p, q, q, U] ![m, m, h - m, h - m, h] := by
    refine ⟨fun v => ?_, fun e => ?_, fun e => ?_, ?_, fun e => ?_, fun e he => ?_⟩
    · simp only [hs]
      fin_cases v <;> simp [bridgeSupply]
      · exact hH
      · simpa [neg_div] using hH.neg
    · simp [hl]
    · simp only [hu]
      fin_cases e <;> simp [bridgeCap] <;> assumption
    · funext v
      fin_cases v <;> simp [rdiv_apply, inc, bridgeNet, Fin.sum_univ_five]
      ring
    · fin_cases e <;> simp <;> constructor <;> linarith
    · fin_cases e
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
      · exact absurd he hoff
  refine ⟨hne, (arcVariance_eq_zero_iff hne 4).2 hoff, fun κ hκ ε h0 h1 => ?_⟩
  refine tendsto_oneCycle hne hlim (g := ![1, 1, -1, -1, 0]) hg (t₀ := lo - m) (a := hi - lo)
    (fun t => ?_) hκ h0 h1
  rw [Set.mem_Icc]
  constructor
  · intro ht
    have t0 := ht 0
    have t2 := ht 2
    simp at t0 t2
    constructor
    · have : lo ≤ m + t := max_le t0.1 (by linarith)
      linarith
    · have : m + t ≤ hi := le_min t0.2 (by linarith)
      linarith
  · rintro ⟨t1, t2⟩ e
    fin_cases e <;> simp <;> constructor <;> linarith

end ReflectedFiber.TransferModels.Flows
