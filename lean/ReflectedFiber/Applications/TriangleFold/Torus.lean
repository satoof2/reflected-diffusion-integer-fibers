module

public import ReflectedFiber.Applications.TriangleFold.Geometry
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Torus integrals and the normalized area of the triangle

* `hexP_eq_iUnion`, `aedisjoint_sectors`: the hexagon is the union of the six sectors.
* `isAddFundamentalDomain_hexU`: it is a fundamental domain of the period lattice.
* `integral_torus_eq_tri`: torus integrals are integrals of the group average over the triangle.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Lines are null, area of the triangle -/

/-- An affine line has volume zero. -/
theorem volume_line_eq_zero (c₁ c₂ d : ℝ) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    volume {p : P | c₁ * p.1 + c₂ * p.2 = d} = 0 := by
  let s : AffineSubspace ℝ P :=
    { carrier := {p | c₁ * p.1 + c₂ * p.2 = d}
      smul_vsub_vadd_mem' := by
        intro c p₁ p₂ p₃ h₁ h₂ h₃
        change c₁ * (c * (p₁.1 - p₂.1) + p₃.1) + c₂ * (c * (p₁.2 - p₂.2) + p₃.2) = d
        have h₁ : c₁ * p₁.1 + c₂ * p₁.2 = d := h₁
        have h₂ : c₁ * p₂.1 + c₂ * p₂.2 = d := h₂
        have h₃ : c₁ * p₃.1 + c₂ * p₃.2 = d := h₃
        linear_combination c * h₁ - c * h₂ + h₃ }
  refine Measure.addHaar_affineSubspace volume s fun h => ?_
  have hm (p : P) : c₁ * p.1 + c₂ * p.2 = d := by
    have : p ∈ s := h ▸ AffineSubspace.mem_top ℝ P p
    exact this
  have h0 := hm (0, 0)
  have h1 := hm (1, 0)
  have h2 := hm (0, 1)
  simp only [mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2
  rcases hc with hc | hc
  · exact hc (h1.trans h0.symm)
  · exact hc (h2.trans h0.symm)

/-- The union of the lines containing the edges and the diagonals of the hexagon is null. -/
theorem ae_off_lines : ∀ᵐ p : P, (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0) ∧ hn p ≠ 1 := by
  have h (c₁ c₂ d : ℝ) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) : ∀ᵐ p : P, c₁ * p.1 + c₂ * p.2 ≠ d :=
    measure_eq_zero_iff_ae_notMem.1 (volume_line_eq_zero c₁ c₂ d hc)
  have o : (1 : ℝ) ≠ 0 := one_ne_zero
  filter_upwards [h 1 0 0 (.inl o), h 0 1 0 (.inr o), h 1 1 0 (.inl o), h 1 0 1 (.inl o),
    h 0 1 1 (.inr o), h 1 1 1 (.inl o), h 1 0 (-1) (.inl o), h 0 1 (-1) (.inr o),
    h 1 1 (-1) (.inl o)] with p a1 a2 a3 b1 b2 b3 c1 c2 c3
  simp only [one_mul, zero_mul, add_zero, zero_add] at a1 a2 a3 b1 b2 b3 c1 c2 c3
  refine ⟨⟨a1, a2, a3⟩, fun hp => ?_⟩
  have hx (x : ℝ) (h1 : x ≠ 1) (h2 : x ≠ -1) : |x| ≠ 1 := fun hx => by
    rcases (abs_eq zero_le_one).1 hx with h | h
    exacts [h1 h, h2 h]
  unfold hn at hp
  rcases max_choice |p.1| (max |p.2| |p.1 + p.2|) with h | h
  · exact hx _ b1 c1 (h ▸ hp)
  · rw [h] at hp
    rcases max_choice |p.2| |p.1 + p.2| with h | h
    · exact hx _ b2 c2 (h ▸ hp)
    · exact hx _ b3 c3 (h ▸ hp)

/-! ### The six sectors -/

theorem hn_groupElem (i : Fin 6) (p : P) : hn (groupElem i p) = hn p := by
  fin_cases i
  · rfl
  · exact hn_S p
  · exact hn_T p
  · exact (hn_S _).trans (hn_T p)
  · exact (hn_T _).trans (hn_S p)
  · exact (hn_S _).trans ((hn_T _).trans (hn_S p))

theorem hn_of_mem_triP {p : P} (hp : p ∈ triP) : hn p = p.1 + p.2 := by
  obtain ⟨h1, h2, -⟩ := hp
  refine le_antisymm (hn_le.2 ⟨?_, ?_, ?_⟩) ?_
  · rw [abs_of_nonneg h1]; linarith
  · rw [abs_of_nonneg h2]; linarith
  · rw [abs_of_nonneg (by linarith)]
  · exact (le_abs_self _).trans (hn_le.1 le_rfl).2.2

/-- The hexagon is the union of the six reflected copies of the triangle. -/
theorem exists_groupElem {p : P} (hp : p ∈ hexP) :
    ∃ i, ∃ q ∈ triP, groupElem i q = p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb, hab⟩ := hn_le.1 hp
  rw [abs_le] at ha hb hab
  dsimp only at ha hb hab
  by_cases h1 : 0 ≤ a
  · by_cases h2 : 0 ≤ b
    · exact ⟨0, (a, b), ⟨h1, h2, hab.2⟩, rfl⟩
    · by_cases h3 : 0 ≤ a + b
      · refine ⟨1, (a + b, -b), ⟨h3, ?_, ?_⟩, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
        · change S (a + b, -b) = _; simp [S]
      · refine ⟨3, (-(a + b), a), ⟨?_, h1, ?_⟩, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
        · change S (T (-(a + b), a)) = _; simp [S, T]
  · by_cases h2 : 0 ≤ b
    · by_cases h3 : 0 ≤ a + b
      · refine ⟨2, (-a, a + b), ⟨?_, h3, ?_⟩, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
        · change T (-a, a + b) = _; simp [T]
      · refine ⟨4, (b, -(a + b)), ⟨h2, ?_, ?_⟩, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
        · change T (S (b, -(a + b))) = _; simp [S, T]
    · refine ⟨5, (-b, -a), ⟨?_, ?_, ?_⟩, ?_⟩
      · dsimp only; linarith
      · dsimp only; linarith
      · dsimp only; linarith
      · change S (T (S (-b, -a))) = _; simp [S, T]

theorem hexP_eq_iUnion : hexP = ⋃ i : Fin 6, groupElem i '' triP := by
  ext p
  simp only [mem_iUnion, mem_image]
  refine ⟨exists_groupElem, ?_⟩
  rintro ⟨i, q, hq, rfl⟩
  rw [mem_hexP, hn_groupElem, hn_of_mem_triP hq]
  exact hq.2.2

/-- The six sectors overlap in null sets. -/
theorem aedisjoint_sectors :
    Pairwise fun i j : Fin 6 => AEDisjoint volume (groupElem i '' triP) (groupElem j '' triP) := by
  intro i j hij
  refine measure_mono_null (t := {p : P | ¬((p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0) ∧ hn p ≠ 1)})
    ?_ ae_off_lines
  rintro p ⟨⟨⟨x, y⟩, ⟨hx, hy, -⟩, rfl⟩, ⟨⟨u, v⟩, ⟨hu, hv, -⟩, h⟩⟩ ⟨⟨h1, h2, h3⟩, -⟩
  dsimp only at hx hy hu hv
  have h4 := congrArg Prod.fst h
  have h5 := congrArg Prod.snd h
  apply hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp [groupElem, S, T] at h1 h2 h3 h4 h5
       first
        | exact h1 (by linarith)
        | exact h2 (by linarith)
        | exact h3 (by linarith)
        | exact h3 (by linarith) (by linarith))

theorem measurableSet_sector (i : Fin 6) : MeasurableSet (groupElem i '' triP) :=
  ((groupElem i).toHomeomorph.isClosed_image.2 isClosed_triP).measurableSet

theorem setIntegral_sector (i : Fin 6) (f : P → ℝ) :
    ∫ p in groupElem i '' triP, f p = ∫ p in triP, f (groupElem i p) := by
  have h := (measurePreserving_groupElem i).setIntegral_preimage_emb
    (groupElem i).toHomeomorph.measurableEmbedding f (groupElem i '' triP)
  rw [← h, preimage_image_eq _ (groupElem i).injective]

theorem integrableOn_sector {f : P → ℝ} (hf : IntegrableOn f hexP) (i : Fin 6) :
    IntegrableOn (fun p => f (groupElem i p)) triP := by
  have h := ((measurePreserving_groupElem i).integrableOn_comp_preimage
    (groupElem i).toHomeomorph.measurableEmbedding (s := groupElem i '' triP) (f := f)).2
    (hf.mono_set (by rw [hexP_eq_iUnion]; exact subset_iUnion (fun i => groupElem i '' triP) i))
  rwa [preimage_image_eq _ (groupElem i).injective] at h

theorem setIntegral_hexP_sum {f : P → ℝ} (hf : IntegrableOn f hexP) :
    ∫ p in hexP, f p = ∑ i, ∫ p in triP, f (groupElem i p) := by
  have hf' := hf
  rw [hexP_eq_iUnion] at hf' ⊢
  rw [integral_iUnion_ae (fun i => (measurableSet_sector i).nullMeasurableSet)
    aedisjoint_sectors hf', tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => setIntegral_sector i f

theorem setIntegral_hexP {f : P → ℝ} (hf : IntegrableOn f hexP) :
    ∫ p in hexP, f p = 6 * ∫ p in triP, avg f p := by
  rw [setIntegral_hexP_sum hf, ← integral_finsetSum _ fun i _ => integrableOn_sector hf i]
  simp_rw [avg_eq_sum]
  rw [integral_div]
  ring

/-! ### Fundamental domains of the period lattice -/

/-- Integer translations of the torus coordinates. -/
scoped instance instAddActionIntProd : AddAction (ℤ × ℤ) P where
  vadd k u := (u.1 + k.1, u.2 + k.2)
  zero_vadd u := by
    change (u.1 + ((0 : ℤ) : ℝ), u.2 + ((0 : ℤ) : ℝ)) = u
    simp
  add_vadd k l u := by
    change (u.1 + ((k.1 + l.1 : ℤ) : ℝ), u.2 + ((k.2 + l.2 : ℤ) : ℝ)) =
      (u.1 + l.1 + k.1, u.2 + l.2 + k.2)
    push_cast
    ext <;> dsimp only <;> ring

theorem vadd_eq (k : ℤ × ℤ) (u : P) : k +ᵥ u = u + ((k.1 : ℝ), (k.2 : ℝ)) := rfl

theorem period_vadd (k : ℤ × ℤ) (u : P) :
    period (k +ᵥ u) = period u + period ((k.1 : ℝ), (k.2 : ℝ)) := by
  rw [vadd_eq, period_add]

scoped instance instMeasurableConstVAddIntProd : MeasurableConstVAdd (ℤ × ℤ) P where
  measurable_const_vadd k := by
    simp only [vadd_eq]
    exact (continuous_id.add continuous_const).measurable

scoped instance instVAddInvariantMeasureIntProd : VAddInvariantMeasure (ℤ × ℤ) P volume where
  measure_preimage_vadd k s _ := by
    simp only [vadd_eq]
    exact measure_preimage_add_right volume _ s

/-- The half-open unit square with corner `c`. -/
def square (c : P) : Set P := Ico c.1 (c.1 + 1) ×ˢ Ico c.2 (c.2 + 1)

theorem isAddFundamentalDomain_square (c : P) :
    IsAddFundamentalDomain (ℤ × ℤ) (square c) volume where
  nullMeasurableSet := (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
  ae_covers := .of_forall fun u => by
    refine ⟨(-⌊u.1 - c.1⌋, -⌊u.2 - c.2⌋), ?_⟩
    have a1 := Int.floor_le (u.1 - c.1)
    have a2 := Int.lt_floor_add_one (u.1 - c.1)
    have b1 := Int.floor_le (u.2 - c.2)
    have b2 := Int.lt_floor_add_one (u.2 - c.2)
    rw [vadd_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> linarith
  aedisjoint k l hkl := by
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    apply hkl
    obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := hu
    obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := hv
    have h1 : v.1 + l.1 = u.1 + k.1 := congrArg Prod.fst h
    have h2 : v.2 + l.2 = u.2 + k.2 := congrArg Prod.snd h
    have e1 : k.1 < l.1 + 1 := by
      have : (k.1 : ℝ) < l.1 + 1 := by linarith
      exact_mod_cast this
    have e2 : l.1 < k.1 + 1 := by
      have : (l.1 : ℝ) < k.1 + 1 := by linarith
      exact_mod_cast this
    have e3 : k.2 < l.2 + 1 := by
      have : (k.2 : ℝ) < l.2 + 1 := by linarith
      exact_mod_cast this
    have e4 : l.2 < k.2 + 1 := by
      have : (l.2 : ℝ) < k.2 + 1 := by linarith
      exact_mod_cast this
    exact Prod.ext (show k.1 = l.1 by omega) (show k.2 = l.2 by omega)

theorem ae_period {p : P → Prop} (h : ∀ᵐ x, p x) : ∀ᵐ u, p (period u) := by
  have h' : volume {x | ¬p x} = 0 := h
  change volume (periodEquiv ⁻¹' {x | ¬p x}) = 0
  rw [volume_preimage_periodEquiv, h', mul_zero]

/-- **The hexagon is a fundamental domain of the period lattice.** -/
theorem isAddFundamentalDomain_hexU :
    IsAddFundamentalDomain (ℤ × ℤ) hexU volume where
  nullMeasurableSet := isClosed_hexU.measurableSet.nullMeasurableSet
  ae_covers := .of_forall fun u => by
    obtain ⟨m, hm⟩ := exists_hexP (period u)
    refine ⟨m, ?_⟩
    change period (m +ᵥ u) ∈ hexP
    rwa [period_vadd]
  aedisjoint k l hkl := by
    -- a common point is at hexagonal distance exactly one from both centres
    have h0 : ∀ᵐ u : P, hn (period ((-k) +ᵥ u)) ≠ 1 := by
      have h1 : ∀ᵐ u : P, hn (period u) ≠ 1 :=
        ae_period (ae_off_lines.mono fun p hp => hp.2)
      exact (measurePreserving_vadd (-k) (volume : Measure P)).quasiMeasurePreserving.ae h1
    refine measure_mono_null ?_ h0
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, h⟩⟩ hne
    have hu : hn (period u) ≤ 1 := hu
    have hv : hn (period v) ≤ 1 := hv
    apply hne
    dsimp only at h ⊢
    rw [neg_vadd_vadd]
    have e : period (((l - k).1 : ℝ), ((l - k).2 : ℝ)) = period u + -period v := by
      have h' : v + ((l.1 : ℝ), (l.2 : ℝ)) = u + ((k.1 : ℝ), (k.2 : ℝ)) := h
      rw [← period_neg, ← period_add]
      congr 1
      have h1 := congrArg Prod.fst h'
      have h2 := congrArg Prod.snd h'
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      ext
      · simp; linarith
      · simp; linarith
    have h2 := two_le_hn_period (m := l - k) (sub_ne_zero.2 hkl.symm)
    rw [e] at h2
    have h3 := hn_add_le (period u) (-period v)
    rw [hn_neg] at h3
    linarith

theorem ae_eq_square_Icc : square 0 =ᵐ[volume] Set.Icc (0 : P) (1, 1) := by
  rw [← Set.Icc_prod_Icc, Measure.volume_eq_prod]
  simp only [square, Prod.fst_zero, Prod.snd_zero, zero_add]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A function on the plane with the periods of the torus. -/
def Periodic {E : Type*} (F : P → E) : Prop :=
  ∀ (m n : ℤ) (p : P), F (p + period ((m : ℝ), (n : ℝ))) = F p

theorem Periodic.vadd {E : Type*} {F : P → E} (h : Periodic F) (k : ℤ × ℤ) (u : P) :
    F (period (k +ᵥ u)) = F (period u) := by
  rw [period_vadd, h]

/-- The probability area on the torus. -/
theorem integral_Icc_eq_hexU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P → E}
    (h : Periodic F) :
    ∫ u in Set.Icc (0 : P) (1, 1), F (period u) = ∫ u in hexU, F (period u) := by
  rw [← setIntegral_congr_set ae_eq_square_Icc]
  exact (isAddFundamentalDomain_square 0).setIntegral_eq isAddFundamentalDomain_hexU h.vadd

/-- Torus integrals are invariant under translation. -/
theorem integral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P → E}
    (h : Periodic F) (c : P) :
    ∫ u in Set.Icc (0 : P) (1, 1), F (c + period u) =
      ∫ u in Set.Icc (0 : P) (1, 1), F (period u) := by
  rw [← setIntegral_congr_set ae_eq_square_Icc, ← setIntegral_congr_set ae_eq_square_Icc]
  set d := periodEquiv.symm c with hd
  have hc : c = period d := (periodEquiv.apply_symm_apply c).symm
  have h1 : ∫ u in square 0, F (c + period u) = ∫ u in square d, F (period u) := by
    have h2 := (measurePreserving_add_left (volume : Measure P) d).setIntegral_preimage_emb
      (Homeomorph.addLeft d).measurableEmbedding (fun u => F (period u)) (square d)
    rw [← h2]
    have h3 : (fun x => d + x) ⁻¹' square d = square 0 := by
      ext x
      simp [square]
    rw [h3]
    simp only [period_add, hc]
  rw [h1]
  exact (isAddFundamentalDomain_square d).setIntegral_eq (isAddFundamentalDomain_square 0) h.vadd

theorem setIntegral_hexU (f : P → ℝ) :
    ∫ u in hexU, f (period u) = (1 / 3) * ∫ p in hexP, f p := by
  have hmp : MeasurePreserving periodEquiv (volume : Measure P)
      (ENNReal.ofReal (1 / 3) • (volume : Measure P)) :=
    ⟨periodEquiv.continuous.measurable, map_volume_periodEquiv⟩
  have h1 := hmp.setIntegral_preimage_emb periodEquiv.toHomeomorph.measurableEmbedding f hexP
  rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num)] at h1
  exact h1

/-! ### Normalized area of the triangle -/

theorem volume_hexP : volume hexP = 3 := by
  have h1 : volume hexU = 1 := by
    rw [isAddFundamentalDomain_hexU.measure_eq (isAddFundamentalDomain_square 0),
      measure_congr ae_eq_square_Icc, squareArea]
  have h2 := volume_preimage_periodEquiv hexP
  change volume hexU = _ at h2
  rw [h1] at h2
  have h3 : (3 : ENNReal) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc volume hexP = 3 * (ENNReal.ofReal (1 / 3) * volume hexP) := by
        rw [← mul_assoc, h3, one_mul]
    _ = 3 := by rw [← h2, mul_one]

theorem isCompact_hexP : IsCompact hexP := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1, -1) : P)) (b := (1, 1)))
    isClosed_hexP fun p hp => ?_
  obtain ⟨h1, h2, -⟩ := hn_le.1 hp
  rw [abs_le] at h1 h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

theorem volumeReal_triP : volume.real triP = 1 / 2 := by
  have h := setIntegral_hexP (f := fun _ => 1)
    (integrableOn_const (by rw [volume_hexP]; simp))
  have h1 : avg (fun _ => (1 : ℝ)) = fun _ => 1 := by funext p; norm_num [avg]
  rw [h1] at h
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_hexP] at h ⊢
  rw [ENNReal.toReal_ofNat] at h
  linarith

/-- Normalized area in the coordinates `P`. -/
theorem measurePreserving_embed :
    MeasurePreserving embed (ProbabilityTheory.cond (volume : Measure P) triP) (Body.vol tri) := by
  refine ⟨embed.continuous.measurable, ?_⟩
  have hm := embed.toHomeomorph.measurableEmbedding
  have hc := Measure.isAddLeftInvariant_eq_smul ((volume : Measure P).map embed)
    (volume : Measure V)
  have h0 : Measure.addHaarScalarFactor ((volume : Measure P).map embed) (volume : Measure V) ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  set c := Measure.addHaarScalarFactor ((volume : Measure P).map embed) (volume : Measure V)
  have h0' : (c : ENNReal) ≠ 0 := by exact_mod_cast h0
  have hc' : (volume : Measure P).map embed = (c : ENNReal) • (volume : Measure V) := hc
  have htri : embed ⁻¹' tri = triP := by ext p; simp [tri]
  have hK : volume triP = c * volume tri := by
    rw [← htri]
    refine (hm.map_apply _ _).symm.trans ?_
    change (volume : Measure P).map embed tri = _
    rw [hc']; rfl
  have hr : (volume.restrict triP).map embed = (c : ENNReal) • volume.restrict tri := by
    rw [← htri, ← Measure.restrict_smul, ← hc']
    exact (hm.restrict_map _ _).symm
  rw [Body.vol, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.map_smul _ embed.continuous.measurable.aemeasurable, hr, hK, smul_smul,
    ENNReal.mul_inv (.inl h0') (.inl ENNReal.coe_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel h0' ENNReal.coe_ne_top, one_mul]

theorem integral_vol_tri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : V → E) :
    ∫ x, g x ∂Body.vol tri = (2 : ℝ) • ∫ p in triP, g (embed p) := by
  rw [← measurePreserving_embed.integral_comp embed.toHomeomorph.measurableEmbedding g,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
  have h := volumeReal_triP
  rw [measureReal_def] at h
  rw [h]
  norm_num

/-- **Torus integrals fold to the triangle.** -/
theorem integral_torus_eq_tri {F : P → ℝ} (h : Periodic F) (hi : IntegrableOn F hexP) :
    ∫ u in Set.Icc (0 : P) (1, 1), F (period u) =
      ∫ x, avg F (embed.symm x) ∂Body.vol tri := by
  rw [integral_Icc_eq_hexU h, setIntegral_hexU, setIntegral_hexP hi, integral_vol_tri]
  simp only [ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
  ring

end ReflectedFiber.TriangleFold
