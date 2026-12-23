import ReflectedFiber.Applications.UniformTV

/-! # Uniform inversion of the starting distances

The strict crossings in `paper/spectra.tex` give joint continuity of the inverse. A
subsequence of any violating starts and levels has a limit in the compact parameter set.
Bracketing at that limit and using UniformTV rules out the violation.
-/

open Filter Set Topology
open ReflectedFiber.Contract

namespace ReflectedFiber.UniformThreshold

open Body

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {Λ : BoundedLabels F} {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

private theorem spec (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    {x : S.V} (hx : x ∈ S.body) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    0 < Body.mixTimeFrom S.body q x e ∧
    Body.tv S.body q (Body.mixTimeFrom S.body q x e) x = e ∧
    StrictAntiOn (fun t => Body.tv S.body q t x) (Ioi 0) := by
  obtain ⟨z, hz⟩ := UniformTV.exists_states_tendsto S hx
  exact ⟨(Prescribed.mixTimeFrom_spec Λ hC h hz he).1,
    (Prescribed.mixTimeFrom_spec Λ hC h hz he).2, (Prescribed.tv_profile Λ hC h hz).1⟩

private theorem continuousOn_gap (h : IsHeatKernel S.body C q) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun p : S.V × ℝ => Body.tv S.body q t p.1 - p.2)
      (S.body ×ˢ Ioo (0 : ℝ) 1) :=
  ((Profile.continuousOn_tv S.isCompact_body (Columns.interior_nonempty S) h).comp
    (f := fun p : S.V × ℝ => (t, p.1)) (by fun_prop)
    (fun _ (hp : _ ∈ S.body ×ˢ Ioo (0 : ℝ) 1) => ⟨ht, hp.1⟩)).sub
    continuous_snd.continuousOn

/-- The continuous inverse is jointly continuous in the start and the level. -/
theorem continuousOn_mixTimeFrom (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    ContinuousOn (fun p : S.V × ℝ => Body.mixTimeFrom S.body q p.1 p.2)
      (S.body ×ˢ Ioo (0 : ℝ) 1) := by
  intro p hp
  obtain ⟨hτ, heq, hanti⟩ := spec hC h hp.1 hp.2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨t, hat, htτ⟩ := exists_between (max_lt ha hτ)
    have ht : 0 < t := (le_max_right a 0).trans_lt hat
    have hgap : 0 < Body.tv S.body q t p.1 - p.2 :=
      sub_pos.2 (heq ▸ hanti ht hτ htτ)
    filter_upwards [((continuousOn_gap h ht) p hp).eventually_const_lt hgap,
      self_mem_nhdsWithin] with r hr hrmem
    obtain ⟨hrτ, hreq, hranti⟩ := spec hC h hrmem.1 hrmem.2
    have hlt : t < Body.mixTimeFrom S.body q r.1 r.2 := by
      by_contra! hn
      have : Body.tv S.body q t r.1 ≤
          Body.tv S.body q (Body.mixTimeFrom S.body q r.1 r.2) r.1 :=
        hranti.antitoneOn hrτ ht hn
      rw [hreq] at this
      linarith
    exact (le_max_left a 0).trans_lt (hat.trans hlt)
  · have hb0 := hτ.trans hb
    have hgap : Body.tv S.body q b p.1 - p.2 < 0 :=
      sub_neg.2 (heq ▸ hanti hτ hb0 hb)
    filter_upwards [((continuousOn_gap h hb0) p hp).eventually_lt_const hgap,
      self_mem_nhdsWithin] with r hr hrmem
    obtain ⟨hrτ, hreq, hranti⟩ := spec hC h hrmem.1 hrmem.2
    by_contra! hn
    have : Body.tv S.body q (Body.mixTimeFrom S.body q r.1 r.2) r.1 ≤
        Body.tv S.body q b r.1 := hranti.antitoneOn hb0 hrτ hn
    rw [hreq] at this
    linarith

/-- The continuous mixing time has a positive lower bound on every compact level interval. -/
theorem exists_pos_le_mixTimeFrom (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ c > 0, ∀ x ∈ S.body, ∀ e ∈ Icc a b, c ≤ Body.mixTimeFrom S.body q x e := by
  obtain ⟨c, hc, hsmall⟩ := UniformTV.small_times S Λ hC h (1 - b) (sub_pos.2 hb)
  refine ⟨c, hc, fun x hx e he => ?_⟩
  obtain ⟨ht, heq, -⟩ := spec hC h hx ⟨ha.trans_le he.1, he.2.trans_lt hb⟩
  by_contra! hlt
  have hbig := hsmall (Body.mixTimeFrom S.body q x e) ht hlt.le x hx
  rw [heq] at hbig
  linarith [he.2]

/-- Absolute error in the scaled inverse, uniformly over starts and levels. -/
theorem uniformAbsolute (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ z : F.State k, ∀ e ∈ Icc a b,
      |(F.mixTimeFrom k z e : ℝ) / (F.scale k : ℝ) ^ 2 -
        Body.mixTimeFrom S.body q (S.pos k z) e| < η := by
  classical
  intro η hη
  by_contra! hbad
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop hbad
  choose z e he hbad using hbad
  let p (i : ℕ) : S.V × ℝ := (S.pos (ψ i) (z i), e i)
  have hp (i : ℕ) : p i ∈ S.body ×ˢ Icc a b := ⟨S.pos_mem_body _ _, he i⟩
  obtain ⟨r, hr, φ, hφ, hlim⟩ := (S.isCompact_body.prod isCompact_Icc).tendsto_subseq hp
  let A : Set (S.V × ℝ) := S.body ×ˢ Ioo (0 : ℝ) 1
  have hsub : S.body ×ˢ Icc a b ⊆ A := fun _ hx =>
    ⟨hx.1, ha.trans_le hx.2.1, hx.2.2.trans_lt hb⟩
  have hlimA : Tendsto (p ∘ φ) atTop (𝓝[A] r) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun i => hsub (hp (φ i))⟩
  let τ := Body.mixTimeFrom S.body q r.1 r.2
  obtain ⟨hτ, heq, hanti⟩ := spec hC h (hsub hr).1 (hsub hr).2
  have hc := ((continuousOn_mixTimeFrom hC h) r (hsub hr)).tendsto.comp hlimA
  obtain ⟨l, hl, hlτ⟩ := exists_between (max_lt (sub_lt_self τ (half_pos hη)) hτ)
  obtain ⟨u, hτu, hu⟩ := exists_between (lt_add_of_pos_right τ (half_pos hη))
  have hl0 : 0 < l := (le_max_right _ _).trans_lt hl
  have hu0 : 0 < u := hτ.trans hτu
  have hgl : 0 < Body.tv S.body q l r.1 - r.2 := sub_pos.2 (heq ▸ hanti hl0 hτ hlτ)
  have hgu : 0 < -(Body.tv S.body q u r.1 - r.2) :=
    neg_pos.2 (sub_neg.2 (heq ▸ hanti hτ hu0 hτu))
  let δ := min (Body.tv S.body q l r.1 - r.2) (-(Body.tv S.body q u r.1 - r.2)) / 2
  have hδ : 0 < δ := half_pos (lt_min hgl hgu)
  have hδl : δ ≤ (Body.tv S.body q l r.1 - r.2) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδu : δ ≤ -(Body.tv S.body q u r.1 - r.2) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hleft := (((continuousOn_gap h hl0) r (hsub hr)).tendsto.comp hlimA).eventually_const_lt
    (show δ < Body.tv S.body q l r.1 - r.2 by linarith)
  have hright := (((continuousOn_gap h hu0) r (hsub hr)).tendsto.comp hlimA).eventually_lt_const
    (show Body.tv S.body q u r.1 - r.2 < -δ by linarith)
  have htv := (hψ.tendsto_atTop.comp hφ.tendsto_atTop).eventually
    (UniformTV.uniformTV S Λ hC h δ hδ)
  have hcLower := hc.eventually_const_lt (sub_lt_self τ (half_pos hη))
  have hcUpper := hc.eventually_lt_const (lt_add_of_pos_right τ (half_pos hη))
  obtain ⟨i, hL, hU, htvi, hcL, hcU⟩ :=
    (hleft.and (hright.and (htv.and (hcLower.and hcUpper)))).exists
  let k := ψ (φ i)
  change (∀ t ≥ 0, ∀ w : F.State k,
    |F.tv k (F.clock k t) w - UniformTV.limitTV S.body q t (S.pos k w)| < δ) at htvi
  have hdl := htvi l hl0.le (z (φ i))
  have hdu := htvi u hu0.le (z (φ i))
  rw [UniformTV.limitTV_of_pos hl0, abs_lt] at hdl
  rw [UniformTV.limitTV_of_pos hu0, abs_lt] at hdu
  change δ < Body.tv S.body q l (S.pos k (z (φ i))) - e (φ i) at hL
  change Body.tv S.body q u (S.pos k (z (φ i))) - e (φ i) < -δ at hU
  have hd₁ : e (φ i) < F.tv k (F.clock k l) (z (φ i)) := by linarith [hdl.1]
  have hd₂ : F.tv k (F.clock k u) (z (φ i)) ≤ e (φ i) := by linarith [hdu.2]
  have hs : 0 < (F.scale k : ℝ) ^ 2 := pow_pos (F.scale_cast_pos k) 2
  have hlo : l < (F.mixTimeFrom k (z (φ i)) (e (φ i)) : ℝ) / (F.scale k : ℝ) ^ 2 := by
    have hn := Nat.succ_le_of_lt (Prescribed.lt_mixTimeFrom hd₁ hd₂)
    rw [lt_div_iff₀ hs]
    have hcast : (F.clock k l : ℝ) + 1 ≤ F.mixTimeFrom k (z (φ i)) (e (φ i)) := by
      exact_mod_cast hn
    exact (Nat.lt_floor_add_one _).trans_le hcast
  have hup : (F.mixTimeFrom k (z (φ i)) (e (φ i)) : ℝ) / (F.scale k : ℝ) ^ 2 ≤ u := by
    rw [div_le_iff₀ hs]
    exact (by exact_mod_cast Prescribed.mixTimeFrom_le hd₂ :
      (F.mixTimeFrom k (z (φ i)) (e (φ i)) : ℝ) ≤ F.clock k u).trans
        (Nat.floor_le (mul_nonneg hu0.le hs.le))
  apply (not_lt_of_ge (hbad (φ i)))
  change |(F.mixTimeFrom k (z (φ i)) (e (φ i)) : ℝ) / (F.scale k : ℝ) ^ 2 -
    Body.mixTimeFrom S.body q (S.pos k (z (φ i))) (e (φ i))| < η
  rw [abs_lt]
  change τ - η / 2 < Body.mixTimeFrom S.body q (S.pos k (z (φ i))) (e (φ i)) at hcL
  change Body.mixTimeFrom S.body q (S.pos k (z (φ i))) (e (φ i)) < τ + η / 2 at hcU
  constructor <;> linarith [le_max_left (τ - η / 2) 0]

/-- Relative error in the scaled inverse, uniformly over starts and levels. -/
theorem uniformRelative (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ z : F.State k, ∀ e ∈ Icc a b,
      |(F.mixTimeFrom k z e : ℝ) /
        ((F.scale k : ℝ) ^ 2 * Body.mixTimeFrom S.body q (S.pos k z) e) - 1| < η := by
  intro η hη
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_mixTimeFrom hC h ha hb
  filter_upwards [uniformAbsolute hC h ha hb (η * c) (mul_pos hη hc)] with k hk z e he
  let τ := Body.mixTimeFrom S.body q (S.pos k z) e
  have hle : c ≤ τ := hbound _ (S.pos_mem_body k z) e he
  have hτ := hc.trans_le hle
  rw [← div_div, ← div_self hτ.ne', ← sub_div, abs_div, abs_of_pos hτ, div_lt_iff₀ hτ]
  exact (hk z e he).trans_le (mul_le_mul_of_nonneg_left hle hη.le)

end ReflectedFiber.UniformThreshold
