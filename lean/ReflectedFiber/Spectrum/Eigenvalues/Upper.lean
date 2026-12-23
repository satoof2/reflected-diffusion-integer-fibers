module

public import ReflectedFiber.Spectrum.Transfer
public import ReflectedFiber.Spectrum.Eigenvalues.Combination
public import ReflectedFiber.Spectrum.Eigenvalues.Limit
import ReflectedFiber.Spectrum.Gram
import ReflectedFiber.Columns

/-!
# Upper limit of the discrete eigenvalues

The recovery sequences of the first `i + 1` limit eigenfunctions span the discrete trial space.
Recovery is only available for the energy of each function. The mixed energies converge because the
lower bound applies to the sum and to the difference of two recovery sequences.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {C : S.V →L[ℝ] S.V} {β : ℕ → ℝ} {u : ℕ → S.V → ℝ}

/-- The lower energy bound on combinations of sequences converging to eigenfunctions. -/
theorem sum_eigenvalue_le_of_frequently (hC : Body.IsPosDef C) (hL : Contract.EnergyLower S C)
    (hs : Body.IsSpectrum S.body C β u) {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Function.Injective r) {f : ι → ∀ k, F.State k → ℝ}
    (hf : ∀ j, S.Strong (f j) (u (r j))) (c : ι → ℝ) {J : ℝ}
    (hJ : ∃ᶠ k in atTop, F.energy k (fun z => ∑ j, c j * f j k z) ≤ J) :
    ∑ j, β (r j) * c j ^ 2 ≤ J := by
  obtain ⟨G, hG, hGJ⟩ := hL _ _
    (Compact.Strong.weak (Compact.measureLimit S) (strong_sum hf c)) J hJ
  rwa [form_eigen_sum S.isCompact_body ((Columns.convex_K S).linear_preimage S.V.subtype) hC hs hr
    c hG] at hGJ

/-- **Mixed energies of recovery sequences vanish in the limit.** -/
theorem tendsto_energyForm_zero (hC : Body.IsPosDef C) (hL : Contract.EnergyLower S C)
    (hs : Body.IsSpectrum S.body C β u) {a b : ℕ} (hab : a ≠ b) {f g : ∀ k, F.State k → ℝ}
    (hf : S.Strong f (u a)) (hg : S.Strong g (u b))
    (hfe : Tendsto (fun k => F.energy k (f k)) atTop (𝓝 (β a)))
    (hge : Tendsto (fun k => F.energy k (g k)) atTop (𝓝 (β b))) :
    Tendsto (fun k => Energy.energyForm F k (f k) (g k)) atTop (𝓝 0) := by
  have hr : Function.Injective ![a, b] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]
  -- the two signs at once
  have key (s : ℝ) (hs1 : s ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ k in atTop, -δ < s * Energy.energyForm F k (f k) (g k) := by
    by_contra hbad
    have h1 := Filter.not_eventually.1 hbad
    have h2 := (hfe.eventually_lt_const (show β a < β a + δ / 2 by linarith)).and
      (hge.eventually_lt_const (show β b < β b + δ / 2 by linarith))
    have h3 : ∃ᶠ k in atTop, F.energy k (fun z => ∑ j, ![1, s] j * ![f, g] j k z) ≤
        β a + β b - δ := by
      refine (h1.and_eventually h2).mono fun k hk => ?_
      obtain ⟨h4, h5, h6⟩ := hk
      rw [energy_sum]
      have h7 : Energy.energyForm F k (g k) (f k) = Energy.energyForm F k (f k) (g k) := by
        have e (f g : F.State k → ℝ) : Energy.energyForm F k f g =
            (F.scale k : ℝ) ^ 2 * (F.inner k f g - F.inner k f ((F.P k).mulVec g)) :=
          congrArg _ (Compact.inner_sub_right F f g _)
        rw [e, e, Compact.inner_comm F (g k) (f k), Energy.inner_mulVec_comm]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Energy.energyForm_self, h7]
      have h8 := not_lt.1 h4
      have h9 : F.energy k (g k) * (s * s) = F.energy k (g k) := by rw [← sq, hs1, mul_one]
      rw [h9]
      linarith
    have h4 := sum_eigenvalue_le_of_frequently hC hL hs hr (f := ![f, g])
      (fun j => by fin_cases j; exacts [hf, hg]) ![1, s] h3
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hs1] at h4
    linarith
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [key 1 (by norm_num) hδ, key (-1) (by norm_num) hδ] with k h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- **Upper limit.** `limsup λ_{L,i} ≤ β i`, with multiplicity. -/
theorem eventually_eigenvalue_lt (hC : Body.IsPosDef C) (hL : Contract.EnergyLower S C)
    (hU : Contract.EnergyUpper S C) (hs : Body.IsSpectrum S.body C β u) (i : ℕ)
    (hcard : ∀ᶠ k in atTop, i < F.card k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, F.eigenvalue k i < β i + ε := by
  classical
  have hβ := Neumann.isSpectrum_nonneg hC hs
  have hrec (j : ℕ) : ∃ f, S.Strong f (u j) ∧
      Tendsto (fun k => F.energy k (f k)) atTop (𝓝 (β j)) := by
    obtain ⟨G, hG, hG'⟩ := hs.eigen j
    obtain ⟨f, hf, hfe⟩ := hU _ G hG
    refine ⟨f, hf, ?_⟩
    rwa [hG' _ _ hG, hs.orthonormal, ite_eq_left rfl, mul_one] at hfe
  choose f hf hfe using hrec
  have hgram (a b : Fin (i + 1)) : Tendsto (fun k => F.inner k (f a k) (f b k)) atTop
      (𝓝 (if a = b then 1 else 0)) := by
    have h := Compact.Strong.tendsto_inner (Compact.measureLimit S) (hf a) (hf b)
    rw [hs.orthonormal] at h
    simpa only [Fin.val_inj] using h
  have hen (a b : Fin (i + 1)) : Tendsto (fun k => Energy.energyForm F k (f a k) (f b k)) atTop
      (𝓝 (if a = b then β a else 0)) := by
    split_ifs with h
    · subst h; exact hfe a
    · exact tendsto_energyForm_zero hC hL hs (fun e => h (Fin.ext e)) (hf a) (hf b) (hfe a) (hfe b)
  refine eventually_eigenvalue_lt_of_trial_spaces hcard (fun ε hε => ?_) hε
  -- an error `η` in both quadratic forms
  have hd : 0 < 1 + β i + ε := by linarith [hβ i]
  let η := ε / (1 + β i + ε)
  have hη : 0 < η := div_pos hε hd
  have hηe : β i + η = (β i + ε) * (1 - η) := by
    have : η * (1 + β i + ε) = ε := div_mul_cancel₀ _ hd.ne'
    linear_combination this
  have hη1 : 0 < 1 - η := by
    have : η < 1 := (div_lt_one hd).2 (by linarith [hβ i])
    linarith
  filter_upwards [eventually_quadratic_close hgram hη, eventually_quadratic_close hen hη]
    with k h1 h2
  have hN (c : Fin (i + 1) → ℝ) : (1 - η) * ∑ j, c j ^ 2 ≤
      F.inner k (fun z => ∑ j, c j * f j k z) (fun z => ∑ j, c j * f j k z) := by
    rw [inner_sum]
    have h3 : ∑ a : Fin (i + 1), ∑ b, (if a = b then (1 : ℝ) else 0) * (c a * c b) = ∑ j, c j ^ 2 := by
      simp [sq]
    have h4 := (abs_le.1 (h1 c)).1
    rw [h3] at h4
    linarith
  have hE (c : Fin (i + 1) → ℝ) : F.energy k (fun z => ∑ j, c j * f j k z) ≤
      (β i + η) * ∑ j, c j ^ 2 := by
    rw [energy_sum]
    have h3 : ∑ a : Fin (i + 1), ∑ b, (if a = b then β a else 0) * (c a * c b) ≤ β i * ∑ j, c j ^ 2 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (hs.mono (Nat.lt_succ_iff.1 j.2)) (sq_nonneg _)
    have h4 := (abs_le.1 (h2 c)).2
    linarith
  let x : Fin (i + 1) → EuclideanSpace ℝ (F.State k) := fun j => WithLp.toLp 2 (f j k)
  have hx (c : Fin (i + 1) → ℝ) :
      WithLp.ofLp (∑ j, c j • x j) = fun z => ∑ j, c j * f j k z := by
    funext z
    simp only [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hli : LinearIndependent ℝ x := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    have h3 := hN c
    rw [← hx c, hc] at h3
    have h4 : F.inner k (WithLp.ofLp (0 : EuclideanSpace ℝ (F.State k)))
        (WithLp.ofLp (0 : EuclideanSpace ℝ (F.State k))) = 0 := by simp [FiberFamily.inner]
    rw [h4] at h3
    have h5 : ∑ j, c j ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h3 hη1
    have h6 := (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ j)).trans h5
    exact pow_eq_zero_iff two_ne_zero |>.1 (h6.antisymm (sq_nonneg _))
  refine ⟨Submodule.span ℝ (Set.range x), ?_, fun y hy => ?_⟩
  · rw [finrank_span_eq_card hli]; simp
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
    rw [hx c]
    refine (hE c).trans ?_
    rw [hηe, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hN c) (by linarith [hβ i])

end ReflectedFiber.Spectrum
