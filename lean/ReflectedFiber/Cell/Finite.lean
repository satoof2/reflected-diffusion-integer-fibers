module

public import ReflectedFiber.Cell
public import ReflectedFiber.Cell.Corrector
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cell problem at finite width

Uniform estimates for the correctors of the label sets, needed to construct recovery functions.

* `corrector`: the normalized minimizer, linear in the longitudinal increments.
* `eventually_label_poincare`: the variance inequality on the label graph, with constant `C w²`.
* `eventually_corrector_variance`: `h⁻¹ ∑ |χ_a|² ≤ C w² ∑ b_g²`. No pointwise bound is claimed.
* `cellMatrix`, `tendsto_cellMatrix`: the bilinear form `(p / h) ∑ q_e(v) q_e(w)` converges to
  `⟪C v, w⟫`.
* `eventually_coercive`: the finite cell forms are uniformly positive definite.
-/

@[expose] public section

open Filter Finset Topology
open ReflectedFiber.Columns ReflectedFiber.Geometry
open scoped RealInnerProductSpace

namespace ReflectedFiber.Cell

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F} (c : Chart S)

/-! ### Correctors -/

/-- The corrector of the label set `S_L`. -/
noncomputable def corrector (k : ℕ) :
    ((Fin n → ℤ) → ℝ) →ₗ[ℝ] (Fin c.e → ℤ) → ℝ :=
  (exists_isCorrector D.moves (sigma c) (c.labels_nonempty k)).choose

theorem isCorrector (k : ℕ) : IsCorrector D.moves (sigma c) (c.labels k) (corrector c k) :=
  (exists_isCorrector D.moves (sigma c) (c.labels_nonempty k)).choose_spec

theorem energyIn_labels (k : ℕ) (χ : (Fin c.e → ℤ) → ℝ) :
    energyIn c k (c.labels k) χ = energy D.moves (sigma c) (c.labels k) 0 χ := by
  refine sum_congr rfl fun g _ => sum_congr rfl fun a ha => ?_
  rw [ite_eq_left (mem_filter.1 ha).1, Pi.zero_apply, zero_add]

/-- A linear functional of the label can be moved from the increments to the potential. With
`g = B r_g + U σ_g` this shows that the increments `⟪v, g⟫` and `⟪v, B r_g⟫` have the same minimum. -/
theorem energy_add_functional {G ι : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset ι)
    (σ : ι → G) (L : Finset G) (b : ι → ℝ) (μ : G →+ ℝ) (χ : G → ℝ) :
    energy B σ L (fun g => b g + μ (σ g)) χ = energy B σ L b (fun a => μ a + χ a) :=
  sum_congr rfl fun g _ => sum_congr rfl fun a _ => by
    dsimp only; rw [map_add]; ring

/-- The label graph is connected: a potential of zero energy is constant. -/
theorem eq_of_energy_eq_zero {k : ℕ} {φ : (Fin c.e → ℤ) → ℝ}
    (h : energy D.moves (sigma c) (c.labels k) 0 φ = 0) :
    ∀ a ∈ c.labels k, ∀ a' ∈ c.labels k, φ a = φ a' := by
  intro a ha a' ha'
  obtain ⟨z, rfl⟩ := c.mem_labels.1 ha
  obtain ⟨z', rfl⟩ := c.mem_labels.1 ha'
  obtain ⟨w⟩ := F.preconnected k z' z
  have h1 := walk_sq_le c (c.labels k) φ w le_rfl fun z _ => lab_mem c k z
  rw [energyIn_labels, h, mul_zero] at h1
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

/-- The normalized minimizer is unique. -/
theorem eq_corrector {k : ℕ} {b : (Fin n → ℤ) → ℝ} {φ : (Fin c.e → ℤ) → ℝ}
    (hφ : ∑ a ∈ c.labels k, φ a = 0)
    (hmin : ∀ ψ, energy D.moves (sigma c) (c.labels k) b φ ≤
      energy D.moves (sigma c) (c.labels k) b ψ) :
    ∀ a ∈ c.labels k, φ a = corrector c k b a :=
  (isCorrector c k).eqOn_of_isLeast (c.labels_nonempty k) (fun _ => eq_of_energy_eq_zero c) hφ hmin

/-! ### The variance inequality -/

theorem one_le_width (k : ℕ) : 1 ≤ c.width k := by
  obtain ⟨a, ha⟩ := c.labels_nonempty k
  rw [Chart.width]
  exact le_add_of_nonneg_right ((norm_nonneg a).trans (le_sup' (fun a => ‖a‖) ha))

theorem supAbs_comb_le (a : Fin c.e → ℤ) :
    (supAbs (comb c.U a) : ℝ) ≤ (∑ t, supAbs (c.U t) : ℕ) * ‖a‖ := by
  rw [← norm_eq_supAbs, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [comb, Finset.sum_apply, Nat.cast_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_comm]
  refine mul_le_mul ?_ (norm_le_pi_norm a t) (norm_nonneg _) (Nat.cast_nonneg _)
  rw [← norm_eq_supAbs]
  exact norm_le_pi_norm _ i

/-- Counting pairs through one member. -/
theorem card_pairs_le {α : Type*} [DecidableEq α] {L : Finset α} {I : Finset (α × α)}
    (f g : α × α → α) (hfg : ∀ p p', f p = f p' → g p = g p' → p = p')
    (hI : ∀ p ∈ I, f p ∈ L) {R : ℕ} (h : ∀ b, #({p ∈ I | f p = b}.image g) ≤ R) :
    #I ≤ R * #L := by
  refine card_le_mul_card_image_of_maps_to hI R fun b _ => ?_
  rw [← card_image_of_injOn (f := g) fun p hp p' hp' hg => hfg p p'
    ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) hg]
  exact h b

/-- Labels `a` for which a point of the segment to a fixed label is close to a fixed label. -/
theorem card_segment_le {k : ℕ} (T : Finset (Fin c.e → ℤ)) {t : ℝ} (ht : 1 / 2 ≤ t) (K : ℕ)
    (u : Fin n → ℝ) (h : ∀ a ∈ T, ∀ i ∈ tight S, |u i - t * slack c k a i| ≤ K) :
    #T ≤ (2 * (4 * K) + 1) ^ n := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨a₀, h₀⟩
  · simp
  refine card_le_of_close c (k := k) T (slack c k a₀) (4 * K) fun a ha i hi => ?_
  have h1 := abs_le.1 (h a ha i hi)
  have h2 := abs_le.1 (h a₀ h₀ i hi)
  have h3 : |t * ((slack c k a i : ℝ) - slack c k a₀ i)| ≤ 2 * K :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)] at h3
  have h4 : |(slack c k a i : ℝ) - slack c k a₀ i| ≤ 4 * K := by
    nlinarith [abs_nonneg ((slack c k a i : ℝ) - slack c k a₀ i)]
  exact_mod_cast h4

/-- **The variance inequality on the label graph**, summed over all pairs of labels. -/
theorem eventually_label_poincare : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ χ : (Fin c.e → ℤ) → ℝ,
    ∑ a ∈ c.labels k, ∑ b ∈ c.labels k, (χ b - χ a) ^ 2 ≤
      C * c.width k ^ 2 * #(c.labels k) * energy D.moves (sigma c) (c.labels k) 0 χ := by
  classical
  obtain ⟨J, T, -, hT⟩ := common_clock D
  let M := ∑ t, supAbs (c.U t)
  let K := J + moveBound D * T
  let R := (2 * (4 * K) + 1) ^ n
  refine ⟨(2 * M + 2 : ℝ) ^ 2 * T ^ 2 * R, by positivity, ?_⟩
  filter_upwards [eventually_exists_complete c] with k ⟨j, hj⟩ χ
  set L := c.labels k with hL
  set W := energy D.moves (sigma c) L 0 χ with hW
  have hW0 : 0 ≤ W := energy_nonneg _ _ _ _ _
  have hw := one_le_width c k
  let q := ⌈2 * M * c.width k⌉₊ + 1
  have hq0 : 0 < q := Nat.succ_pos _
  have hq0' : (0 : ℝ) < q := Nat.cast_pos.2 hq0
  have hq : (q : ℝ) ≤ (2 * M + 2) * c.width k := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * M * c.width k by positivity)).le
    simp only [q]
    push_cast
    linarith
  let P (i : ℕ) (p : (Fin c.e → ℤ) × (Fin c.e → ℤ)) : Finset (Fin c.e → ℤ) :=
    {a' ∈ L | ∀ i' ∈ tight S, |(slack c k a' i' : ℝ) -
      ((1 - (i : ℝ) / q) * slack c k p.1 i' + (i : ℝ) / q * slack c k p.2 i')| ≤ K}
  -- one pair
  have h1 : ∀ p ∈ L ×ˢ L, (χ p.2 - χ p.1) ^ 2 ≤
      q * ∑ i ∈ range q, (T : ℝ) ^ 2 * energyIn c k (P i p) χ := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    let x : F.State k := ⟨_, hj a ha⟩
    let y : F.State k := ⟨_, hj b hb⟩
    have hx : c.lab k x = a := (c.col_lab_of_point rfl).2
    have hy : c.lab k y = b := (c.col_lab_of_point rfl).2
    have hxy : supAbs (x.1 - y.1) ≤ q := by
      change supAbs (c.point k j a - c.point k j b) ≤ q
      rw [point_sub_point]
      have h2 := supAbs_comb_le c (a - b)
      have h3 : ‖a - b‖ ≤ 2 * c.width k :=
        (norm_sub_le _ _).trans (by linarith [c.norm_le_width ha, c.norm_le_width hb])
      have h4 : (supAbs (comb c.U (a - b)) : ℝ) ≤ 2 * M * c.width k :=
        h2.trans ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans_eq (by ring))
      exact (Nat.cast_le.1 (h4.trans (Nat.le_ceil _))).trans (Nat.le_succ _)
    obtain ⟨z, hz0, hzq, hz⟩ := hT _ (F.preconnected k) x y q hq0 hxy
    have h5 : χ b - χ a = ∑ i ∈ range q, (χ (c.lab k (z (i + 1))) - χ (c.lab k (z i))) := by
      rw [sum_range_sub fun i => χ (c.lab k (z i)), hz0, hzq, hx, hy]
    dsimp only
    rw [h5]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_range]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hq0'.le
    obtain ⟨w, hwT, hs⟩ := hz i (mem_range.1 hi)
    refine walk_sq_le c _ χ w hwT fun v hv => mem_filter.2 ⟨lab_mem c k v, fun i' hi' => ?_⟩
    have h6 := hs v hv i'
    have e1 := slack_lab c x hi'
    have e2 := slack_lab c y hi'
    rw [hx] at e1
    rw [hy] at e2
    rw [slack_lab c v hi', e1, e2]
    simpa [K] using h6
  -- multiplicity
  have h2 (i : ℕ) (hi : i < q) : ∀ a' ∈ L, (#{p ∈ L ×ˢ L | a' ∈ P i p} : ℝ) ≤ (R * #L : ℕ) := by
    intro a' _
    refine Nat.cast_le.2 ?_
    have hmem {p} (hp : p ∈ {p ∈ L ×ˢ L | a' ∈ P i p}) : (p.1 ∈ L ∧ p.2 ∈ L) ∧
        ∀ i' ∈ tight S, |(slack c k a' i' : ℝ) -
          ((1 - (i : ℝ) / q) * slack c k p.1 i' + (i : ℝ) / q * slack c k p.2 i')| ≤ K := by
      rw [mem_filter, mem_product] at hp
      exact ⟨hp.1, (mem_filter.1 hp.2).2⟩
    rcases le_total ((i : ℝ) / q) (1 / 2) with ht | ht
    · refine card_pairs_le Prod.snd Prod.fst (fun p p' h h' => Prod.ext h' h)
        (fun p hp => (hmem hp).1.2) fun b => ?_
      refine card_segment_le c (k := k) _ (t := 1 - (i : ℝ) / q) (by linarith) K
        (fun i' => slack c k a' i' - (i : ℝ) / q * slack c k b i') fun a ha i' hi' => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      obtain ⟨hp', he⟩ := mem_filter.1 hp
      subst he
      convert (hmem hp').2 i' hi' using 2
      ring
    · refine card_pairs_le Prod.fst Prod.snd (fun p p' h h' => Prod.ext h h')
        (fun p hp => (hmem hp).1.1) fun b => ?_
      refine card_segment_le c (k := k) _ ht K
        (fun i' => slack c k a' i' - (1 - (i : ℝ) / q) * slack c k b i') fun a ha i' hi' => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      obtain ⟨hp', he⟩ := mem_filter.1 hp
      subst he
      convert (hmem hp').2 i' hi' using 2
      ring
  rw [← sum_product']
  calc ∑ p ∈ L ×ˢ L, (χ p.2 - χ p.1) ^ 2
      ≤ ∑ p ∈ L ×ˢ L, q * ∑ i ∈ range q, (T : ℝ) ^ 2 * energyIn c k (P i p) χ := sum_le_sum h1
    _ = q * ∑ i ∈ range q, (T : ℝ) ^ 2 * ∑ p ∈ L ×ˢ L, energyIn c k (P i p) χ := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ q * ∑ i ∈ range q, (T : ℝ) ^ 2 * ((R * #L : ℕ) * W) := by
      gcongr with i hi
      exact sum_energyIn_le c _ k (P i) χ (h2 i (mem_range.1 hi))
    _ = (q : ℝ) ^ 2 * (T ^ 2 * R * #L * W) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ((2 * M + 2) * c.width k) ^ 2 * (T ^ 2 * R * #L * W) := by gcongr
    _ = _ := by ring

/-- **The corrector in squared mean.** The constant does not depend on `k` or on the increments. -/
theorem eventually_corrector_variance : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ b : (Fin n → ℤ) → ℝ,
    (#(c.labels k) : ℝ)⁻¹ * ∑ a ∈ c.labels k, corrector c k b a ^ 2 ≤
      C * c.width k ^ 2 * ∑ g ∈ D.moves, b g ^ 2 := by
  obtain ⟨C, hC, h⟩ := eventually_label_poincare c
  refine ⟨C, hC, h.mono fun k hk b => ?_⟩
  have h0 : (0 : ℝ) < #(c.labels k) := Nat.cast_pos.2 (card_pos.2 (c.labels_nonempty k))
  have h1 := hk (corrector c k b)
  have h2 := (isCorrector c k).energy_corrector_le b
  have h3 := (isCorrector c k).sum_eq_zero b
  have h4 : ∑ a ∈ c.labels k, ∑ a' ∈ c.labels k, (corrector c k b a' - corrector c k b a) ^ 2 =
      2 * #(c.labels k) * ∑ a ∈ c.labels k, corrector c k b a ^ 2 := by
    have e (a : Fin c.e → ℤ) :
        ∑ a' ∈ c.labels k, (corrector c k b a' - corrector c k b a) ^ 2 =
          ∑ a' ∈ c.labels k, corrector c k b a' ^ 2 + #(c.labels k) * corrector c k b a ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
        ← mul_sum, h3]
      ring
    simp only [e, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  rw [h4] at h1
  have h5 : 0 ≤ ∑ a ∈ c.labels k, corrector c k b a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h6 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [inv_mul_le_iff₀ h0]
  refine le_of_mul_le_mul_left ?_ h0
  nlinarith [mul_nonneg h0.le h5]

/-! ### The matrices at finite width -/

/-- The corrected increment `q_e(v)` of the covector `v` along the edge type `(a, g)`. -/
noncomputable def resid (k : ℕ) (v : E n) (g : Fin n → ℤ) (a : Fin c.e → ℤ) : ℝ :=
  incr v g + corrector c k (incr v) (a + sigma c g) - corrector c k (incr v) a

/-- The bilinear form `(p / h) ∑_e q_e(v) q_e(w)`. -/
noncomputable def cellMatrix (k : ℕ) (v w : E n) : ℝ :=
  D.prob * ((∑ g ∈ D.moves, ∑ a ∈ c.labels k with a + sigma c g ∈ c.labels k,
    resid c k v g a * resid c k w g a) / #(c.labels k))

theorem incr_add (v w : E n) : incr (v + w) = incr v + incr w :=
  funext fun _ => inner_add_left _ _ _

theorem incr_smul (r : ℝ) (v : E n) : incr (r • v) = r • incr v :=
  funext fun _ => real_inner_smul_left _ _ _

theorem resid_add (k : ℕ) (v w : E n) (g a) :
    resid c k (v + w) g a = resid c k v g a + resid c k w g a := by
  simp only [resid, incr_add, map_add, Pi.add_apply]
  ring

theorem resid_smul (k : ℕ) (r : ℝ) (v : E n) (g a) :
    resid c k (r • v) g a = r * resid c k v g a := by
  simp only [resid, incr_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The diagonal of the bilinear form is the minimum of the finite cell problem. -/
theorem cellMatrix_self (k : ℕ) (v : S.V) : cellMatrix c k v v = S.widthForm k v := by
  rw [widthForm_eq c, (isCorrector c k).iInf_energy, cellMatrix, energy]
  simp only [resid, sq]

theorem cellMatrix_add_left (k : ℕ) (v v' w : E n) :
    cellMatrix c k (v + v') w = cellMatrix c k v w + cellMatrix c k v' w := by
  simp only [cellMatrix, resid_add, add_mul, sum_add_distrib]
  ring

theorem cellMatrix_smul_left (k : ℕ) (r : ℝ) (v w : E n) :
    cellMatrix c k (r • v) w = r * cellMatrix c k v w := by
  simp only [cellMatrix, resid_smul, mul_assoc, ← mul_sum]
  ring

theorem cellMatrix_comm (k : ℕ) (v w : E n) : cellMatrix c k v w = cellMatrix c k w v := by
  simp only [cellMatrix, mul_comm (resid c k v _ _)]

theorem cellMatrix_add_right (k : ℕ) (v w w' : E n) :
    cellMatrix c k v (w + w') = cellMatrix c k v w + cellMatrix c k v w' := by
  rw [cellMatrix_comm, cellMatrix_add_left, cellMatrix_comm c k w, cellMatrix_comm c k w']

/-- The finite matrices converge to the effective matrix, entry by entry. -/
theorem tendsto_cellMatrix (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C)
    (v w : S.V) : Tendsto (fun k => cellMatrix c k v w) atTop (𝓝 ⟪C v, w⟫) := by
  have h := ((tendsto_widthForm S Λ hC (v + w)).sub (tendsto_widthForm S Λ hC v)).sub
    (tendsto_widthForm S Λ hC w) |>.div_const 2
  convert h using 2 with k
  · rw [← cellMatrix_self c, ← cellMatrix_self c, ← cellMatrix_self c, Submodule.coe_add,
      cellMatrix_add_left, cellMatrix_add_right, cellMatrix_add_right, cellMatrix_comm c k w v]
    ring
  · have h1 : ⟪C w, v⟫ = ⟪C v, w⟫ := (hC.symm w v).trans (real_inner_comm _ _)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1]
    ring

/-- A positive definite form on a finite-dimensional space is coercive. -/
theorem exists_coercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (C : V →L[ℝ] V) (hC : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪C v, v⟫ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
  have hne : (Metric.sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne
    (f := fun v => ⟪C v, v⟫) (by fun_prop)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨⟪C u, u⟫, hC u hu0, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'])
  simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at h
  calc ⟪C u, u⟫ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪C v, v⟫)) * ‖v‖ ^ 2 := by gcongr
    _ = ⟪C v, v⟫ := by field_simp

/-- **Uniform coercivity** of the finite cell forms, whatever the number of labels. -/
theorem eventually_coercive (S : ScalingLimit F) (Λ : BoundedLabels F) :
    ∃ γ > 0, ∀ᶠ k in atTop, ∀ v : S.V, γ * ‖v‖ ^ 2 ≤ S.widthForm k v := by
  obtain ⟨c⟩ := nonempty_chart S
  obtain ⟨C, hC⟩ := exists_isEffective S Λ
  obtain ⟨γ, hγ, hcoer⟩ := exists_coercive C hC.pos
  let b := stdOrthonormalBasis ℝ S.V
  let N := Fintype.card (Fin (Module.finrank ℝ S.V))
  have hN : (0 : ℝ) < N ^ 2 + 1 := by positivity
  have hδ : 0 < γ / 2 / (N ^ 2 + 1) := by positivity
  have hev : ∀ᶠ k in atTop, ∀ i j,
      |cellMatrix c k (b i : S.V) (b j : S.V) - ⟪C (b i), b j⟫| < γ / 2 / (N ^ 2 + 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h := Metric.tendsto_nhds.1 (tendsto_cellMatrix c Λ hC (b i) (b j)) _ hδ
    simpa only [Real.dist_eq] using h
  refine ⟨γ / 2, half_pos hγ, hev.mono fun k hk v => ?_⟩
  -- both forms are bilinear in the coordinates of `v`
  let B : LinearMap.BilinForm ℝ S.V := LinearMap.mk₂ ℝ
    (fun v w : S.V => cellMatrix c k v w - ⟪C v, w⟫)
    (fun v v' w => by
      rw [Submodule.coe_add, cellMatrix_add_left, map_add, inner_add_left]; ring)
    (fun r v w => by
      have h1 : ⟪C (r • v), w⟫ = r * ⟪C v, w⟫ := by
        rw [map_smul]; exact real_inner_smul_left (C v) w r
      rw [h1, Submodule.coe_smul, cellMatrix_smul_left, smul_eq_mul, mul_sub])
    (fun v w w' => by
      rw [Submodule.coe_add, cellMatrix_add_right, inner_add_right]; ring)
    (fun r v w => by
      rw [Submodule.coe_smul, cellMatrix_comm, cellMatrix_smul_left, real_inner_smul_right,
        smul_eq_mul, cellMatrix_comm c k w]
      ring)
  have hB : |B v v| ≤ γ / 2 * ‖v‖ ^ 2 := by
    have e : B v v = ∑ i, ∑ j, ⟪b i, v⟫ * (⟪b j, v⟫ * B (b i) (b j)) := by
      conv_lhs => rw [← b.sum_repr' v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    have hbi (i) : |⟪b i, v⟫| ≤ ‖v‖ := by
      simpa using abs_real_inner_le_norm (b i) v
    rw [e]
    calc |∑ i, ∑ j, ⟪b i, v⟫ * (⟪b j, v⟫ * B (b i) (b j))|
        ≤ ∑ i, ∑ j, |⟪b i, v⟫ * (⟪b j, v⟫ * B (b i) (b j))| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin (Module.finrank ℝ S.V), ∑ _j : Fin (Module.finrank ℝ S.V),
          ‖v‖ * (‖v‖ * (γ / 2 / (N ^ 2 + 1))) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (hbi i) (mul_le_mul (hbi j) (hk i j).le (abs_nonneg _) (norm_nonneg _))
            (by positivity) (norm_nonneg _)
      _ = (N ^ 2 / (N ^ 2 + 1)) * (γ / 2 * ‖v‖ ^ 2) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, N]
          field_simp
      _ ≤ γ / 2 * ‖v‖ ^ 2 := by
          refine mul_le_of_le_one_left (by positivity) ((div_le_one hN).2 (by linarith))
  have h1 := hcoer v
  have h2 := (abs_le.1 hB).1
  have h3 : B v v = S.widthForm k v - ⟪C v, v⟫ := by
    rw [← cellMatrix_self c]
    rfl
  linarith

end ReflectedFiber.Cell
