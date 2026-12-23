import ReflectedFiber.Applications.BoxHeat
import ReflectedFiber.Applications.UnitMargins

/-!
# The clock of a surviving `2 × 2` block

`H ε` is the time of the unit interval with generator `∂²` (`BoxHeat.H`, `BoxHeat.H_spec`).

* `mixTime_equiv`: walks with isomorphic graphs and equally many moves have the same mixing times.
* `square_two_mixTime`: the `2 × 2` tables with margins `L` are the interval walk on `0, …, L`.
* `freeCell_image`, `freeCell_speed`: in the free cell the limit body is the interval `[0, 1]`, and
  the Frobenius speed `δ` becomes the speed `δ / 4`.
* `tendsto_mixTime`: hence `T_L(ε) / L² → H(ε) / (δ / 4)`.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.CellTime

open Finset Filter Topology ThinMargins ThinMargins.ThinMarginData UnitMargins
open ReflectedFiber.Test ReflectedFiber.Applications
open scoped RealInnerProductSpace

/-! ### Isomorphic walks -/

section Equiv

variable {m n m' n' : ℕ} {D : MoveData m n} {D' : MoveData m' n'} {F : FiberFamily D}
  {F' : FiberFamily D'} {k k' : ℕ} (e : F.State k ≃ F'.State k') (hs : D.s = D'.s)
  (hadj : ∀ z w, (F.graph k).Adj z w ↔ (F'.graph k').Adj (e z) (e w))

include hs hadj

theorem P_equiv : (F'.P k').submatrix e e = F.P k := by
  classical
  rw [FiberFamily.P, FiberFamily.P, Gaussian.P_eq_transition (D := D)]
  refine Walk.eq_transition (fun z w h => ?_) fun z => ?_
  · rw [Matrix.submatrix_apply, D'.P_apply_of_ne (e.injective.ne h), MoveData.prob, hs]
    exact if_congr (hadj z w).symm rfl rfl
  · simp only [Matrix.submatrix_apply]
    rw [e.sum_comp fun w => D'.P (F'.rhs k') (e z) w]
    exact D'.sum_P _

theorem mixTime_equiv (ε : ℝ) : F.mixTime k ε = F'.mixTime k' ε := by
  have hp (t : ℕ) (z w : F.State k) : (F.P k ^ t) z w = (F'.P k' ^ t) (e z) (e w) := by
    have h : F.P k = Matrix.reindexAlgEquiv ℝ ℝ e.symm (F'.P k') := (P_equiv e hs hadj).symm
    rw [h, ← map_pow]
    rfl
  have hc : F.card k = F'.card k' := Fintype.card_congr e
  have ht (t : ℕ) : F.worstTV k t = F'.worstTV k' t := by
    refine e.iSup_congr fun z => ?_
    simp only [FiberFamily.tv, hp, hc]
    rw [e.sum_comp fun w => |(F'.P k' ^ t) (e z) w - (F'.card k' : ℝ)⁻¹|]
  simp only [FiberFamily.mixTime, ht]

end Equiv

/-! ### The `2 × 2` tables -/

/-- The table with diagonal entry `z 0` and off-diagonal entry `z 1`. -/
def fill (z : Fin 2 → ℤ) : Fin (2 * 2) → ℤ := vecOfTable fun p => if p.1 = p.2 then z 0 else z 1

theorem fill_apply (z : Fin 2 → ℤ) (i j : Fin 2) :
    fill z (cellEquiv 2 2 (i, j)) = if i = j then z 0 else z 1 := vecOfTable_apply _ _ _

theorem fill_sub (z w : Fin 2 → ℤ) : fill (z - w) = fill z - fill w := by
  funext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv 2 2).surjective a
  simp only [Pi.sub_apply, fill_apply]
  split_ifs <;> rfl

theorem fill_injective : Function.Injective fill := fun z w h => by
  have h0 := congrFun h (cellEquiv 2 2 (0, 0))
  have h1 := congrFun h (cellEquiv 2 2 (0, 1))
  simp only [fill_apply] at h0 h1
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The single rectangle is the image of the single step of the interval. -/
theorem fill_mem_iff (z : Fin 2 → ℤ) :
    fill z ∈ (tableMoveData 2 2 le_rfl le_rfl).moves ↔ z ∈ segData.moves := by
  have h : rectVec 0 1 0 1 = fill ![1, -1] := by
    funext a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv 2 2).surjective a
    rw [fill_apply, rectVec, vecOfTable_apply]
    fin_cases i <;> fin_cases j <;> simp [FiberMix.Rect.rect, FiberMix.Rect.ind]
  rw [mem_tableMoves_iff]
  have e : z ∈ segData.moves ↔ z = ![1, -1] := by simp [segData]
  rw [e, ← fill_injective.eq_iff, ← h]
  constructor
  · rintro ⟨i, k, j, l, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ k = 1 := by omega
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 1 := by omega
    exact h3
  · exact fun h => ⟨0, 1, 0, 1, by decide, by decide, h⟩

/-- The states of the interval as tables with all margins `L = k + 1`. -/
def squareEquiv (k : ℕ) : segFamily.State k ≃ (square 2 le_rfl).family.State k where
  toFun z := ⟨fill z.1, fun a => by
      obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv 2 2).surjective a
      have h := (mem_seg (L := k + 1)).1 z.2
      change 0 ≤ fill z.1 _
      rw [fill_apply]
      split_ifs
      exacts [h.1, h.2.1], by
      have h := ((mem_seg (L := k + 1)).1 z.2).2.2
      have h' : (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ) = k + 1 := by simp [square, dilated]
      refine (square 2 le_rfl).mulVec_eq_rhs_of_sums k _ (fun i => ?_) fun j => ?_
      · change _ = (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ)
        rw [h', Fin.sum_univ_two, fill_apply, fill_apply]
        fin_cases i <;> simp <;> push_cast at h <;> omega
      · change _ = (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ)
        rw [h', Fin.sum_univ_two, fill_apply, fill_apply]
        fin_cases j <;> simp <;> push_cast at h <;> omega⟩
  invFun w := ⟨![w.1 (cellEquiv 2 2 (0, 0)), w.1 (cellEquiv 2 2 (0, 1))],
    (mem_seg (L := k + 1)).2 ⟨w.2.1 _, w.2.1 _, by
      have h := (square 2 le_rfl).state_rowSum_eq k w 0
      have h' : (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ) = k + 1 := by simp [square, dilated]
      rw [h', Fin.sum_univ_two] at h
      push_cast
      exact h⟩⟩
  left_inv z := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact fill_apply z.1 0 0
    · exact fill_apply z.1 0 1
  right_inv w := by
    refine Subtype.ext (funext fun a => ?_)
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv 2 2).surjective a
    have h' : (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ) = k + 1 := by simp [square, dilated]
    have h0 := (square 2 le_rfl).state_rowSum_eq k w 0
    have h1 := (square 2 le_rfl).state_colSum_eq k w 0
    have h2 := (square 2 le_rfl).state_colSum_eq k w 1
    change _ = (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ) at h1
    change _ = (((square 2 le_rfl).rowSum k 0 : ℕ) : ℤ) at h2
    rw [h', Fin.sum_univ_two] at h0 h1 h2
    refine (fill_apply _ i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢ <;> omega

/-- **The `2 × 2` tables with margins `L` are the interval `0, …, L`.** -/
theorem square_two_mixTime (k : ℕ) (ε : ℝ) :
    (square 2 le_rfl).family.mixTime k ε = segFamily.mixTime k ε := by
  symm
  refine mixTime_equiv (squareEquiv k) ?_ (fun z w => ?_) ε
  · rw [show (square 2 le_rfl).moveData.s = Nat.choose 2 2 * Nat.choose 2 2 from
      tableMoveData_s 2 2 _ _]
    simp [MoveData.s, segData]
  · change (w.1 - z.1 ∈ _ ∨ z.1 - w.1 ∈ _) ↔ (fill w.1 - fill z.1 ∈ _ ∨ fill z.1 - fill w.1 ∈ _)
    rw [← fill_sub, ← fill_sub]
    exact or_congr (fill_mem_iff _).symm (fill_mem_iff _).symm

/-- The interval of length `L` in the clock of the generator `∂²`. -/
theorem square_two_tendsto {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => ((square 2 le_rfl).family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (4 * BoxHeat.H ε)) := by
  have h := Interval.mixing_limit h0 h1
  rw [show Interval.H ε = 4 * BoxHeat.H ε by rw [BoxHeat.H]; ring] at h
  simp only [square_two_mixTime]
  exact h

/-! ### A surviving `2 × 2` block -/

section Block

variable {M R N S : ℕ} (d : ThinMarginData 2 M R 2 N S)

/-- **The free cell.** With surviving margins `1, 1` on both sides the entry `X₁₁ / L` ranges over
the unit interval in the limit. -/
theorem freeCell_image (hα : ∀ i, d.α i = 1) (hβ : ∀ j, d.β j = 1) :
    (fun x : E (R * S) => x (cellEquiv R S (Fin.castLE d.hrR 0, Fin.castLE d.hsS 0))) ''
      d.transportPolytope = Set.Icc 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hx.2.2.1 0
    rw [Fin.sum_univ_two, hα] at h
    have h1 := hx.1 (cellEquiv R S (Fin.castLE d.hrR 0, Fin.castLE d.hsS 1))
    exact ⟨hx.1 _, by dsimp only; linarith⟩
  · rintro ⟨h0, h1⟩
    let w : E (R * S) := WithLp.toLp 2 fun a =>
      if ((cellEquiv R S).symm a).1.1 < 2 ∧ ((cellEquiv R S).symm a).2.1 < 2 then
        (if ((cellEquiv R S).symm a).1.1 = ((cellEquiv R S).symm a).2.1 then t else 1 - t) else 0
    have hw (i : Fin R) (j : Fin S) : w (cellEquiv R S (i, j)) =
        if i.1 < 2 ∧ j.1 < 2 then (if i.1 = j.1 then t else 1 - t) else 0 := by simp [w]
    refine ⟨w, ⟨fun a => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
      rw [hw]
      split_ifs
      exacts [h0, sub_nonneg.2 h1, le_rfl]
    · rw [hw, ite_eq_right hij]
    · rw [hα, Fin.sum_univ_two, hw, hw]
      fin_cases i <;> simp
    · rw [hβ, Fin.sum_univ_two, hw, hw]
      fin_cases j <;> simp
    · dsimp only
      rw [hw]
      simp

/-- **The metric of the free cell.** The Frobenius speed `δ` is the speed `δ / 4` of `X₁₁ / L`,
since a unit change of this entry has squared Frobenius norm four. -/
theorem freeCell_speed (δ : ℝ) :
    ⟪(δ • ContinuousLinearMap.id ℝ d.tailScalingLimit.V)
        (d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d 0 0)),
      d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d 0 0)⟫ = δ / 4 := by
  refine (real_inner_smul_left (F := d.tailScalingLimit.V) _ _ δ).trans ?_
  change δ * ⟪d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d 0 0),
    d.tailScalingLimit.V.orthogonalProjectionOnto (unitCell d 0 0)⟫ = _
  rw [inner_projection_unitCell]
  norm_num
  ring

/-- **The time of a surviving `2 × 2` block.** If the scale is `L = 1, 2, …`, the surviving margins
are `L + o(L)` and the Frobenius speed is `δ`, then `T_L(ε) / L² → H(ε) / (δ / 4)`. -/
theorem tendsto_mixTime (hL : ∀ k, d.scale k = k + 1) (hα : ∀ i, d.α i = 1) (hβ : ∀ j, d.β j = 1)
    {δ : ℝ} (hδ : IsEffective d.tailScalingLimit d.tailBoundedLabels
      (δ • ContinuousLinearMap.id ℝ d.tailScalingLimit.V)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (d.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (BoxHeat.H ε / (δ / 4))) := by
  have h2 := mixTime_ratio (effective_free (square 2 le_rfl)) hδ
    (funext fun i => by rw [hα]; simp [square, dilated])
    (funext fun j => by rw [hβ]; simp [square, dilated])
    (funext fun k => (hL k).symm) h0 h1
  have h3 := square_two_tendsto h0 h1
  have hH := (BoxHeat.H_spec h0 h1).1
  have h4 := h2.mul h3
  rw [show divSpeed 2 2 / δ * (4 * BoxHeat.H ε) = BoxHeat.H ε / (δ / 4) by
    rw [show divSpeed 2 2 = 1 by norm_num [divSpeed], div_div_eq_mul_div]; ring] at h4
  refine h4.congr' ?_
  filter_upwards [h3.eventually_ne (by positivity : 4 * BoxHeat.H ε ≠ 0)] with k hk
  exact div_mul_div_cancel₀ fun h => hk (by rw [h, zero_div])

end Block

end ReflectedFiber.CellTime
