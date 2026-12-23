module

public import ReflectedFiber.Applications.TriangleFold.Torus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The folding map

* `fold`: an explicit continuous map of the plane onto the triangle, written with hexagonal
  distances to the orbits of two vertices. It has the periods of the torus, is invariant under the
  reflections and is the identity on the triangle.
* `measurePreserving_fold`: it pushes the probability area of the torus to `Body.vol tri`.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set
open scoped RealInnerProductSpace

/-- The hexagonal distance from `p` to the coset of `c` modulo the periods. -/
def dv (c p : P) : ℝ := ⨅ m : Index, hn (p - c - period ((m.1 : ℝ), (m.2 : ℝ)))

theorem dv_bdd (c p : P) :
    BddBelow (range fun m : Index => hn (p - c - period ((m.1 : ℝ), (m.2 : ℝ)))) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact hn_nonneg _⟩

theorem dv_le (c p : P) (m : Index) : dv c p ≤ hn (p - c - period ((m.1 : ℝ), (m.2 : ℝ))) :=
  ciInf_le (dv_bdd c p) m

theorem dv_le_add (c p q : P) : dv c p ≤ dv c q + hn (p - q) := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun m => ?_
  rw [sub_le_iff_le_add]
  refine (dv_le c p m).trans ?_
  have h := hn_add_le (q - c - period ((m.1 : ℝ), (m.2 : ℝ))) (p - q)
  rwa [show q - c - period ((m.1 : ℝ), (m.2 : ℝ)) + (p - q) =
    p - c - period ((m.1 : ℝ), (m.2 : ℝ)) by abel] at h

theorem continuous_dv (c : P) : Continuous (dv c) := by
  refine (LipschitzWith.of_le_add_mul 2 fun p q => ?_).continuous
  refine (dv_le_add c p q).trans ?_
  have h := hn_le_two_mul (p - q)
  rw [dist_eq_norm]
  push_cast
  linarith

/-- Near the coset representative the distance is the hexagonal norm. -/
theorem dv_eq {c p : P} (h : hn (p - c) ≤ 1) : dv c p = hn (p - c) := by
  refine le_antisymm ?_ (le_ciInf fun m => ?_)
  · have h1 := dv_le c p 0
    have h2 : period (((0 : Index).1 : ℝ), ((0 : Index).2 : ℝ)) = 0 := by simp [period]
    rwa [h2, sub_zero] at h1
  · rcases eq_or_ne m 0 with rfl | hm
    · have h2 : period (((0 : Index).1 : ℝ), ((0 : Index).2 : ℝ)) = 0 := by simp [period]
      rw [h2, sub_zero]
    · have h1 := two_le_hn_period hm
      have h2 := hn_add_le (p - c) (-(p - c - period ((m.1 : ℝ), (m.2 : ℝ))))
      rw [show p - c + -(p - c - period ((m.1 : ℝ), (m.2 : ℝ))) =
        period ((m.1 : ℝ), (m.2 : ℝ)) by abel, hn_neg] at h2
      linarith

theorem dv_period (c p : P) (m n : ℤ) : dv c (p + period ((m : ℝ), (n : ℝ))) = dv c p := by
  have key (p : P) (m n : ℤ) : dv c (p + period ((m : ℝ), (n : ℝ))) ≤ dv c p := by
    refine le_ciInf fun k => (dv_le c _ (k + (m, n))).trans_eq ?_
    congr 1
    have h : period (((k + (m, n)).1 : ℝ), ((k + (m, n)).2 : ℝ)) =
        period ((k.1 : ℝ), (k.2 : ℝ)) + period ((m : ℝ), (n : ℝ)) := by
      rw [← period_add]; congr 1; ext <;> simp
    rw [h]; abel
  refine le_antisymm (key p m n) ?_
  have h := key (p + period ((m : ℝ), (n : ℝ))) (-m) (-n)
  have e : period (((-m : ℤ) : ℝ), ((-n : ℤ) : ℝ)) = -period ((m : ℝ), (n : ℝ)) := by
    rw [← period_neg]; congr 1; ext <;> simp
  rwa [e, add_neg_cancel_right] at h

theorem dv_S {c : P} (hc : c = (1, 0) ∨ c = (0, 1)) (p : P) : dv c (S p) = dv c p := by
  have key (p : P) : dv c (S p) ≤ dv c p := by
    refine le_ciInf fun k => ?_
    rw [← hn_S (p - c - _)]
    rcases hc with rfl | rfl
    · refine (dv_le _ _ (-k.2, -k.1)).trans_eq (congrArg hn ?_)
      ext <;> simp [S, period] <;> ring
    · refine (dv_le _ _ (-k.2 - 1, -k.1 - 1)).trans_eq (congrArg hn ?_)
      ext <;> simp [S, period] <;> ring
  exact le_antisymm (key p) (by simpa only [(groupRelations p).1] using key (S p))

theorem dv_T {c : P} (hc : c = (1, 0) ∨ c = (0, 1)) (p : P) : dv c (T p) = dv c p := by
  have key (p : P) : dv c (T p) ≤ dv c p := by
    refine le_ciInf fun k => ?_
    rw [← hn_T (p - c - _)]
    rcases hc with rfl | rfl
    · refine (dv_le _ _ (k.1, k.1 - k.2 + 1)).trans_eq (congrArg hn ?_)
      ext <;> simp [T, period] <;> ring
    · refine (dv_le _ _ (k.1, k.1 - k.2)).trans_eq (congrArg hn ?_)
      ext <;> simp [T, period] <;> ring
  exact le_antisymm (key p) (by simpa only [(groupRelations p).2.1] using key (T p))

/-- **The folding map.** Its coordinates are one minus the hexagonal distances to the orbits of the
vertices `(1, 0)` and `(0, 1)`. -/
def fold (p : P) : P := (1 - dv (1, 0) p, 1 - dv (0, 1) p)

theorem continuous_fold : Continuous fold :=
  (continuous_const.sub (continuous_dv _)).prodMk (continuous_const.sub (continuous_dv _))

theorem fold_period : Periodic fold := fun m n p => by simp only [fold, dv_period]

theorem fold_S (p : P) : fold (S p) = fold p := by
  simp only [fold, dv_S (.inl rfl), dv_S (.inr rfl)]

theorem fold_T (p : P) : fold (T p) = fold p := by
  simp only [fold, dv_T (.inl rfl), dv_T (.inr rfl)]

theorem fold_groupElem (i : Fin 6) (p : P) : fold (groupElem i p) = fold p := by
  fin_cases i
  · rfl
  · exact fold_S p
  · exact fold_T p
  · exact (fold_S _).trans (fold_T p)
  · exact (fold_T _).trans (fold_S p)
  · exact (fold_S _).trans ((fold_T _).trans (fold_S p))

theorem fold_of_mem {p : P} (hp : p ∈ triP) : fold p = p := by
  obtain ⟨h1, h2, h3⟩ := hp
  have a : hn (p - (1, 0)) = 1 - p.1 := by
    refine le_antisymm (hn_le.2 ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩) ?_
    any_goals simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    have := (neg_abs_le (p - (1, 0)).1).trans' (neg_le_neg (hn_le.1 le_rfl).1)
    simp only [Prod.fst_sub] at this
    linarith
  have b : hn (p - (0, 1)) = 1 - p.2 := by
    refine le_antisymm (hn_le.2 ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩) ?_
    any_goals simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    have := (neg_abs_le (p - (0, 1)).2).trans' (neg_le_neg (hn_le.1 le_rfl).2.1)
    simp only [Prod.snd_sub] at this
    linarith
  unfold fold
  rw [dv_eq (by linarith), dv_eq (by linarith), a, b]
  ext <;> simp

/-- Every point is a translate of a reflected copy of its fold. -/
theorem fold_spec (p : P) : ∃ (m : Index) (i : Fin 6),
    fold p ∈ triP ∧ p + period ((m.1 : ℝ), (m.2 : ℝ)) = groupElem i (fold p) := by
  obtain ⟨m, hm⟩ := exists_hexP p
  obtain ⟨i, q, hq, h⟩ := exists_groupElem hm
  have e : fold p = q := by
    rw [← fold_period m.1 m.2 p, ← h, fold_groupElem, fold_of_mem hq]
  exact ⟨m, i, e ▸ hq, by rw [e, h]⟩

theorem fold_mem (p : P) : fold p ∈ triP := by
  obtain ⟨-, -, h, -⟩ := fold_spec p
  exact h

/-- A periodic function invariant under the reflections is determined by its values on the
triangle. -/
theorem eq_of_invariant {E : Type*} {F : P → E} (hp : Periodic F) (hS : ∀ p, F (S p) = F p)
    (hT : ∀ p, F (T p) = F p) (p : P) : F p = F (fold p) := by
  have hg (i : Fin 6) (p : P) : F (groupElem i p) = F p := by
    fin_cases i
    · rfl
    · exact hS p
    · exact hT p
    · exact (hS _).trans (hT p)
    · exact (hT _).trans (hS p)
    · exact (hS _).trans ((hT _).trans (hS p))
  obtain ⟨m, i, -, h⟩ := fold_spec p
  rw [← hp m.1 m.2 p, h, hg]

/-- The group average leaves functions of the fold unchanged. -/
theorem avg_fold (f : P → ℝ) (p : P) : avg (fun q => f (fold q)) p = f (fold p) := by
  simp only [avg_eq_sum, fold_groupElem, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- The torus, with its probability area, folded onto the triangle. -/
def foldTorus (u : P) : V := embed (fold (period u))

theorem continuous_foldTorus : Continuous foldTorus :=
  embed.continuous.comp (continuous_fold.comp periodEquiv.continuous)

/-- **Folding pushes probability area to probability area.** -/
theorem measurePreserving_fold :
    MeasurePreserving foldTorus (volume.restrict (Set.Icc (0 : P) (1, 1))) (Body.vol tri) := by
  have := Body.isProbabilityMeasure_vol isCompact_tri nonempty_interior_tri
  have hf : IsFiniteMeasure (volume.restrict (Set.Icc (0 : P) (1, 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, squareArea]; exact ENNReal.one_lt_top⟩
  refine ⟨continuous_foldTorus.measurable, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map continuous_foldTorus.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  have hc : Continuous fun p => f (embed (fold p)) :=
    f.continuous.comp (embed.continuous.comp continuous_fold)
  have h := integral_torus_eq_tri (F := fun p => f (embed (fold p)))
    (fun m n p => by simp only [fold_period m n p]) (hc.continuousOn.integrableOn_compact isCompact_hexP)
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [Body.ae_mem_vol isCompact_tri] with x hx
  rw [avg_fold (fun p => f (embed p)), fold_of_mem hx, ContinuousLinearEquiv.apply_symm_apply]

end ReflectedFiber.TriangleFold
