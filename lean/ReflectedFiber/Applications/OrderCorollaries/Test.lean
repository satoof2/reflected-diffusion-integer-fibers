import ReflectedFiber.Applications.OrderCorollaries

/-! Checks for OrderCorollaries: the hypotheses are satisfied by explicit fibers, and the types and axioms
of the public statements. -/

noncomputable section

open Filter ReflectedFiber ReflectedFiber.OrderCorollaries

/-- The two boxes `6 × 6` and `18 × 2` of the figure in Chapter 9: the same matrix and moves, 36
states, widths 5 and 17. -/
example : ∃ S T : SingleFiber (gridData 2 two_pos), S.card = 36 ∧ T.card = 36 ∧
    S.width = 5 ∧ T.width = 17 := by
  refine ⟨grid two_pos ![6, 6] (by decide), grid two_pos ![18, 2] (by decide), ?_, ?_, ?_, ?_⟩
  · simp [card_grid]
  · simp [card_grid]
  · exact width_grid_of_le _ _ _ 0 (by decide)
  · exact width_grid_of_le _ _ _ 0 (by decide)

/-- The path with `k + 2` states. -/
def path (k : ℕ) : SingleFiber (gridData 1 one_pos) :=
  grid one_pos (fun _ => k + 2) fun _ => Nat.le_add_left 2 k

theorem width_path (k : ℕ) : (path k).width = k + 1 := width_grid_of_le _ _ _ 0 fun _ => le_rfl

theorem card_path (k : ℕ) : (path k).card = k + 2 := by simp [path, card_grid]

/-- The hypothesis of `noCutoff` holds for paths. -/
example : ¬ Cutoff (fun k => (path k).mixTime (path k).P) ∧
    ¬ Cutoff (fun k => (path k).mixTime (path k).K) :=
  noCutoff path (by simpa only [width_path] using tendsto_add_atTop_nat 1)

/-- The hypothesis of `not_expander` and `not_rapid` holds for paths. -/
example : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ Set.range path, 1 < S.card → δ ≤ 1 - absRate S :=
  not_expander _ fun N => ⟨path N, ⟨N, rfl⟩, by rw [card_path]; omega⟩

/-- For `q = 1` the two bounds of co:size agree: a path with `M` states takes order `M ^ 2` steps. -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k,
    c * ((k + 2 : ℕ) : ℝ) ^ 2 ≤ (path k).mixTime (path k).P (1 / 4) ∧
      ((path k).mixTime (path k).P (1 / 4) : ℝ) ≤ C * ((k + 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := size (gridData 1 one_pos)
  refine ⟨c, C, hc, hC, fun k => ?_⟩
  have h := H (path k) (by rw [card_path]; omega) _ (.inl rfl)
  rw [kerDim_gridData, card_path, Nat.cast_one, div_one, Real.rpow_two] at h
  exact ⟨h.1, h.2.2⟩

/-- Two different lists for the same matrix: the unit exchange, and the exchange with its double. -/
def oneMove : MoveData 1 2 where
  A := !![1, 1]
  moves := {![1, -1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

def twoMoves : MoveData 1 2 where
  A := !![1, 1]
  moves := {![1, -1], ![2, -2]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- Every fiber connected by the first list is connected by the second, so `basis` applies to both. -/
def addMove (S : SingleFiber oneMove) : SingleFiber twoMoves where
  rhs := S.rhs
  finite := S.finite
  nonempty := S.nonempty
  preconnected := by
    have hle : (oneMove.fiberGraph S.rhs : SimpleGraph (twoMoves.fiber S.rhs)) ≤
        twoMoves.fiberGraph S.rhs := fun x y h => by
      have h' : y.1 - x.1 ∈ oneMove.moves ∨ x.1 - y.1 ∈ oneMove.moves := h
      have hs : oneMove.moves ⊆ twoMoves.moves := by decide
      exact h'.imp (@hs _) (@hs _)
    exact SimpleGraph.Preconnected.mono hle S.preconnected

example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S : SingleFiber oneMove, 1 < S.card →
    Comparable S (addMove S) c C (1 / 4) := by
  obtain ⟨c, C, _, hc, hC, _, H⟩ := basis oneMove twoMoves rfl
  exact ⟨c, C, hc, hC, fun S h => (H S (addMove S) rfl h).1⟩

example : oneMove.moves ≠ twoMoves.moves ∧ ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
    ∀ (S₁ : SingleFiber oneMove) (S₂ : SingleFiber twoMoves), S₁.rhs = S₂.rhs → 1 < S₁.card →
      Comparable S₁ S₂ c C (1 / 4) ∧
      (d₀ ≤ S₁.width → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → Comparable S₁ S₂ c C ε) :=
  ⟨by decide, basis oneMove twoMoves rfl⟩

#print MoveData.kerDim
#print SingleFiber.affDim
#print Comparable
#print Quarter
#print Cutoff
#print absRate
#check @basis
#check @basis_fixed
#check @card_le_affDim
#check @card_le_kerDim
#check @width_le
#check @size
#check @sharp
#check @slow_mode
#check @noCutoff
#check @isGreatest_absRate
#check @absGap_le
#check @tendsto_rpow_div_log
#check @not_rapid
#check @not_expander
#print axioms basis
#print axioms basis_fixed
#print axioms card_le_affDim
#print axioms card_le_kerDim
#print axioms width_le
#print axioms size
#print axioms sharp
#print axioms slow_mode
#print axioms noCutoff
#print axioms isGreatest_absRate
#print axioms absGap_le
#print axioms tendsto_rpow_div_log
#print axioms not_rapid
#print axioms not_expander
