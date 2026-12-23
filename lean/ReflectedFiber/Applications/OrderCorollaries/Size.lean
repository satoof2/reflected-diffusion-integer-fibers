import ReflectedFiber.Applications.RawWeights
import FiberMix.Size

/-!
# Width and number of states (co:size)

`paper/scale.tex`, "Size alone gives a range", and `paper/analysis.tex`, "The range of exponents".

* `MoveData.kerDim`: the paper's `q = m - rank A`, with the rank over `ℝ` (`n` columns here).
* `SingleFiber.affDim`: the dimension of the affine span of the integer states.
* `card_le_affDim`, `card_le_kerDim`, `width_le`: `M ≤ (D + 1) ^ r` and `D ≤ L (M - 1)`.
* `size`: `M ^ (2 / q) ≲ mix (1 / 4) ≲ M ^ 2` for both kernels, also with the affine dimension.
-/

noncomputable section

namespace ReflectedFiber

open Module
open scoped Pointwise
open ReflectedFiber.Gaussian (fmMoves)
open FiberMix (Between)

variable {m n : ℕ}

/-- `q = n - rank A` for a matrix with `n` columns. -/
def MoveData.kerDim (D : MoveData m n) : ℕ := n - (D.A.map (Int.cast : ℤ → ℝ)).rank

/-- The dimension of the affine span of the integer states. -/
def SingleFiber.affDim {D : MoveData m n} (S : SingleFiber D) : ℕ :=
  finrank ℝ (affineSpan ℝ (Set.range fun z : S.State => fun i => (z.1 i : ℝ))).direction

namespace OrderCorollaries

/-- Rank and nullity for the real kernel used by FiberMix. -/
theorem finrank_kerReal {I J : Type*} [Fintype I] (A : Matrix J I ℤ) :
    finrank ℝ (FiberMix.kerReal A) = Fintype.card I - (A.map (Int.cast : ℤ → ℝ)).rank := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin
  rw [finrank_fintype_fun_eq_card] at h
  exact (Nat.sub_eq_of_eq_add ((add_comm _ _).trans h).symm).symm

variable {D : MoveData m n}

theorem kerDim_eq (D : MoveData m n) : D.kerDim = finrank ℝ (FiberMix.kerReal D.A) := by
  rw [finrank_kerReal, Fintype.card_fin, MoveData.kerDim]

theorem affDim_eq (S : SingleFiber D) : S.affDim = FiberMix.affDim D.A S.rhs := by
  have hs : (Set.range fun z : S.State => fun i => (z.1 i : ℝ)) -ᵥ
      (Set.range fun z : S.State => fun i => (z.1 i : ℝ)) =
      {v : Fin n → ℝ | ∃ x y : FiberMix.State D.A S.rhs,
        v = fun i => ((x.val i - y.val i : ℤ) : ℝ)} := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨x, y, funext fun i => (Int.cast_sub _ _).symm⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, funext fun i => (Int.cast_sub _ _).symm⟩
  rw [SingleFiber.affDim, direction_affineSpan, vectorSpan, hs]
  rfl

theorem affDim_le_kerDim (S : SingleFiber D) : S.affDim ≤ D.kerDim := by
  rw [affDim_eq, kerDim_eq]
  exact FiberMix.affDim_le_finrank_kerReal _ _

theorem card_le_affDim (S : SingleFiber D) : S.card ≤ (S.width + 1) ^ S.affDim := by
  rw [affDim_eq]
  exact FiberMix.card_state_le_affDim D.A S.rhs

theorem card_le_kerDim (S : SingleFiber D) : S.card ≤ (S.width + 1) ^ D.kerDim := by
  rw [kerDim_eq]
  exact FiberMix.card_state_le_kerReal D.A S.rhs

theorem one_le_affDim (S : SingleFiber D) (h : 1 < S.card) : 1 ≤ S.affDim := by
  have : Nontrivial (FiberMix.State D.A S.rhs) := S.one_lt_card_iff.1 h
  rw [affDim_eq]
  exact FiberMix.one_le_affDim

theorem one_le_kerDim (S : SingleFiber D) (h : 1 < S.card) : 1 ≤ D.kerDim :=
  (one_le_affDim S h).trans (affDim_le_kerDim S)

/-- A simple path between two states at the largest coordinate distance. `L` is the largest entry
of a move. -/
theorem width_le (S : SingleFiber D) : S.width ≤ Geometry.moveBound D * (S.card - 1) := by
  by_cases h : 1 < S.card
  · exact (S.slice h).D_le_L_mul_M_sub_one
  · have h0 : S.width = 0 := Nat.eq_zero_of_not_pos (mt S.width_pos_iff.1 h)
    exact h0 ▸ Nat.zero_le _

/-- The two dimensions which may occur in the lower bound. -/
theorem rpow_card_le (S : SingleFiber D) (h : 1 < S.card) :
    (S.card : ℝ) ^ (2 / (D.kerDim : ℝ)) ≤ 4 * (S.width : ℝ) ^ 2 ∧
      (S.card : ℝ) ^ (2 / (S.affDim : ℝ)) ≤ 4 * (S.width : ℝ) ^ 2 :=
  have hw : 1 ≤ S.width := S.width_pos_iff.2 h
  ⟨FiberMix.rpow_two_div_le_four_mul_sq hw (one_le_kerDim S h) (card_le_kerDim S),
    FiberMix.rpow_two_div_le_four_mul_sq hw (one_le_affDim S h) (card_le_affDim S)⟩

/-- Both kernels at accuracy `1 / 4`, with one pair of constants. -/
theorem both_quarter (D : MoveData m n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S : SingleFiber D, 1 < S.card →
      Between c C (S.mixTime S.P (1 / 4) : ℝ) ((S.width : ℝ) ^ 2) ∧
      Between c C (S.mixTime S.K (1 / 4) : ℝ) ((S.width : ℝ) ^ 2) := by
  obtain ⟨c₁, C₁, _, hc₁, hC₁, _, H₁⟩ := UniformOrder.uniform_order D
  obtain ⟨c₂, C₂, _, hc₂, hC₂, _, H₂⟩ := RawWeights.raw D
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁, fun S h => ?_⟩
  have h1 := (H₁ S h).2.1
  have h2 := (H₂ S h).2.1
  have hY := sq_nonneg (S.width : ℝ)
  exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hY).trans h1.1,
      h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hY)⟩,
    ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hY).trans h2.1,
      h2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)⟩⟩

/-- **Corollary co:size.** The constants depend only on the matrix and the moves. -/
theorem size (D : MoveData m n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S : SingleFiber D, 1 < S.card →
      ∀ T ∈ ({S.mixTime S.P (1 / 4), S.mixTime S.K (1 / 4)} : Set ℕ),
        c * (S.card : ℝ) ^ (2 / (D.kerDim : ℝ)) ≤ T ∧
        c * (S.card : ℝ) ^ (2 / (S.affDim : ℝ)) ≤ T ∧
        (T : ℝ) ≤ C * (S.card : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := both_quarter D
  have hL : 0 ≤ (Geometry.moveBound D : ℝ) := Nat.cast_nonneg _
  refine ⟨c / 4, C * ((Geometry.moveBound D : ℝ) + 1) ^ 2, by positivity, by positivity,
    fun S h T hT => ?_⟩
  have hT' : Between c C (T : ℝ) ((S.width : ℝ) ^ 2) := by
    rcases hT with rfl | rfl
    exacts [(H S h).1, (H S h).2]
  obtain ⟨hq, ha⟩ := rpow_card_le S h
  have hw : (S.width : ℝ) ≤ (Geometry.moveBound D + 1) * S.card := by
    have h1 : S.width ≤ (Geometry.moveBound D + 1) * S.card :=
      (width_le S).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.sub_le _ _))
    exact_mod_cast h1
  have hw2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2
  rw [mul_pow] at hw2
  refine ⟨?_, ?_, ?_⟩
  · linarith [hT'.1, mul_le_mul_of_nonneg_left hq hc.le]
  · linarith [hT'.1, mul_le_mul_of_nonneg_left ha hc.le]
  · rw [mul_assoc]
    exact hT'.2.trans (mul_le_mul_of_nonneg_left hw2 hC.le)

end OrderCorollaries

end ReflectedFiber
