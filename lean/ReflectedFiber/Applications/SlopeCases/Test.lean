import ReflectedFiber.Applications.SlopeCases

/-!
# Statements, axioms and instances
-/

namespace ReflectedFiber.SlopeCases.Test

open Filter Set Topology ReflectedFiber.Contract

/-! ### One integral slope solution without total unimodularity

`2 x + y = L` with the move `(1, -2)`. The slope body is the segment from `(1/2, 0)` to `(0, 1)`. -/

namespace Coin

def data : MoveData 1 2 where
  A := !![2, 1]
  moves := {![1, -2]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

theorem mem_fiber {L : ℤ} {z : Fin 2 → ℤ} :
    z ∈ data.fiber ![L] ↔ (0 ≤ z 0 ∧ 0 ≤ z 1) ∧ 2 * z 0 + z 1 = L := by
  simp [MoveData.mem_fiber, data, funext_iff, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]

def state (L i : ℕ) (hi : 2 * i ≤ L) : data.fiber ![(L : ℤ)] :=
  ⟨![i, L - 2 * i], mem_fiber.2 ⟨⟨by simp, by simp; omega⟩, by simp⟩⟩

theorem exists_state {L : ℕ} (z : data.fiber ![(L : ℤ)]) : ∃ i, ∃ hi : 2 * i ≤ L, z = state L i hi := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨h0, h1⟩, h2⟩ := mem_fiber.1 hz
  refine ⟨(z 0).toNat, by omega, Subtype.ext (funext fun j => ?_)⟩
  fin_cases j <;> simp [state] <;> omega

theorem reachable (L i : ℕ) (hi : 2 * i ≤ L) :
    (data.fiberGraph ![(L : ℤ)]).Reachable (state L 0 (by omega)) (state L i hi) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ?_))
    simp only [state, data, Finset.mem_singleton]
    funext j
    fin_cases j <;> simp <;> ring

noncomputable def family : FiberFamily data where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  rhs k := ![((k + 1 : ℕ) : ℤ)]
  finite k := by
    refine (Set.finite_Icc (0 : Fin 2 → ℤ) fun _ => ((k + 1 : ℕ) : ℤ)).subset fun z hz => ?_
    obtain ⟨⟨h0, h1⟩, h2⟩ := mem_fiber.1 hz
    refine ⟨hz.1, fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  nonempty k := ⟨_, (state (k + 1) 0 (by omega)).2⟩
  preconnected k z y := by
    obtain ⟨i, hi, rfl⟩ := exists_state z
    obtain ⟨j, hj, rfl⟩ := exists_state y
    exact (reachable _ i hi).symm.trans (reachable _ j hj)

theorem isAffine : IsAffine family ![1] ![0] 1 where
  scale_eq _ := rfl
  rhs_eq k i := by fin_cases i; simp [family]

theorem half_mem : (WithLp.toLp 2 ![1 / 2, 0] : E 2) ∈ slopeBody data ![1] := by
  simp [slopeBody, data, Fin.forall_fin_two, Fin.sum_univ_two]

theorem unit_mem : (WithLp.toLp 2 ![0, 1] : E 2) ∈ slopeBody data ![1] := by
  simp [slopeBody, data, Fin.forall_fin_two, Fin.sum_univ_two]

theorem nontrivial : (slopeBody data ![1]).Nontrivial :=
  ⟨_, half_mem, _, unit_mem, fun h => by simpa using congrArg (fun x : E 2 => x 0) h⟩

/-- `(1/2, 0)` is a vertex, so `1` is not a common denominator of the vertices. -/
theorem half_extreme :
    (WithLp.toLp 2 ![1 / 2, 0] : E 2) ∈ extremePoints ℝ (slopeBody data ![1]) := by
  refine mem_extremePoints.2 ⟨half_mem, ?_⟩
  have key (x : E 2) (hx : x ∈ slopeBody data ![1]) (h : x 1 = 0) :
      x = WithLp.toLp 2 ![1 / 2, 0] := by
    have h1 := hx.2 0
    simp [data, Fin.sum_univ_two, h] at h1
    ext i
    fin_cases i <;> simp <;> linarith
  rintro x hx y hy ⟨s, t, hs, ht, -, h⟩
  have h1 := congrArg (fun x : E 2 => x 1) h
  simp at h1
  have h2 := mul_nonneg hs.le (hx.1 1)
  have h3 := mul_nonneg ht.le (hy.1 1)
  exact ⟨key x hx ((mul_eq_zero.1 (by linarith : s * x 1 = 0)).resolve_left hs.ne'),
    key y hy ((mul_eq_zero.1 (by linarith : t * y 1 = 0)).resolve_left ht.ne')⟩

theorem not_unimodular : ¬ data.A.IsTotallyUnimodular := fun h => by
  have := h.apply 0 0
  simp [data, SignType.range_eq] at this

/-- The single limit exists by adding `(0, 1)` at each step. -/
example {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : ∃ τ, 0 < τ ∧
    Tendsto (fun k => (family.mixTime k ε : ℝ) / (family.scale k : ℝ) ^ 2) atTop (𝓝 τ) :=
  single_limit (w := ![0, 1]) isAffine nontrivial (by simp [Pi.le_def, Fin.forall_fin_two])
    (by simp [data, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) e0 e1

end Coin

/-! ### The other instances -/

/-- The four-variable family of Period: `d` is a feasible dilation, hence a period. -/
example {d : ℕ} (hd : 0 < d) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ τ, HasCoefficient (Period.family d hd) ε τ ∧ (∀ L, 0 < τ L) ∧ ∀ L, τ (L + d) = τ L := by
  have hP : (slopeBody (Period.data d) Period.slope).Nontrivial :=
    ⟨_, Period.endX_mem hd, _, Period.endY_mem hd, fun h => by
      have : (d : ℝ) ≠ 0 := by positivity
      simpa [Period.endX, Period.endY, this] using congrArg (fun x : E 4 => x 0) h⟩
  obtain ⟨τ, h1, h2, h3⟩ := periodic_coefficient (Period.isAffine d hd) hP e0 e1
  refine ⟨τ, h1, h2, h3 d ⟨hd, ![1, 0, 0, 0], ?_, ?_⟩⟩
  · simp [Pi.le_def, Fin.forall_fin_succ]
  · funext i
    fin_cases i <;>
      simp [Period.data, Period.slope, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `x + y = h`, `z = L`: width `h` for all `L`, no limit body in any scale tending to infinity, and
mixing times that do not depend on `L` from some `L` on. -/
example (h : ℕ) : (∀ k, Collapse.width (Strip.family h) k = h) ∧
    (∀ (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop),
      IsEmpty (ScalingLimit (rescale (Strip.family h) s hs ht))) ∧
    ∀ᶠ k in atTop, ∀ ε, (Strip.family h).mixTime (k + 1) ε = (Strip.family h).mixTime k ε := by
  have hP : (slopeBody Strip.data ![0, 1]).Subsingleton := Strip.slope_eq ▸ subsingleton_singleton
  refine ⟨Strip.width_family h, isEmpty_scalingLimit (Strip.isAffine h) hP,
    mixTime_periodic (w := ![0, 0, 1]) (Strip.isAffine h) hP one_pos ?_ fun i => ?_⟩
  · simp [Pi.le_def, Fin.forall_fin_succ]
  · fin_cases i <;> simp [Strip.data, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Statements and axioms -/

#check @finite_fiber
#check @slopeBody_nonempty
#check @le_of_mem_zeros
#check @exists_ge_of_notMem_zeros
#check @projection_stable
#check @projection_constant
#check @exists_labels
#check @periodic_coefficient
#check @single_limit
#check @exists_offsets
#check @ray_translate
#check @exists_width_le
#check @isEmpty_scalingLimit
#check @mixTime_periodic
#check @not_positive_coefficient
#check @sqrt_scale
#check @nonempty_scalingLimit_iff
#check @slope_cases

#print axioms mem_ray
#print axioms fiber_eq_ray
#print axioms finite_fiber
#print axioms slopeBody_nonempty
#print axioms add_mem_ray
#print axioms mem_zeros
#print axioms le_of_mem_zeros
#print axioms eq_zero_of_mem_zeros
#print axioms vertex_shifts
#print axioms exists_ge_of_notMem_zeros
#print axioms eventually_periodic
#print axioms projection_subset
#print axioms projection_stable
#print axioms projection_constant
#print axioms isEmpty_scalingLimit_of_width
#print axioms sqrt_scale
#print axioms exists_labels
#print axioms exists_scalingLimit
#print axioms coefficient_of_shift
#print axioms periodic_mul
#print axioms coefficient_unique
#print axioms periodic_coefficient
#print axioms single_limit
#print axioms Strip.mem_fiber
#print axioms Strip.exists_state
#print axioms Strip.reachable
#print axioms Strip.isAffine
#print axioms Strip.slope_eq
#print axioms Strip.width_family
#print axioms exists_offsets
#print axioms toE_eq_smul
#print axioms toE_injective
#print axioms ray_translate
#print axioms exists_width_le
#print axioms isEmpty_scalingLimit
#print axioms exists_mixTime_le
#print axioms mixTime_translate
#print axioms mixTime_periodic
#print axioms not_positive_coefficient
#print axioms feasible_nonempty
#print axioms nonempty_scalingLimit_iff
#print axioms slope_cases
#print axioms Dilation.recession_trivial
#print axioms Dilation.isBounded_slopeBody

end ReflectedFiber.SlopeCases.Test
