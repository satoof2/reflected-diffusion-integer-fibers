import ReflectedFiber.Applications.SlopeCases.Ray
import ReflectedFiber.Consequences.Scaling

/-!
# Periods from one integral slope solution

`paper/arithmetic.tex`, "Stabilization": the argument also works with a single integral nonnegative
slope solution, added at each step. The hypotheses are finite nonempty connected fibers at
`L b + c` and two points of the slope body `P`.

* `exists_labels`: the bounded labels of Theorem A along each residue class modulo `q`, from one
  integral solution of `A w = q b` with `w ≥ 0`.
* `periodic_coefficient`: `T_L / L² = τ L + o(1)` with one positive `τ` for which every such `q` is a
  period.
* `single_limit`: for `q = 1` there is a limit. Total unimodularity is not needed.

The limit body still uses all vertices of `P`; only the modulus of the labels comes from `w`.
-/

noncomputable section

open Filter Set Topology
open ReflectedFiber.Contract (slopeBody IsAffine HasCoefficient)
open ReflectedFiber.Dilation (minors_pos isBounded_slopeBody Feasible)

namespace ReflectedFiber.SlopeCases

variable {m n : ℕ} {D : MoveData m n} {b c : Fin m → ℤ} {L₀ q : ℕ} {w : Fin n → ℤ}

/-! ### The labels of Theorem A -/

variable {F : FiberFamily D}

/-- **Labels from one integral slope solution.** Compare `Period.exists_labels`, which uses the
common denominator of all vertices as the modulus. -/
theorem exists_labels (aff : IsAffine F b c L₀) (hq : 0 < q) (h0 : 0 ≤ w)
    (h : ∀ i, D.A.mulVec w i = q * b i) (r : ℕ) :
    ∃ s, Nonempty (BoundedLabels (F.subseq _ (Period.strictMono_residue hq r s))) := by
  classical
  obtain ⟨M, hM⟩ := le_of_mem_zeros D b c
  obtain ⟨N, hN⟩ := eventually_atTop.1 (projection_stable (c := c) hq h0 h)
  have hb := isBounded_slopeBody (F.nonempty 0) (F.finite 0) b
  have hscale (j : ℕ) : M + N + 1 + j ≤ F.scale (r + (M + N + 1 + j) * q) := by
    rw [aff.scale_eq]
    have := Nat.le_mul_of_pos_right (M + N + 1 + j) hq
    omega
  have hray (j : ℕ) (z : F.State (r + (M + N + 1 + j) * q)) :
      z.1 ∈ ray D b c (F.scale (r + (M + N + 1 + j) * q)) := fiber_eq_ray aff _ ▸ z.2
  have hbd (j : ℕ) (z : F.State (r + (M + N + 1 + j) * q)) (i) (hi : i ∈ zeros D b) : z.1 i ≤ M :=
    hM _ (by have := hscale j; omega) _ (hray j z) i hi
  let Y (j : ℕ) : Finset (zeros D b → ℤ) :=
    Finset.univ.image fun z : F.State (r + (M + N + 1 + j) * q) => restr (zeros D b) z.1
  have hY (j : ℕ) : (Y j : Set (zeros D b → ℤ)) =
      restr (zeros D b) '' ray D b c (F.scale (r + (M + N + 1 + j) * q)) := by
    ext y
    simp only [Y, Finset.coe_image, Finset.coe_univ, image_univ, mem_range, mem_image,
      ← fiber_eq_ray aff, Subtype.exists, exists_prop]
  have hconst (j : ℕ) : Y j = Y 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      have e : F.scale (r + (M + N + 1 + (j + 1)) * q) =
          F.scale (r + (M + N + 1 + j) * q) + q := by
        rw [aff.scale_eq, aff.scale_eq]
        ring
      refine Finset.coe_injective ?_
      rw [hY, hY, e, hN _ (by have := hscale j; omega)]
  refine ⟨M + N + 1, ⟨{
    H := zeros D b
    bounded := fun i hi => ⟨M, fun j => Finset.sup'_le _ _ fun z _ => hbd j z i hi⟩
    diverging := fun i hi => ?_
    Y := Y 0
    shift := 0
    image_eq := fun j => ?_ }⟩⟩
  · refine tendsto_atTop.2 fun B => ?_
    have h1 := exists_ge_of_notMem_zeros (L₀ := L₀) (c := c) hb (fun L hL => by
      obtain ⟨z, hz⟩ := F.nonempty (L - L₀)
      rw [fiber_eq_ray aff, aff.scale_eq, Nat.sub_add_cancel hL] at hz
      exact ⟨z, hz⟩) hi B
    have h2 : Tendsto (fun j => F.scale (r + (M + N + 1 + j) * q)) atTop atTop :=
      F.tendsto_scale.comp (Period.strictMono_residue hq r (M + N + 1)).tendsto_atTop
    filter_upwards [h2.eventually h1] with j ⟨z, hz, hB⟩
    rw [← fiber_eq_ray aff] at hz
    exact hB.trans (Period.le_coordMax (F := F) ⟨z, hz⟩ i)
  · simp only [Pi.zero_apply, add_zero, Finset.image_id']
    exact hconst j

/-! ### Periods of the leading coefficient -/

/-- The scaled fibers converge to a translate of `P`. Only finite nonempty connected fibers and two
points of `P` are assumed. -/
theorem exists_scalingLimit (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Nontrivial) :
    ∃ S : ScalingLimit F, ∃ p₀ ∈ slopeBody D b, S.K = (fun x => x - p₀) '' slopeBody D b :=
  have hb := isBounded_slopeBody (F.nonempty 0) (F.finite 0) b
  Period.exists_scalingLimit aff hb hP (vertex_shifts hb)

/-- One integral solution of `A w = q b`, `w ≥ 0`, gives a periodic coefficient with period `q`. -/
theorem coefficient_of_shift (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Nontrivial)
    (hq : 0 < q) (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = q * b i) {ε : ℝ} (e0 : 0 < ε)
    (e1 : ε < 1) :
    ∃ τ, HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧ ∀ L, τ (L + q) = τ L := by
  obtain ⟨S, -⟩ := exists_scalingLimit aff hP
  have hres (r : ℕ) : ∃ g : ℝ, 0 < g ∧ ∃ s, Tendsto (fun j =>
      (F.mixTime (r + (s + j) * q) ε : ℝ) / (F.scale (r + (s + j) * q) : ℝ) ^ 2) atTop (𝓝 g) := by
    obtain ⟨s, ⟨Λ⟩⟩ := exists_labels aff hq h0 h r
    obtain ⟨C, Q, -, -, hl⟩ :=
      Scaling.exists_problem (S.subseq _ (Period.strictMono_residue hq r s)) Λ
    exact ⟨_, (hl ε e0 e1).1, s, (hl ε e0 e1).2⟩
  choose g hg hlim using hres
  have hτ (L : ℕ) : g ((L + q + (q - 1) * L₀) % q) = g ((L + (q - 1) * L₀) % q) := by
    rw [add_right_comm, Nat.add_mod_right]
  refine ⟨fun L => g ((L + (q - 1) * L₀) % q), ?_, fun L => hg _, hτ⟩
  refine Period.hasCoefficient_of_residues aff hq hτ fun r hr => ?_
  have e : (r + L₀ + (q - 1) * L₀) % q = r := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hq
    rw [show r + L₀ + (0 + M + 1 - 1) * L₀ = r + (0 + M + 1) * L₀ by
      simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp only [e]
  exact hlim r

theorem periodic_mul {τ : ℕ → ℝ} (h : ∀ L, τ (L + q) = τ L) (j L : ℕ) : τ (L + j * q) = τ L := by
  induction j with
  | zero => simp
  | succ j ih => rw [add_mul, one_mul, ← add_assoc, h, ih]

/-- Two periodic coefficients of the same family agree. -/
theorem coefficient_unique (aff : IsAffine F b c L₀) {ε : ℝ} {τ τ' : ℕ → ℝ} {q' : ℕ}
    (hτ : HasCoefficient F ε τ) (hτ' : HasCoefficient F ε τ') (hq : 0 < q) (hq' : 0 < q')
    (h : ∀ L, τ (L + q) = τ L) (h' : ∀ L, τ' (L + q') = τ' L) : τ = τ' := by
  funext L
  have h1 : Tendsto (fun k => τ' (F.scale k) - τ (F.scale k)) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_left, sub_zero] using hτ.sub hτ'
  let φ (j : ℕ) : ℕ := L + (j + L₀) * (q * q') - L₀
  have hle (j : ℕ) : j + L₀ ≤ (j + L₀) * (q * q') := Nat.le_mul_of_pos_right _ (by positivity)
  have hφ : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ φ j by have := hle j; simp only [φ]; omega) tendsto_id
  have hs (j : ℕ) : F.scale (φ j) = L + (j + L₀) * (q * q') := by
    rw [aff.scale_eq]
    have := hle j
    simp only [φ]
    omega
  have h2 : Tendsto (fun j => τ' (F.scale (φ j)) - τ (F.scale (φ j))) atTop (𝓝 0) := h1.comp hφ
  have h3 (j : ℕ) : τ' (F.scale (φ j)) - τ (F.scale (φ j)) = τ' L - τ L := by
    rw [hs]
    congr 1
    · rw [← mul_assoc, periodic_mul h']
    · rw [mul_comm q, ← mul_assoc, periodic_mul h]
  simp only [h3] at h2
  exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)).symm

/-- **Every feasible dilation of `b` is a period.** One positive function describes `T_L(ε) / L²` up
to `o(1)`, and every `N ≥ 1` with `A w = N b` solvable in integers `w ≥ 0` is a period of it. -/
theorem periodic_coefficient (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Nontrivial) {ε : ℝ}
    (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ τ, HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧ ∀ N ∈ Feasible D b, ∀ L, τ (L + N) = τ L := by
  have hb := isBounded_slopeBody (F.nonempty 0) (F.finite 0) b
  obtain ⟨v, hv⟩ := (vertex_shifts hb).nonempty hP.nonempty
  obtain ⟨u, -, hu0, hu⟩ := (vertex_shifts hb).exists_int hv
  obtain ⟨τ, h1, h2, h3⟩ := coefficient_of_shift aff hP (minors_pos D) hu0 hu e0 e1
  refine ⟨τ, h1, h2, fun N ⟨hN, w, hw0, hw⟩ => ?_⟩
  obtain ⟨τ', h1', -, h3'⟩ := coefficient_of_shift aff hP hN hw0
    (fun i => by rw [hw, Pi.smul_apply, smul_eq_mul]) e0 e1
  rw [coefficient_unique aff h1 h1' (minors_pos D) hN h3 h3']
  exact h3'

/-- **A single limit from one integral slope solution.** If `A w = b` has an integral solution
`w ≥ 0`, then `T_L(ε) / L²` converges, to a positive number. The matrix need not be totally
unimodular and the vertices of `P` need not be integral. -/
theorem single_limit (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Nontrivial) (h0 : 0 ≤ w)
    (h : ∀ i, D.A.mulVec w i = b i) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ τ, 0 < τ ∧ Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨τ, h1, h2, h3⟩ := coefficient_of_shift aff hP one_pos h0
    (fun i => by rw [h, Nat.cast_one, one_mul]) e0 e1
  have hc (L : ℕ) : τ L = τ 0 := by simpa using periodic_mul h3 L 0
  refine ⟨τ 0, h2 0, ?_⟩
  simp only [HasCoefficient, hc] at h1
  simpa using h1.add_const (τ 0)

end ReflectedFiber.SlopeCases
