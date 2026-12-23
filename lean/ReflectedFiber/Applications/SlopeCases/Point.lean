import ReflectedFiber.Applications.SlopeCases.Ray
import ReflectedFiber.Applications.SlopeCases.Scale
import ReflectedFiber.Applications.CellTime.Interval

/-!
# The slope body is a point

`paper/arithmetic.tex`, "Stabilization": for a singleton slope body a different spatial scale may be
needed. Let the fibers at `L b + c` be finite and nonempty and let `P = {x ≥ 0 : A x = b}` be a
point `p`.

* `exists_offsets`: the differences `z - L p` of all states of all sizes lie in one finite set.
* `ray_translate`: if `A w = q b` with `w ≥ 0` integral, then `F_{L+q} = F_L + w` for large `L`.
* `exists_width_le`: the largest coordinate range is bounded in `L`.
* `isEmpty_scalingLimit`: hence no scale tending to infinity gives a limit body with two points, and
  Theorems A, B and C do not apply to the family in any such scale. The remark of the paper about
  another scale therefore concerns right hand sides that are not of the form `L b + c`.
* `mixTime_periodic`: `T_L(ε)` itself, without a normalization, is periodic for large `L`, with one
  threshold for all `ε`.
* `not_positive_coefficient`: the conclusion of `Contract.AffinePeriod` is false for every such family.
-/

noncomputable section

open Filter Set Topology
open ReflectedFiber.Contract (slopeBody IsAffine HasCoefficient)
open ReflectedFiber.Dilation (recession_trivial)
open ReflectedFiber.Collapse (width width_le_iff)

namespace ReflectedFiber.SlopeCases

variable {m n : ℕ} {D : MoveData m n} {b c : Fin m → ℤ} {L₀ q : ℕ} {w : Fin n → ℤ} {p : E n}

/-! ### The fibers are translates of finitely many sets -/

/-- **Finitely many offsets.** The states of size `L` are `L p + t` with `t` in a finite set that does
not depend on `L`. There is no exception for small `L`. -/
theorem exists_offsets {b' : Fin m → ℤ} (hne : (D.fiber b').Nonempty) (hfin : (D.fiber b').Finite)
    (hP : slopeBody D b ⊆ {p}) : ∃ T : Set (E n), T.Finite ∧
      ∀ L, ∀ z ∈ ray D b c L, toE z - (L : ℝ) • p ∈ T := by
  obtain ⟨M, hM⟩ := Period.exists_generators D b c
  have hbox : (Set.Icc (fun _ => -(M : ℤ)) fun _ => (M : ℤ) : Set (Fin n → ℤ)).Finite :=
    Set.finite_Icc _ _
  refine ⟨(fun a : ℕ × (Fin n → ℤ) => toE a.2 - (a.1 : ℝ) • p) ''
    (Set.Iic M ×ˢ Set.Icc (fun _ => -(M : ℤ)) fun _ => (M : ℤ)),
    ((Set.finite_Iic M).prod hbox).image _, fun L z hz => ?_⟩
  rw [mem_ray] at hz
  obtain ⟨L₁, z₁, h1, h2, h3, h4, h5⟩ := hM L z hz.1 hz.2
  have hz₁ (i : Fin n) : |z₁ i| ≤ M := by
    have h7 := (PiLp.norm_apply_le (toE z₁) i).trans h4
    rw [toE_apply, Real.norm_eq_abs] at h7
    exact_mod_cast h7
  refine ⟨(L₁, z₁), ⟨h1, fun i => (abs_le.1 (hz₁ i)).1, fun i => (abs_le.1 (hz₁ i)).2⟩, ?_⟩
  have hA (i) : D.A.mulVec (z - z₁) i = ((L : ℤ) - L₁) * b i := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hz.2, h5]
    ring
  suffices h : toE (z - z₁) = ((L : ℝ) - L₁) • p by
    have h6 : toE (z - z₁) = toE z - toE z₁ := by ext i; simp
    rw [h6, sub_smul] at h
    change toE z₁ - (L₁ : ℝ) • p = toE z - (L : ℝ) • p
    rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub (toE z), h, neg_sub]
  rcases h2.eq_or_lt with rfl | hlt
  · have h6 := recession_trivial hne hfin (u := fun j => ((z - z₁) j : ℝ))
      (fun j => Int.cast_nonneg (sub_nonneg.2 h3 j)) fun i => by
        have := hA i
        rw [sub_self, zero_mul] at this
        simp only [Matrix.mulVec, dotProduct] at this
        exact_mod_cast this
    ext j
    simpa using congrFun h6 j
  · have ha : (0 : ℤ) < (L : ℤ) - L₁ := by omega
    have ha' : (((L : ℤ) - L₁ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha.ne'
    have h6 := hP (Period.smul_mem_slopeBody (sub_nonneg.2 h3) ha hA)
    rw [mem_singleton_iff, inv_smul_eq_iff₀ ha'] at h6
    rw [h6]
    push_cast
    rfl

/-- An integral solution of `A w = q b` is `q p`. -/
theorem toE_eq_smul (hP : slopeBody D b ⊆ {p}) (hq : 0 < q) (h0 : 0 ≤ w)
    (h : ∀ i, D.A.mulVec w i = q * b i) : toE w = (q : ℝ) • p := by
  have h1 := hP (Period.smul_mem_slopeBody (a := (q : ℤ)) h0 (by exact_mod_cast hq) h)
  rw [mem_singleton_iff, inv_smul_eq_iff₀ (by exact_mod_cast hq.ne')] at h1
  simpa using h1

theorem toE_injective : Function.Injective (toE (n := n)) := fun z w h => funext fun i => by
  simpa using congrArg (fun x : E n => x i) h

/-- **The large fibers are translates of each other**: `F_{L+q} = F_L + w`. -/
theorem ray_translate {b' : Fin m → ℤ} (hne : (D.fiber b').Nonempty) (hfin : (D.fiber b').Finite)
    (hP : slopeBody D b ⊆ {p}) (hq : 0 < q) (h0 : 0 ≤ w)
    (h : ∀ i, D.A.mulVec w i = q * b i) :
    ∀ᶠ L in atTop, ray D b c (L + q) = (fun z => z + w) '' ray D b c L := by
  obtain ⟨T, hT, hTL⟩ := exists_offsets (c := c) hne hfin hP
  have hw := toE_eq_smul hP hq h0 h
  have hshift (L : ℕ) (z : Fin n → ℤ) :
      toE (z + w) - ((L + q : ℕ) : ℝ) • p = toE z - (L : ℝ) • p := by
    have h1 : toE (z + w) = toE z + toE w := by ext i; simp
    rw [h1, hw, Nat.cast_add, add_smul, add_sub_add_right_eq_sub]
  have hs := eventually_periodic (s := fun L => (fun z => toE z - (L : ℝ) • p) '' ray D b c L)
    (T := T) (M := 0) hq hT (by rintro L - _ ⟨z, hz, rfl⟩; exact hTL L z hz) (by
      rintro L _ ⟨z, hz, rfl⟩
      exact ⟨z + w, add_mem_ray hz h0 h, hshift L z⟩)
  filter_upwards [hs] with L hL
  refine Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨y, hy, hyz⟩ := hL.subset (mem_image_of_mem _ hz)
    refine ⟨y, hy, toE_injective ?_⟩
    dsimp only at hyz
    rw [← hshift] at hyz
    exact sub_left_injective hyz
  · rintro _ ⟨z, hz, rfl⟩
    exact add_mem_ray hz h0 h

/-! ### Consequences for the family -/

variable {F : FiberFamily D}

/-- The largest coordinate range is bounded. -/
theorem exists_width_le (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Subsingleton) :
    ∃ B : ℕ, ∀ k, width F k ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, slopeBody D b ⊆ {p} := by
    rcases hP.eq_empty_or_singleton with h | ⟨p, h⟩
    · exact ⟨0, h ▸ empty_subset _⟩
    · exact ⟨p, h.subset⟩
  obtain ⟨T, hT, hTL⟩ := exists_offsets (c := c) (F.nonempty 0) (F.finite 0) hp
  obtain ⟨R, hR⟩ := hT.isBounded.exists_norm_le
  refine ⟨⌈2 * R⌉₊, fun k => width_le_iff.2 fun z y i => ?_⟩
  have hz := hR _ (hTL _ z.1 ((fiber_eq_ray aff k).subset z.2))
  have hy := hR _ (hTL _ y.1 ((fiber_eq_ray aff k).subset y.2))
  have h1 := PiLp.norm_apply_le (toE z.1 - toE y.1) i
  have h2 : ‖toE z.1 - toE y.1‖ ≤ 2 * R := by
    rw [← sub_sub_sub_cancel_right (toE z.1) (toE y.1) ((F.scale k : ℝ) • p)]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 := (h1.trans h2).trans (Nat.le_ceil _)
  rw [PiLp.sub_apply, toE_apply, toE_apply, Real.norm_eq_abs] at h3
  exact_mod_cast h3

/-- **No scale tending to infinity works** when the slope body is a point. The scale `s` replaces `L`;
`s = F.scale` is the case of the theorems. -/
theorem isEmpty_scalingLimit (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Subsingleton)
    (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop) :
    IsEmpty (ScalingLimit (Contract.rescale F s hs ht)) := by
  obtain ⟨B, hB⟩ := exists_width_le aff hP
  exact isEmpty_scalingLimit_of_width
    (Collapse.tendsto_width_of_width_le (F := Contract.rescale F s hs ht) hB)

/-- At a fixed accuracy the mixing times are bounded. -/
theorem exists_mixTime_le (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Subsingleton) {ε : ℝ}
    (e0 : 0 < ε) : ∃ T : ℕ, ∀ k, F.mixTime k ε ≤ T := by
  obtain ⟨B, hB⟩ := exists_width_le aff hP
  exact Collapse.exists_mixTime_le_of_width_le hB e0

/-- A translation between two fibers preserves the walk. -/
theorem mixTime_translate {k k' : ℕ}
    (h : D.fiber (F.rhs k') = (fun z => z + w) '' D.fiber (F.rhs k)) (ε : ℝ) :
    F.mixTime k ε = F.mixTime k' ε := by
  let e : F.State k ≃ F.State k' :=
    (Equiv.Set.image _ _ (add_left_injective w)).trans
      (Equiv.subtypeEquivRight fun _ => by rw [h])
  have he (z : F.State k) : (e z).1 = z.1 + w := rfl
  refine CellTime.mixTime_equiv e rfl (fun z y => ?_) ε
  rw [MoveData.fiberGraph_adj, MoveData.fiberGraph_adj, he, he, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]

/-- **The mixing times are eventually periodic**, not only their leading coefficient. The threshold
does not depend on `ε`. -/
theorem mixTime_periodic (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Subsingleton) (hq : 0 < q)
    (h0 : 0 ≤ w) (h : ∀ i, D.A.mulVec w i = q * b i) :
    ∀ᶠ k in atTop, ∀ ε, F.mixTime (k + q) ε = F.mixTime k ε := by
  have hp : slopeBody D b ⊆ {(((q : ℤ) : ℝ)⁻¹ • toE w : E n)} := fun x hx =>
    hP hx (Period.smul_mem_slopeBody (a := (q : ℤ)) h0 (by exact_mod_cast hq) h)
  filter_upwards [F.tendsto_scale.eventually
    (ray_translate (c := c) (F.nonempty 0) (F.finite 0) hp hq h0 h)] with k hk ε
  refine (mixTime_translate (w := w) ?_ ε).symm
  rw [fiber_eq_ray aff, fiber_eq_ray aff, ← hk, aff.scale_eq, aff.scale_eq, add_right_comm]

/-- **Positive dimension is needed in `Contract.AffinePeriod`.** When the slope body is a point, no
positive periodic function describes `T_L(ε) / L²`. -/
theorem not_positive_coefficient (aff : IsAffine F b c L₀) (hP : (slopeBody D b).Subsingleton)
    {ε : ℝ} (e0 : 0 < ε) : HasCoefficient F ε (fun _ => 0) ∧
      ¬ ∃ (τ : ℕ → ℝ) (N : ℕ), 0 < N ∧ HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧
        ∀ L, τ (L + N) = τ L := by
  obtain ⟨B, hB⟩ := exists_width_le aff hP
  have h1 := Collapse.tendsto_mixTime_of_width (Collapse.tendsto_width_of_width_le hB) e0
  refine ⟨by simpa [HasCoefficient] using h1, ?_⟩
  rintro ⟨τ, N, hN, hτ, hpos, hper⟩
  have h2 : Tendsto (fun k => τ (F.scale k)) atTop (𝓝 0) := by
    simpa using h1.sub hτ
  have h3 : Tendsto (fun j : ℕ => j * N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hN) tendsto_id
  have h4 (j : ℕ) : τ (F.scale (j * N)) = τ L₀ := by
    rw [aff.scale_eq]
    induction j with
    | zero => simp
    | succ j ih => rw [show (j + 1) * N + L₀ = j * N + L₀ + N by ring, hper, ih]
  have h5 := h2.comp h3
  simp only [Function.comp_def, h4] at h5
  exact (hpos L₀).ne' (tendsto_nhds_unique tendsto_const_nhds h5)

end ReflectedFiber.SlopeCases
