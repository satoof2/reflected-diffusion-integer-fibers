import ReflectedFiber.Applications.Dilation.Limit

/-!
# Every period from four variables: counting, width and constants

`paper/arithmetic.tex`, "Every period from four variables", for the family `Period.family d` of
Period: `d (x + y) + u = L + d`, `u + v = d`. Period proves connectivity, the two cell problems
and the period `d` up to an unknown factor. This file adds:

* `card_family`: the number of states, `2 (L / d) + 3` if `d ∣ L` and `L / d + 2` otherwise.
* `width_family`: `D_L / L → 1 / d` on all residues.
* `coefficient`: `T_L(ε) / L² = H(ε) / d² · (48 / 5 or 12) + o(1)`.
* `periodic_time_not_width`: `T_L(ε) / L²` has no limit, although `D_L / L` has one.
-/

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace
open ReflectedFiber.Contract (slopeBody IsAffine HasCoefficient)

namespace ReflectedFiber.Dilation.FourVariables

open Period

variable {d : ℕ}

/-! ### Counting -/

/-- The state `x`, `s - x` in the layer `u`. -/
def vec (d s u x : ℕ) : Fin 4 → ℤ := ![x, s - x, u, d - u]

theorem vec_injective (d s u : ℕ) : Function.Injective (vec d s u) := fun x y h => by
  have := congrFun h 0
  simpa [vec] using this

/-- The states: the layer `u = L mod d`, and the layer `u = d` when `d ∣ L`. -/
theorem fiber_eq (hd : 0 < d) (k : ℕ) : (data d).fiber (rhs d k) =
    (((Finset.range ((k + 1) / d + 2)).image (vec d ((k + 1) / d + 1) ((k + 1) % d)) ∪
      if d ∣ k + 1 then (Finset.range ((k + 1) / d + 1)).image (vec d ((k + 1) / d) d) else ∅ :
        Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
  have h1 : (d : ℤ) * ((k + 1) / d : ℕ) + ((k + 1) % d : ℕ) = k + 1 := by
    exact_mod_cast Nat.div_add_mod (k + 1) d
  have h2 := Nat.mod_lt (k + 1) hd
  have h3 : d ∣ k + 1 ↔ (k + 1) % d = 0 := Nat.dvd_iff_mod_eq_zero
  simp only [h3]
  generalize (k + 1) / d = q at *
  generalize (k + 1) % d = r at *
  ext z
  rw [mem_fiber, Finset.coe_union, mem_union]
  constructor
  · rintro ⟨⟨z0, z1, z2, z3⟩, e1, e2⟩
    have e : (d : ℤ) * (z 0 + z 1 - q - 1) = r - z 2 := by linear_combination e1 - h1
    have hd' : (0 : ℤ) < d := by omega
    have a1 : z 0 + z 1 - q - 1 < 1 := by
      by_contra! hcon
      nlinarith
    have a2 : -1 ≤ z 0 + z 1 - q - 1 := by
      by_contra! hcon
      nlinarith
    rcases (show z 0 + z 1 - q - 1 = 0 ∨ z 0 + z 1 - q - 1 = -1 by omega) with h | h
    · left
      rw [h, mul_zero] at e
      rw [Finset.coe_image]
      refine ⟨(z 0).toNat, by simp; omega, funext fun i => ?_⟩
      fin_cases i <;> simp [vec] <;> omega
    · right
      rw [h] at e
      have hr : r = 0 := by omega
      rw [ite_eq_left hr, Finset.coe_image]
      refine ⟨(z 0).toNat, by simp; omega, funext fun i => ?_⟩
      fin_cases i <;> simp [vec] <;> omega
  · rintro (h | h)
    · rw [Finset.coe_image] at h
      obtain ⟨x, hx, rfl⟩ := h
      have hx := Finset.mem_range.1 hx
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [vec] <;> first | omega | linear_combination h1
    · split_ifs at h with hr
      · rw [Finset.coe_image] at h
        obtain ⟨x, hx, rfl⟩ := h
        have hx := Finset.mem_range.1 hx
        subst hr
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [vec] <;> omega
      · simp at h

/-- **The number of states.** The second layer appears exactly when `d ∣ L`. -/
theorem card_family (hd : 0 < d) (k : ℕ) : (family d hd).card k =
    if d ∣ k + 1 then 2 * ((k + 1) / d) + 3 else (k + 1) / d + 2 := by
  have h0 : (family d hd).card k = ((data d).fiber (rhs d k)).ncard := by
    rw [FiberFamily.card, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]; rfl
  have h2 := Nat.mod_lt (k + 1) hd
  rw [h0, fiber_eq hd, ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (vec_injective _ _ _), Finset.card_range]
  · split_ifs
    · rw [Finset.card_image_of_injective _ (vec_injective _ _ _), Finset.card_range]; omega
    · simp
  · split_ifs
    · refine Finset.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y, -, h⟩ := Finset.mem_image.1 hz'
      have := congrFun h 2
      simp only [vec, Matrix.cons_val] at this
      omega
    · exact Finset.disjoint_empty_right _

/-! ### The interval -/

/-- The limit body is a segment with direction `d⁻¹ B`. -/
theorem exists_segment (hd : 0 < d) : ∃ (S : ScalingLimit (family d hd)) (a w : S.V),
    (w : E 4) = (d : ℝ)⁻¹ • toE moveB ∧ S.body = (fun x : ℝ => a + x • w) '' Icc 0 1 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hb : Bornology.IsBounded (slopeBody (data d) slope) := by
    rw [slope_eq hd, ← convexHull_pair]
    exact isBounded_convexHull.2 (Set.toFinite _).isBounded
  have hne : endX d ≠ endY d := fun h => by
    simpa [endX, endY, hd'] using congrArg (fun x : E 4 => x 0) h
  obtain ⟨S, p₀, -, hK⟩ := exists_scalingLimit (isAffine d hd) hb
    ⟨_, endX_mem hd, _, endY_mem hd, hne⟩ (slope_shifts hd)
  have h1 : endX d - p₀ ∈ S.V := S.K_subset_V (hK ▸ mem_image_of_mem _ (endX_mem hd))
  have h2 : endY d - p₀ ∈ S.V := S.K_subset_V (hK ▸ mem_image_of_mem _ (endY_mem hd))
  have e : (d : ℝ)⁻¹ • toE moveB = endX d - endY d := by
    ext i
    fin_cases i <;> simp [moveB, endX, endY]
  refine ⟨S, ⟨_, h2⟩, ⟨_, h1⟩ - ⟨_, h2⟩, ?_, ?_⟩
  · rw [e]
    exact sub_sub_sub_cancel_right _ _ _
  · ext v
    change (v : E 4) ∈ S.K ↔ _
    rw [hK, slope_eq hd, segment_symm, segment_eq_image']
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
      refine ⟨x, hx, Subtype.ext ?_⟩
      rw [← hv]
      change endY d - p₀ + x • ((endX d - p₀) - (endY d - p₀)) = endY d + x • (endX d - endY d) - p₀
      module
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      change endY d + x • (endX d - endY d) - p₀ = endY d - p₀ + x • ((endX d - p₀) - (endY d - p₀))
      module

/-- **The order of the width does not see the residue**: `D_L / L → 1 / d`. -/
theorem width_family (hd : 0 < d) :
    Tendsto (fun k => (((family d hd).single k).width : ℝ) / (family d hd).scale k) atTop
      (𝓝 (d : ℝ)⁻¹) := by
  have hd' : (0 : ℝ) < d := by positivity
  obtain ⟨S, a, w, hw, hK⟩ := exists_segment hd
  obtain ⟨s, hs, -, hlim⟩ := width_limit S
  suffices s = (d : ℝ)⁻¹ from this ▸ hlim
  have hm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (a : E 4) + x • (w : E 4) ∈ S.K :=
    (hK ▸ mem_image_of_mem _ hx : a + x • w ∈ S.body)
  refine le_antisymm ?_ (hs.2 ⟨_, hm 1 (by simp), _, hm 0 (by simp), 0, ?_⟩)
  · obtain ⟨x, hx, y, hy, i, rfl⟩ := hs.1
    obtain ⟨t, ht, e⟩ := hK ▸ (show (⟨x, S.K_subset_V hx⟩ : S.V) ∈ S.body from hx)
    obtain ⟨u, hu, e'⟩ := hK ▸ (show (⟨y, S.K_subset_V hy⟩ : S.V) ∈ S.body from hy)
    have e : (a : E 4) + t • (w : E 4) = x := congrArg Subtype.val e
    have e' : (a : E 4) + u • (w : E 4) = y := congrArg Subtype.val e'
    have h1 : x i - y i = (t - u) * ((d : ℝ)⁻¹ * (moveB i : ℝ)) := by
      rw [← e, ← e', hw]; simp; ring
    have h2 : |(moveB i : ℝ)| ≤ 1 := by fin_cases i <;> simp [moveB]
    have h3 : |t - u| ≤ 1 := abs_le.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
    rw [h1, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd')]
    calc _ ≤ 1 * ((d : ℝ)⁻¹ * 1) := by gcongr
      _ = _ := by ring
  · rw [hw]
    simp [moveB]

/-! ### The constants -/

/-- **The two coefficients with their constants**: `48 / 5 · H(ε) / d²` for `d ∣ L` and
`12 · H(ε) / d²` otherwise. -/
theorem coefficient (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    HasCoefficient (family d (by omega)) ε
      fun L => unitTime ε / (d : ℝ) ^ 2 * if d ∣ L then 48 / 5 else 12 := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by positivity
  obtain ⟨S, a, w, hw, hK⟩ := exists_segment hd0
  have hB : toE moveB ∈ S.V := by
    have : toE moveB = (d : ℝ) • (w : E 4) := by rw [hw, smul_inv_smul₀ hd'.ne']
    rw [this]
    exact S.V.smul_mem _ w.2
  have hin (v : S.V) : ⟪v, w⟫ = (d : ℝ)⁻¹ * ⟪(v : E 4), toE moveB⟫ := by
    rw [← real_inner_smul_right, ← hw]; rfl
  refine hasCoefficient_of_residues (isAffine d hd0) hd0 (fun L => by simp) fun r _ => ⟨0, ?_⟩
  simp only [zero_add]
  have key (Λ : BoundedLabels ((family d hd0).subseq _ (residue_strictMono hd0 r))) {c : ℝ}
      (hc : 0 < c) (h : ∀ C, IsEffective (S.subseq _ (residue_strictMono hd0 r)) Λ C →
        ∀ v : S.V, ⟪C v, v⟫ = c * ⟪(v : E 4), toE moveB⟫ ^ 2) :
      Tendsto (fun j => ((family d hd0).mixTime (r + j * d) ε : ℝ) /
        ((family d hd0).scale (r + j * d) : ℝ) ^ 2) atTop (𝓝 (unitTime ε / (c * (d : ℝ) ^ 2))) := by
    obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq _ (residue_strictMono hd0 r)) Λ
    exact (line_limit (S.subseq _ (residue_strictMono hd0 r)) (a := a) (w := w) hK Λ hC
      (by positivity) (fun v => by
        refine (h C hC v).trans ?_
        change _ = _ * ⟪(show S.V from v), w⟫ ^ 2
        rw [hin]
        field_simp)).2 ε h0 h1
  split_ifs with hr
  · convert key (labels hd0 r _ (mem_two hd0 hr)) (by norm_num : (0 : ℝ) < 5 / 48)
      (fun C hC v => speed_two hd0 hB (hC.formula v)) using 2
    field_simp
  · convert key (labels hd0 r _ (mem_one hd0 hr)) (by norm_num : (0 : ℝ) < 1 / 12)
      (fun C hC v => speed_one hd0 hB _ _ (hC.formula v)) using 2
    field_simp

/-- **The coefficient is periodic, the width is not**: `D_L / L` converges, but `T_L(ε) / L²` does
not converge to any number. -/
theorem periodic_time_not_width (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (((family d (by omega)).single k).width : ℝ) /
      (family d (by omega)).scale k) atTop (𝓝 (d : ℝ)⁻¹) ∧
    ¬ ∃ τ, Tendsto (fun k => ((family d (by omega)).mixTime k ε : ℝ) /
      ((family d (by omega)).scale k : ℝ) ^ 2) atTop (𝓝 τ) := by
  refine ⟨width_family (by omega), fun ⟨τ, hτ⟩ => ?_⟩
  have h2 : HasCoefficient (family d (by omega)) ε fun _ => τ := by
    have := hτ.sub_const τ
    rwa [sub_self] at this
  have := Nat.le_of_dvd one_pos (dvd_of_eventual_period hd h0 h1 h2 (N := 1) (L₁ := 0)
    fun _ _ => rfl)
  omega

end ReflectedFiber.Dilation.FourVariables
