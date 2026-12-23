import ReflectedFiber.Applications.Dilation.Limit
import ReflectedFiber.Applications.Dilation.WedgeSpeed

/-!
# A missing wedge at the boundary: kernel and mixing time

`paper/arithmetic.tex`, "A missing wedge at the boundary". Let `h = o(L)` and `D = (3 - ρ) / 24` with
`ρ = lim 1 / h`.

* `Strips.density`: at time `t L²` the normalized transition probabilities are uniformly close to
  `cosKernel (D t) (j / L) (j' / L)`, for all pairs of states and all `t ≥ b`.
* `Strips.time`: `T(ε) / L² → H(ε) / D`.
* `Strips.time_uniform`: `T(ε) / L² = 24 H(ε) / (3 - 1 / h) + o(1)` without a limit of `1 / h`.
* `missing_wedge`: the wedge and the full rectangular strip have different numbers of states but the
  same leading constant.
-/

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Dilation.Wedge

variable (G : Strips)

theorem Strips.body_eq : G.limit.body =
    (fun x : ℝ => (0 : G.limit.V) + x • (⟨_, G.moveB_mem⟩ : G.limit.V)) '' Icc 0 1 := by
  ext v
  simp only [zero_add]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, Subtype.ext e⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The coordinate `j / L` of a state. -/
def Strips.coord (k : ℕ) (z : G.family.State k) : ℝ := (z.1 0 : ℝ) / G.len k

/-- The coordinate `j / L` differs from the ambient projection by `O(h / L)`. -/
theorem Strips.dist_coord (k : ℕ) (z : G.family.State k) :
    dist (G.limit.scaled k z) (((0 : G.limit.V) : E 5) + G.coord k z • toE moveB) ≤
      3 * ((G.wid k : ℝ) / G.len k) := by
  obtain ⟨j, a, hj, ha, haj, rfl⟩ := exists_state z
  have hL : (0 : ℝ) < G.len k := Nat.cast_pos.2 (G.len_pos k)
  have e : G.coord k (state hj ha haj) = (j : ℝ) / G.len k := by simp [coord, state, vec]
  rw [e, Submodule.coe_zero, zero_add]
  refine (congrArg (dist · _) (scaled_state G hj ha haj)).trans_le (dist_le _ _ _ ?_ (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast ha.le) hL.le))
  rw [sub_self, abs_zero]
  positivity

variable {ρ : ℝ}

theorem Strips.rho_le (hρ : Tendsto (fun k => (G.wid k : ℝ)⁻¹) atTop (𝓝 ρ)) : ρ ≤ 1 :=
  le_of_tendsto' hρ fun k => inv_le_one_of_one_le₀ (by exact_mod_cast G.wid_pos k)

/-- **The kernel**, uniformly over all pairs of starts and ends, including the corner `(0, 0)` whose
column has a single point. -/
theorem Strips.density (hρ : Tendsto (fun k => (G.wid k : ℝ)⁻¹) atTop (𝓝 ρ)) {b η : ℝ} (hb : 0 < b)
    (hη : 0 < η) : ∀ᶠ k in atTop, ∀ t ≥ b, ∀ z z' : G.family.State k,
      |G.family.density k (G.family.clock k t) z z' -
        cosKernel ((3 - ρ) / 24 * t) (G.coord k z) (G.coord k z')| < η := by
  have h1 := G.rho_le hρ
  obtain ⟨k₀, Λ, hΛ⟩ := G.exists_labels hρ
  obtain ⟨C, hC, -⟩ := Cell.theoremA (G.tail k₀).limit Λ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (line_density (G.tail k₀).limit (G.tail k₀).body_eq Λ hC
    (by linarith : 0 < (3 - ρ) / 24) (hΛ C hC) (ξ := (G.tail k₀).coord) (fun δ hδ => by
      have h3 := (G.tail k₀).thin.const_mul 3
      rw [mul_zero] at h3
      filter_upwards [h3.eventually_lt_const hδ] with k hk z
      exact ((G.tail k₀).dist_coord k z).trans_lt hk) hb hη)
  refine eventually_atTop.2 ⟨N + k₀, fun k hk => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + k₀ := ⟨k - k₀, by omega⟩
  exact hN i (by omega)

/-- **The mixing time**: `T(ε) / L² → H(ε) / D` with `D = (3 - ρ) / 24`. -/
theorem Strips.time (hρ : Tendsto (fun k => (G.wid k : ℝ)⁻¹) atTop (𝓝 ρ)) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) : Tendsto (fun k => (G.family.mixTime k ε : ℝ) / (G.len k : ℝ) ^ 2) atTop
      (𝓝 (unitTime ε / ((3 - ρ) / 24))) := by
  have h2 := G.rho_le hρ
  obtain ⟨k₀, Λ, hΛ⟩ := G.exists_labels hρ
  obtain ⟨C, hC, -⟩ := Cell.theoremA (G.tail k₀).limit Λ
  exact (tendsto_add_atTop_iff_nat k₀
    (f := fun k => (G.family.mixTime k ε : ℝ) / (G.len k : ℝ) ^ 2)).1
    ((line_limit (G.tail k₀).limit (G.tail k₀).body_eq Λ hC (by linarith : 0 < (3 - ρ) / 24)
      (hΛ C hC)).2 ε h0 h1)

/-- The strips along a sequence of indices tending to infinity. -/
def Strips.reindex {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Strips where
  len := G.len ∘ φ
  wid := G.wid ∘ φ
  off := G.off ∘ φ
  len_pos _ := G.len_pos _
  wid_pos _ := G.wid_pos _
  off_lt _ := G.off_lt _
  tendsto_len := G.tendsto_len.comp hφ
  thin := G.thin.comp hφ

/-- **All thin strips at once**: the width may oscillate, and the coefficient follows it. -/
theorem Strips.time_uniform {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (G.family.mixTime k ε : ℝ) / (G.len k : ℝ) ^ 2 -
      unitTime ε / ((3 - (G.wid k : ℝ)⁻¹) / 24)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hm (k) : (G.wid (ns k) : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast G.wid_pos _)⟩
  obtain ⟨ρ, hρ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
  refine ⟨φ, ?_⟩
  have h2 := (G.reindex (hns.comp hφ.tendsto_atTop)).time hlim h0 h1
  have h3 : Tendsto (fun k => unitTime ε / ((3 - (G.wid (ns (φ k)) : ℝ)⁻¹) / 24)) atTop
      (𝓝 (unitTime ε / ((3 - ρ) / 24))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.sub hlim).div_const 24)
      (by have := hρ.2; exact ne_of_gt (by linarith))
  have h4 := h2.sub h3
  rw [sub_self] at h4
  exact h4

/-! ### The wedge and the rectangle -/

/-- The strips with a missing triangle: `0 ≤ a < h`, `a ≤ j < L`. -/
def Strips.wedge : Strips :=
  { G with off := fun _ => 0, off_lt := G.wid_pos }

/-- The full rectangular strips: `0 ≤ a < h`, `0 ≤ j < L`. -/
def Strips.rectangle : Strips :=
  { G with off := fun k => G.wid k - 1, off_lt := fun k => Nat.sub_lt (G.wid_pos k) one_pos }

/-- **A missing wedge does not change the leading constant.** The fibers of the wedge have
`h (h - 1) / 2` states fewer than the rectangle; the width is `L - 1`; both families have the
coefficient `H(ε) / D`, `D = (3 - ρ) / 24`. -/
theorem missing_wedge (hρ : Tendsto (fun k => (G.wid k : ℝ)⁻¹) atTop (𝓝 ρ)) :
    (∀ᶠ k in atTop, G.wedge.family.card k + G.wid k * (G.wid k - 1) / 2 = G.wid k * G.len k) ∧
    (∀ k, G.rectangle.family.card k = G.wid k * G.len k) ∧
    (∀ k, (G.wedge.family.single k).width = G.len k - 1) ∧
    ∀ ε, 0 < ε → ε < 1 →
      Tendsto (fun k => (G.wedge.family.mixTime k ε : ℝ) / (G.len k : ℝ) ^ 2) atTop
        (𝓝 (unitTime ε / ((3 - ρ) / 24))) ∧
      Tendsto (fun k => (G.rectangle.family.mixTime k ε : ℝ) / (G.len k : ℝ) ^ 2) atTop
        (𝓝 (unitTime ε / ((3 - ρ) / 24))) := by
  refine ⟨?_, fun k => ?_, fun k => width_wedge (G.len_pos k) (G.wid_pos k), fun ε h0 h1 =>
    ⟨G.wedge.time hρ h0 h1, G.rectangle.time hρ h0 h1⟩⟩
  · filter_upwards [G.eventually_le] with k hk
    rw [← card_wedge hk]
    exact congrArg (· + _) (card_eq_ncard (G.wedge.family.single k))
  · exact (card_eq_ncard (G.rectangle.family.single k)).trans card_strip

end ReflectedFiber.Dilation.Wedge
