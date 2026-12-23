import ReflectedFiber.Applications.Dilation.Affine
import ReflectedFiber.Applications.Dilation.Examples
import ReflectedFiber.Applications.Dilation.FourVariables
import ReflectedFiber.Applications.Dilation.WedgeMix

/-!
# Dilations: feasibility, counting, periods and a boundary example

| manuscript | Lean |
| --- | --- |
| `scale.tex`, "A scale for dilations" | `dilation_time` |
| `benchmarks.tex`, "Feasible residue classes" | `exists_seeds`, `feasible_residues`, `Parity.feasible_eq`, `feasible_eq_empty`, `card_eq_one` |
| `benchmarks.tex`, "Counting a simplex of states" | `choose_le_card`, `supAbs_le_diameter`, `dilation_order`, `time_card` |
| `benchmarks.tex`, "Beyond a ray" | `width_le_of_translate`, `translate_growth`, `Boxes.cubic_scales` |
| `arithmetic.tex`, "An integral shift along a ray" | `sum_le_of_finite`, `isBounded_slopeBody`, `nonempty_slopeBody`, `exists_denominator` |
| `arithmetic.tex`, "Stabilization" | `Period.exists_labels`, `Period.affinePeriod`, `affine_scales` |
| `arithmetic.tex`, "Every period from four variables" | `Period.periodRealized`, `FourVariables.card_family`, `FourVariables.coefficient` |
| `arithmetic.tex`, "A missing wedge at the boundary" | `Wedge.card_wedge`, `Wedge.Strips.density`, `Wedge.Strips.time`, `Wedge.missing_wedge` |

**Order and coefficient.** Along `L b + c` the width has order `L`, and even `D_L / L` converges
(`affine_scales`). The time has order `L²`, but `T_L / L²` is in general only periodic up to `o(1)`:
`FourVariables.periodic_time_not_width` is a family where the first limit exists and the second does
not. In the wedge the number of states changes and the coefficient does not. For `(j, j³)` the
embedded dilation has the wrong order.
-/

namespace ReflectedFiber.Dilation

open Filter Topology FiberMix
open ReflectedFiber.Contract (IsAffine HasCoefficient)

/-- **Summary for the examples of chapter 40.** For every `d ≥ 2` there are fibers with affine right
hand sides whose width has one leading coefficient, `1 / d`, while the leading coefficient of the
mixing time has the exact values `48 / 5` and `12` in units of `H(ε) / d²`, according to whether
`d ∣ L`. -/
theorem four_variable_scales {d : ℕ} (hd : 2 ≤ d) :
    (∀ k, 0 < (Period.family d (by omega)).card k) ∧
    (∀ k, (Period.family d (by omega)).card k =
      if d ∣ k + 1 then 2 * ((k + 1) / d) + 3 else (k + 1) / d + 2) ∧
    Tendsto (fun k => (((Period.family d (by omega)).single k).width : ℝ) /
      (Period.family d (by omega)).scale k) atTop (𝓝 (d : ℝ)⁻¹) ∧
    ∀ ε, 0 < ε → ε < 1 → HasCoefficient (Period.family d (by omega)) ε
      fun L => unitTime ε / (d : ℝ) ^ 2 * if d ∣ L then 48 / 5 else 12 :=
  ⟨fun k => ((Period.family d (by omega)).single k).card_pos, FourVariables.card_family (by omega),
    FourVariables.width_family (by omega), fun _ h0 h1 => FourVariables.coefficient hd h0 h1⟩

end ReflectedFiber.Dilation
