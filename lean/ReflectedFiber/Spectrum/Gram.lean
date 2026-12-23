module

public import ReflectedFiber.Contracts

@[expose] public section

open Filter Finset
open scoped Topology

namespace ReflectedFiber.Spectrum

/-- An entrywise bound on a fixed-size matrix controls its quadratic form on all coefficient
vectors at once. -/
theorem abs_quadratic_le {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ δ) (c : ι → ℝ) :
    |∑ i, ∑ j, A i j * (c i * c j)| ≤
      (Fintype.card ι : ℝ) ^ 2 * δ * ∑ i, c i ^ 2 := by
  have hsq (i : ι) : c i ^ 2 ≤ ∑ j, c j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  have hprod (i j : ι) : |c i * c j| ≤ ∑ l, c l ^ 2 := by
    rw [abs_mul]
    nlinarith [hsq i, hsq j, sq_abs (c i), sq_abs (c j), sq_nonneg (|c i| - |c j|)]
  calc
    _ ≤ ∑ i, |∑ j, A i j * (c i * c j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * (c i * c j)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, δ * ∑ l, c l ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hprod i j) (abs_nonneg _) hδ
    _ = _ := by simp; ring

/-- Entrywise convergence yields a uniform quadratic error relative to the squared norm of the
coefficient vector. -/
theorem eventually_quadratic_close {ι : Type*} [Fintype ι] {A : ℕ → ι → ι → ℝ} {B : ι → ι → ℝ}
    (h : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (B i j))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ c : ι → ℝ,
      |(∑ i, ∑ j, A k i j * (c i * c j)) - ∑ i, ∑ j, B i j * (c i * c j)| ≤
        ε * ∑ i, c i ^ 2 := by
  let N : ℝ := (Fintype.card ι : ℝ) ^ 2
  let δ := ε / (N + 1)
  have hN : 0 ≤ N := sq_nonneg _
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hb (i j : ι) : ∀ᶠ k in atTop, |A k i j - B i j| < δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (h i j)) δ hδ
  filter_upwards [Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (hb i))] with k hk c
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  have hscale : N * δ ≤ ε := by
    calc
      _ ≤ (N + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by dsimp [δ]; field_simp
  exact (abs_quadratic_le hδ.le (fun i j => (hk i j).le) c).trans
    (mul_le_mul_of_nonneg_right hscale (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A Gram lower bound and an energy upper bound give a Rayleigh bound without dividing by the
norm of a trial vector. -/
theorem rayleigh_le_of_gram_bounds {G E s g e : ℝ} (hg : 0 < g) (he : 0 ≤ e)
    (hG : g * s ≤ G) (hE : E ≤ e * s) : E ≤ (e / g) * G := by
  apply hE.trans
  have h := mul_le_mul_of_nonneg_left hG (div_nonneg he hg.le)
  rwa [← mul_assoc, div_mul_cancel₀ _ hg.ne'] at h

end ReflectedFiber.Spectrum
