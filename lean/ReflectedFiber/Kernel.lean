import ReflectedFiber.GaussianHeat
import ReflectedFiber.Kernel.SpectralEstimate
import ReflectedFiber.Kernel.Extraction
import ReflectedFiber.Kernel.Identification
import ReflectedFiber.Kernel.LongTime
import ReflectedFiber.NeumannKernel.Existence
import ReflectedFiber.Operators.Semigroup

/-!
# Uniform convergence of the heat kernels

"From coupling to two endpoints" and "Identification everywhere" in `paper/kernels.tex`.

* `space_modulus`, `time_step`, `time_modulus`: regularity of the discrete densities.
* `kernel_extraction`: uniform limits along subsequences on compact positive time intervals.
* `compact_limit`: every extraction has the limit `q`, so the whole sequence converges.
* `kernelLimit_of_semigroupLimit`: `KernelLimit`, uniformly for all `t ≥ b`, from the strong
  convergence of the semigroups.
* `kernelLimit`: the first part of Theorem B, for the effective matrix of Theorem A and every heat
  kernel of the limiting problem. The semigroup limit is supplied by Operators.
-/

namespace ReflectedFiber.Kernel

open Filter Set
open scoped Topology BigOperators

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

private theorem eventually_clock_ge {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k in atTop, ∀ t ≥ a, a / 2 * (F.scale k : ℝ) ^ 2 ≤ F.clock k t := by
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  filter_upwards [hL.eventually_ge_atTop (2 / a), hL.eventually_ge_atTop 1] with k hk hk' t ht
  have h := Nat.lt_floor_add_one (t * (F.scale k : ℝ) ^ 2)
  change t * (F.scale k : ℝ) ^ 2 < (F.clock k t : ℝ) + 1 at h
  have hbig : 2 ≤ a * (F.scale k : ℝ) ^ 2 := by
    rw [div_le_iff₀ ha] at hk
    nlinarith [mul_nonneg (mul_nonneg ha.le (F.scale_cast_pos k).le) (sub_nonneg.mpr hk')]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (F.scale k : ℝ))]

/-- Uniform two-endpoint modulus in projected coordinates, on the whole positive-time tail. -/
theorem space_modulus (S : ScalingLimit F) {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ t ≥ a, ∀ z z' w w' : F.State k,
      dist (S.pos k z) (S.pos k z') ≤ δ → dist (S.pos k w) (S.pos k w') ≤ δ →
      |F.density k (F.clock k t) z w - F.density k (F.clock k t) z' w'| ≤ ε := by
  intro ε hε
  obtain ⟨r, hr, hreg⟩ :=
    Gaussian.density_regular S (Gaussian.gaussianBounds D) (half_pos ha) (ε / 2) (half_pos hε)
  obtain ⟨_, H, _, hH, hG⟩ := Geometry.family_dist_scaled D
  let δ := r / (3 * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hreg, eventually_clock_ge (F := F) ha, S.eventually_dist_scaled_X_lt hδ]
    with k hk ht hX t hta z z' w w' hz hw
  have hdist (x y : F.State k) (hxy : dist (S.pos k x) (S.pos k y) ≤ δ) :
      ((F.graph k).dist x y : ℝ) ≤ r * F.scale k := by
    change dist (S.X k x) (S.X k y) ≤ δ at hxy
    have e := dist_triangle4 (S.scaled k x) (S.X k x) (S.X k y) (S.scaled k y)
    rw [dist_comm (S.X k y) (S.scaled k y)] at e
    have he : dist (S.scaled k x) (S.scaled k y) ≤ 3 * δ := by linarith [hX x, hX y]
    calc
      _ ≤ H * (F.scale k * dist (S.scaled k x) (S.scaled k y)) := (hG F S k x y).2
      _ ≤ H * (F.scale k * (3 * δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (F.scale_cast_pos k).le) hH.le
      _ = r * F.scale k := by dsimp [δ]; field_simp
  have h₁ := hk (F.clock k t) z z' w (ht t hta) (hdist z z' hz)
  have h₂ := hk (F.clock k t) w w' z' (ht t hta) (hdist w w' hw)
  rw [Gaussian.density_comm _ _ w z', Gaussian.density_comm _ _ w' z'] at h₂
  exact (abs_sub_le _ (F.density k (F.clock k t) z' w) _).trans (by linarith)

/-- One-step time difference above a fixed positive diffusive time. -/
theorem time_step (S : ScalingLimit F) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ k in atTop, ∀ (r : ℕ) (z w : F.State k), a * (F.scale k : ℝ) ^ 2 ≤ r →
      |F.density k (r + 1) z w - F.density k r z w| ≤ C / (F.scale k : ℝ) ^ 2 := by
  obtain ⟨_, B, _, hB, hbd⟩ :=
    Gaussian.density_two_sided S (Gaussian.gaussianBounds D) (show 0 < a / 4 by positivity)
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  refine ⟨2 * B / a, by positivity, ?_⟩
  filter_upwards [hbd, hL.eventually_ge_atTop (8 / a), hL.eventually_ge_atTop 1]
    with k hk hk₁ hk₂ r z w hr
  let L : ℝ := F.scale k
  have hLk : 0 < L := F.scale_cast_pos k
  let l := r / 4
  let j := r - 2 * l
  have e : 2 * l + j = r := by dsimp [l, j]; omega
  have hbig : 8 ≤ a * L ^ 2 := by
    rw [div_le_iff₀ ha] at hk₁
    nlinarith [mul_nonneg (mul_nonneg ha.le hLk.le) (sub_nonneg.mpr hk₂)]
  have hr₁ : (r : ℝ) ≤ 4 * (l : ℝ) + 3 := by
    exact_mod_cast (show r ≤ 4 * l + 3 by dsimp [l]; omega)
  have hr₂ : (r : ℝ) ≤ 2 * (j : ℝ) := by
    exact_mod_cast (show r ≤ 2 * j by dsimp [j, l]; omega)
  have hl : a / 4 * L ^ 2 ≤ ((2 * l : ℕ) : ℝ) := by push_cast; linarith
  have hj : a * L ^ 2 / 2 ≤ (j : ℝ) + 1 := by linarith
  have hP : (F.P k).IsHermitian := D.P_isHermitian (F.rhs k)
  have heigen (i : F.State k) : hP.eigenvalues i ∈ Icc 0 1 := by
    apply (show spectrum ℝ (F.P k) ⊆ Icc 0 1 by
      rw [FiberFamily.P, Gaussian.P_eq_transition]
      exact Walk.spectrum_transition_subset)
    exact hP.eigenvalues_mem_spectrum_real i
  let M : ℝ := F.card k
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hs := mul_le_mul_of_nonneg_left (abs_pow_sub_le hP heigen l j z w) hM
  rw [e] at hs
  have hx (x : F.State k) : √M * √((F.P k ^ (2 * l)) x x) ≤ √B := by
    rw [← Real.sqrt_mul hM]
    exact Real.sqrt_le_sqrt (hk (2 * l) x x hl).2
  have hsqrt : M * (√((F.P k ^ (2 * l)) z z) * √((F.P k ^ (2 * l)) w w)) ≤ B := by
    rw [← Real.sq_sqrt hM]
    calc
      _ = (√M * √((F.P k ^ (2 * l)) z z)) * (√M * √((F.P k ^ (2 * l)) w w)) := by ring
      _ ≤ √B * √B := mul_le_mul (hx z) (hx w) (by positivity) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB.le
  change |M * (F.P k ^ (r + 1)) z w - M * (F.P k ^ r) z w| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hM]
  refine hs.trans ?_
  calc
    _ = (M * (√((F.P k ^ (2 * l)) z z) * √((F.P k ^ (2 * l)) w w))) /
        (j + 1 : ℝ) := by ring
    _ ≤ B / (j + 1 : ℝ) := div_le_div_of_nonneg_right hsqrt (by positivity)
    _ ≤ B / (a * L ^ 2 / 2) := div_le_div_of_nonneg_left hB.le (by positivity) hj
    _ = _ := by
      dsimp [L]
      field_simp [ha.ne', (F.scale_cast_pos k).ne']

/-- Time modulus in the original discrete clock, including the rounding error. -/
theorem time_modulus (S : ScalingLimit F) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ k in atTop, ∀ s ≥ a, ∀ t ≥ a, ∀ z w : F.State k,
      |F.density k (F.clock k s) z w - F.density k (F.clock k t) z w| ≤
        C * (|s - t| + ((F.scale k : ℝ) ^ 2)⁻¹) := by
  obtain ⟨C, hC, hstep⟩ := time_step S (half_pos ha)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hstep, eventually_clock_ge (F := F) ha] with k hk hclock
  let L : ℝ := F.scale k
  have hL : 0 < L := F.scale_cast_pos k
  suffices ∀ s ≥ a, ∀ t ≥ s, ∀ z w : F.State k,
      |F.density k (F.clock k s) z w - F.density k (F.clock k t) z w| ≤
        C * ((t - s) + (L ^ 2)⁻¹) by
    intro s hs t ht z w
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact this s hs t h z w
    · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
      exact this t ht s h z w
  intro s hs t hst z w
  let p := F.clock k s
  let q := F.clock k t
  have hpq : p ≤ q := Nat.floor_mono (mul_le_mul_of_nonneg_right hst (sq_nonneg L))
  have htel (i : ℕ) :
      |F.density k p z w - F.density k (p + i) z w| ≤ (i : ℝ) * (C / L ^ 2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := hk (p + i) z w ((hclock s hs).trans (by
        change (p : ℝ) ≤ ((p + i : ℕ) : ℝ)
        exact_mod_cast Nat.le_add_right p i))
      rw [abs_sub_comm] at h₁
      have h₂ := (abs_sub_le (F.density k p z w) (F.density k (p + i) z w)
        (F.density k (p + i + 1) z w)).trans (add_le_add ih h₁)
      simpa [Nat.cast_succ, add_mul, Nat.add_assoc] using h₂
  have hround : ((q - p : ℕ) : ℝ) ≤ (t - s) * L ^ 2 + 1 := by
    rw [Nat.cast_sub hpq]
    have hq : (q : ℝ) ≤ t * L ^ 2 := Nat.floor_le (mul_nonneg (ha.le.trans (hs.trans hst)) (sq_nonneg L))
    have hp : s * L ^ 2 < (p : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have h := htel (q - p)
  rw [Nat.add_sub_of_le hpq] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hround (by positivity)).trans_eq ?_)
  field_simp

/-- On a fixed compact positive-time interval, extract a continuous kernel from any subsequence.
The projected states become uniformly dense in the body by Hausdorff convergence. -/
theorem kernel_extraction (S : ScalingLimit F)
    {a b : ℝ} (ha : 0 < a) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (q : Icc a b × S.body × S.body → ℝ),
      StrictMono φ ∧ Continuous q ∧ ∀ ε > 0, ∀ᶠ i in atTop,
      ∀ (t : Icc a b) (z w : F.State (ψ (φ i))),
        |F.density (ψ (φ i)) (F.clock (ψ (φ i)) t) z w -
          q (t, ⟨S.pos _ z, S.pos_mem_body _ _⟩, ⟨S.pos _ w, S.pos_mem_body _ _⟩)| < ε := by
  classical
  let : CompactSpace S.body := isCompact_iff_compactSpace.mp S.isCompact_body
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  -- At each point choose a nearest projected state in the finite fiber.
  have hsel (k : ℕ) (x : S.body) :
      ∃ z : F.State k, ∀ w : F.State k, dist (S.pos k z) (x : S.V) ≤
          dist (S.pos k w) (x : S.V) := by
    obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ
      (fun w : F.State k => dist (S.pos k w) (x : S.V)) Finset.univ_nonempty
    exact ⟨z, fun w => hz w (Finset.mem_univ _)⟩
  choose pick hpick using hsel
  have near (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∀ x : S.body, ∃ z : F.State k,
        dist (S.pos k z) (x : S.V) < ε := by
    filter_upwards [S.tendsto_hausdorffDist.eventually_lt_const (half_pos hε),
      S.eventually_dist_scaled_X_lt (half_pos hε)] with k hk hX x
    have hx : ((x : S.V) : E n) ∈ S.K := x.2
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' hx hk (S.hausdorffEDist_ne_top k)
    refine ⟨z, ?_⟩
    change dist (S.X k z) ((x : S.V) : E n) < ε
    have e := dist_triangle (S.X k z) (S.scaled k z) ((x : S.V) : E n)
    rw [dist_comm (S.X k z) (S.scaled k z)] at e
    linarith [hX z]
  have hp (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∀ x : S.body, dist (S.pos k (pick k x)) (x : S.V) < ε := by
    filter_upwards [near ε hε] with k hk x
    obtain ⟨z, hz⟩ := hk x
    exact (hpick k x z).trans_lt hz
  let f (k : ℕ) (x : Icc a b × S.body × S.body) :=
    F.density k (F.clock k x.1) (pick k x.2.1) (pick k x.2.2)
  obtain ⟨_, B, hc, _, hB⟩ :=
    Gaussian.density_two_sided S (Gaussian.gaussianBounds D) (half_pos ha)
  have hbound : ∀ᶠ k in atTop, ∀ x, |f k x| ≤ B := by
    filter_upwards [hB, eventually_clock_ge (F := F) ha] with k hk ht x
    have h := hk (F.clock k x.1) (pick k x.2.1) (pick k x.2.2) (ht _ x.1.2.1)
    exact (abs_of_pos (hc.trans_le h.1)).trans_le h.2
  obtain ⟨C, hC, htime⟩ := time_modulus S ha
  have hmod (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ᶠ k in atTop, ∀ x y, dist x y < δ → dist (f k x) (f k y) ≤ ε := by
    obtain ⟨r, hr, hspace⟩ := space_modulus S ha (ε / 2) (half_pos hε)
    let δ := min (r / 3) (ε / (4 * C))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp F.tendsto_scale
    have hmesh : ∀ᶠ k in atTop, ((F.scale k : ℝ) ^ 2)⁻¹ ≤ δ := by
      filter_upwards [hL.eventually_ge_atTop (1 / δ), hL.eventually_ge_atTop 1] with k h₁ h₂
      rw [inv_le_comm₀ (pow_pos (F.scale_cast_pos k) 2) hδ]
      have h₃ : (F.scale k : ℝ) ≤ (F.scale k : ℝ) ^ 2 := by nlinarith
      simpa only [one_div] using h₁.trans h₃
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hspace, htime, hp δ hδ, hmesh] with k hk ht hnear hm x y hxy
    have hd := hxy
    change max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)) < δ at hd
    obtain ⟨hd₀, hdrest⟩ := max_lt_iff.mp hd
    obtain ⟨hd₁, hd₂⟩ := max_lt_iff.mp hdrest
    have hdist (u v : S.body) (huv : dist u v < δ) :
        dist (S.pos k (pick k u)) (S.pos k (pick k v)) ≤ r := by
      have h := dist_triangle4 (S.pos k (pick k u)) (u : S.V) (v : S.V) (S.pos k (pick k v))
      rw [dist_comm (v : S.V) (S.pos k (pick k v))] at h
      change dist (u : S.V) (v : S.V) < δ at huv
      have hcap : δ ≤ r / 3 := min_le_left _ _
      exact h.trans (by linarith [hnear u, hnear v])
    have h₁ := hk x.1 x.1.2.1 _ _ _ _ (hdist _ _ hd₁) (hdist _ _ hd₂)
    have h₂ := ht x.1 x.1.2.1 y.1 y.1.2.1 (pick k y.2.1) (pick k y.2.2)
    change |(x.1 : ℝ) - (y.1 : ℝ)| < δ at hd₀
    have h₃ : C * (|(x.1 : ℝ) - (y.1 : ℝ)| + ((F.scale k : ℝ) ^ 2)⁻¹) ≤ ε / 2 := by
      have hcap : δ ≤ ε / (4 * C) := min_le_right _ _
      rw [le_div_iff₀ (by positivity : 0 < 4 * C)] at hcap
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hd₀.le hm) hC.le]
    rw [Real.dist_eq]
    exact (abs_sub_le _ (F.density k (F.clock k x.1) (pick k y.2.1) (pick k y.2.2))
      _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq (by ring))
  obtain ⟨φ, q, hφ, hq, hu⟩ := extract_uniformly (fun i => f (ψ i))
    (hψ.tendsto_atTop.eventually hbound) (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hmod ε hε
      exact ⟨δ, hδ, hψ.tendsto_atTop.eventually h⟩)
  refine ⟨φ, q, hφ, hq, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hs⟩ := space_modulus S ha (ε / 2) (half_pos hε)
  filter_upwards [(hψ.comp hφ).tendsto_atTop.eventually hs, hu _ (half_pos hε)] with i hi hq' t z w
  let k := ψ (φ i)
  let x : S.body := ⟨S.pos k z, S.pos_mem_body k z⟩
  let y : S.body := ⟨S.pos k w, S.pos_mem_body k w⟩
  have hz : dist (S.pos k z) (S.pos k (pick k x)) ≤ δ := by
    rw [dist_comm]
    exact (hpick k x z).trans (by
      change dist (S.pos k z) (S.pos k z) ≤ δ
      simpa only [dist_self] using hδ.le)
  have hw : dist (S.pos k w) (S.pos k (pick k y)) ≤ δ := by
    rw [dist_comm]
    exact (hpick k y w).trans (by
      change dist (S.pos k w) (S.pos k w) ≤ δ
      simpa only [dist_self] using hδ.le)
  have h₁ := hi t t.2.1 z (pick k x) w (pick k y) hz hw
  have h₂ := hq' (t, x, y)
  rw [Real.dist_eq] at h₂
  exact (abs_sub_le _ (f k (t, x, y)) _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (by ring))

/-! ### Identification and late times -/

/-- Uniform convergence of the whole sequence on compact positive time intervals. The semigroup
limit is needed for continuous data only. -/
theorem compact_limit (S : ScalingLimit F) {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}
    (h : Body.IsHeatKernel S.body C q)
    (hs : ∀ f : S.V → ℝ, Continuous f → ∀ t > 0,
      S.Strong (fun k => (F.P k ^ F.clock k t).mulVec fun z => f (S.pos k z))
        (Body.heatOp S.body q t f))
    {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc a b, ∀ z w : F.State k,
      |F.density k (F.clock k t) z w - q t (S.pos k z) (S.pos k w)| < ε := by
  classical
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  obtain ⟨φ, Q, hφ, hQ, hlim⟩ := kernel_extraction S (b := b) ha ψ hψ
  have hθ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  -- the extracted kernel is `q` at every time of the interval
  have hid (t : Icc a b) (x y : S.body) : Q (t, x, y) = q t x y := by
    let p : S.V × S.V → ℝ := fun v =>
      if hv : v.1 ∈ S.body ∧ v.2 ∈ S.body then Q (t, ⟨v.1, hv.1⟩, ⟨v.2, hv.2⟩) else 0
    have hpQ (x y : S.body) : p (x, y) = Q (t, x, y) := dite_eq_left ⟨x.2, y.2⟩
    have hp : ContinuousOn p (S.body ×ˢ S.body) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun v : ↥(S.body ×ˢ S.body) =>
          Q (t, ⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩) := hQ.comp (by fun_prop)
      exact hc.congr fun v => (hpQ ⟨v.1.1, v.2.1⟩ ⟨v.1.2, v.2.2⟩).symm
    rw [← hpQ]
    refine kernel_identification (S.subseq _ hθ) h (ha.trans_le t.2.1)
      (fun i => F.clock (ψ (φ i)) t)
      (fun f hf => Compact.Strong.subseq (hs f hf t (ha.trans_le t.2.1)) hθ) hp
      (fun η hη => ?_) (x : S.V) x.2 (y : S.V) y.2
    filter_upwards [hlim η hη] with i hi z w
    have e := hi t z w
    rw [← hpQ] at e
    exact e
  obtain ⟨i, hi⟩ := (hlim ε hε).exists
  refine hbad (φ i) fun t ht z w => ?_
  have e := hi ⟨t, ht⟩ z w
  rwa [hid] at e

/-- **Uniform convergence of the kernels, conditional on the semigroup limit of Operators.** The
kernel `q` is any heat kernel of the limiting problem; its symmetry, positivity, conservation and
semigroup property are supplied by Neumann heat kernel. -/
theorem kernelLimit_of_semigroupLimit (S : ScalingLimit F) {C : S.V →L[ℝ] S.V}
    (hC : Body.IsPosDef C) {q : ℝ → S.V → S.V → ℝ} (h : Body.IsHeatKernel S.body C q)
    (hs : Contract.SemigroupLimit S q) : KernelLimit S q := by
  have hp := NeumannKernel.kernelProperties_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC h
  refine kernelLimit_of_compact S h hp fun a ha b ε hε => compact_limit S h
    (fun f hf t ht => hs _ _ ?_ t ht) ha hε
  refine ⟨Compact.memLp_of_continuous (Compact.measureLimit S) hf, fun δ hδ => ⟨f, hf, ?_, ?_⟩⟩
  · simpa using hδ
  · exact .of_forall fun k => by simpa [FiberFamily.inner] using hδ

/-- **Theorem B, first part.** For the matrix of Theorem A and every heat kernel of the limiting
problem, the densities converge uniformly in both endpoints and in all `t ≥ b`, for every `b > 0`. -/
theorem kernelLimit (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) {q : ℝ → S.V → S.V → ℝ} (h : Body.IsHeatKernel S.body C q) :
    KernelLimit S q :=
  kernelLimit_of_semigroupLimit S hC.toIsPosDef h (Operators.semigroupLimit S Λ hC h)

end ReflectedFiber.Kernel
