module

public import ReflectedFiber.Columns
public import ReflectedFiber.Contracts
public import ReflectedFiber.Consequences.Formulas

/-!
# The limit body from convergent real solutions with positive entries

The approximation step of Chapter 51 §1 (`paper/special.tex`, "The real body is approximated by the
integer fibers"). Let `A ≥ 0` have a positive entry in every column. Suppose real solutions `p_k` of
`A x = b_k / L_k` converge to a point `q` with strictly positive coordinates.

* `eventually_near`: the scaled fibers and `P = {x ≥ 0 : A x = A q}` are uniformly close. The
  difference `p_k - q` corrects the margins, so no right inverse of `A` is needed. The remaining
  difference to a state is rounded in the kernel lattice, and interpolation toward `q` keeps the
  coordinates nonnegative.
* `exists_scalingLimit`: the family satisfies the hypotheses of Chapter 4 with limit body `P - q`.
* `tendsto_coordMax`, `labels`: every coordinate diverges, so `H = ∅` in Theorem A.
-/

public section

noncomputable section

open Finset Filter Metric Set Topology

namespace ReflectedFiber.Multiplicity.LimitBody

open ReflectedFiber.Columns ReflectedFiber.Consequences

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- The row sums `A x` of a real point. -/
def rowSum (D : MoveData m n) (x : E n) (r : Fin m) : ℝ := ∑ j, (D.A r j : ℝ) * x j

theorem rowSum_add (x y : E n) (r) : rowSum D (x + y) r = rowSum D x r + rowSum D y r := by
  simp [rowSum, mul_add, sum_add_distrib]

theorem rowSum_sub (x y : E n) (r) : rowSum D (x - y) r = rowSum D x r - rowSum D y r := by
  simp [rowSum, mul_sub, sum_sub_distrib]

theorem rowSum_smul (t : ℝ) (x : E n) (r) : rowSum D (t • x) r = t * rowSum D x r := by
  simp only [rowSum, mul_sum, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- The polytope `P = {x ≥ 0 : A x = A q}`. -/
def body (D : MoveData m n) (q : E n) : Set (E n) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ r, rowSum D x r = rowSum D q r}

/-- The sum of all row sums. It bounds the norm of a nonnegative point. -/
def total (D : MoveData m n) (x : E n) : ℝ := ∑ r, rowSum D x r

theorem norm_le_sum_abs (x : E n) : ‖x‖ ≤ ∑ j, |x j| := by
  refine le_of_sq_le_sq ?_ (sum_nonneg fun j _ => abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |x j|) fun j _ => abs_nonneg _

/-- `A ≥ 0` entrywise, with a positive entry in every column. -/
def Covers (D : MoveData m n) : Prop := (∀ r j, 0 ≤ D.A r j) ∧ ∀ j, ∃ r, 1 ≤ D.A r j

theorem norm_le_total (hA : Covers D) {x : E n} (hx : ∀ j, 0 ≤ x j) : ‖x‖ ≤ total D x := by
  refine (norm_le_sum_abs x).trans ?_
  have e : total D x = ∑ j, (∑ r, (D.A r j : ℝ)) * x j := by
    simp only [total, rowSum, sum_mul]
    exact sum_comm
  rw [e]
  refine sum_le_sum fun j _ => ?_
  rw [abs_of_nonneg (hx j)]
  obtain ⟨r, hr⟩ := hA.2 j
  have h1 : (1 : ℝ) ≤ D.A r j := by exact_mod_cast hr
  have h2 : (D.A r j : ℝ) ≤ ∑ r, (D.A r j : ℝ) :=
    single_le_sum (f := fun r => (D.A r j : ℝ)) (fun r _ => by exact_mod_cast hA.1 r j)
      (Finset.mem_univ r)
  nlinarith [hx j]

theorem isCompact_body (hA : Covers D) (q : E n) : IsCompact (body D q) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [body, rowSum, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  · refine isBounded_iff_forall_norm_le.2 ⟨total D q, fun x hx => ?_⟩
    refine (norm_le_total hA hx.1).trans (le_of_eq ?_)
    exact sum_congr rfl fun r _ => hx.2 r

theorem rowSum_state (k : ℕ) (z : F.State k) (r) :
    rowSum D ((F.scale k : ℝ)⁻¹ • toE z.1) r = F.rhs k r / F.scale k := by
  have h := congrFun z.2.2 r
  simp only [Matrix.mulVec, dotProduct] at h
  have h' : rowSum D (toE z.1) r = F.rhs k r := by
    simp only [rowSum, toE_apply]
    exact_mod_cast h
  rw [rowSum_smul, h', inv_mul_eq_div]

/-- A real solution whose coordinates exceed the rounding error is close to a state. -/
theorem exists_state_near (D : MoveData m n) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : FiberFamily D) (k : ℕ)
    (y : E n), (∀ j, R / F.scale k ≤ y j) → (∀ r, rowSum D y r = F.rhs k r / F.scale k) →
    ∃ z : F.State k, dist ((F.scale k : ℝ)⁻¹ • toE z.1) y ≤ R / F.scale k := by
  let Γ : AddSubgroup (Fin n → ℤ) :=
    { carrier := {z | ∀ r, ∑ i, D.A r i * z i = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy r => by simp [mul_add, sum_add_distrib, hx r, hy r]
      neg_mem' := fun {x} hx r => by simp [hx r] }
  obtain ⟨R, hR⟩ := exists_round_uniform Γ
  have hR0 : 0 ≤ R := by
    obtain ⟨u, _, hu⟩ := hR 0 (Submodule.zero_mem _)
    exact (norm_nonneg _).trans hu
  refine ⟨R, hR0, fun F k y hy hyA => ?_⟩
  obtain ⟨z₀⟩ : Nonempty (F.State k) := (F.nonempty k).to_subtype
  have hL := F.scale_cast_pos k
  obtain ⟨u, hu, hur⟩ := hR ((F.scale k : ℝ) • y - toE z₀.1)
    (mem_span_int_solutions D.A _ fun r => by
      change rowSum D _ r = 0
      have h0 := rowSum_state k z₀ r
      rw [rowSum_smul, inv_mul_eq_div, div_left_inj₀ hL.ne'] at h0
      rw [rowSum_sub, rowSum_smul, hyA, h0, mul_div_cancel₀ _ hL.ne', sub_self])
  have hd : dist ((F.scale k : ℝ)⁻¹ • toE (z₀.1 + u)) y ≤ R / F.scale k := by
    have e : (F.scale k : ℝ)⁻¹ • toE (z₀.1 + u) - y =
        (F.scale k : ℝ)⁻¹ • (toE u - ((F.scale k : ℝ) • y - toE z₀.1)) := by
      ext j
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply, Pi.add_apply,
        Int.cast_add]
      field_simp
      ring
    rw [dist_eq_norm, e, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hur hL.le
  refine ⟨⟨z₀.1 + u, fun j => ?_, ?_⟩, hd⟩
  · have h1 := (PiLp.norm_apply_le ((F.scale k : ℝ)⁻¹ • toE (z₀.1 + u) - y) j).trans
      ((dist_eq_norm _ _).symm.trans_le hd)
    rw [Real.norm_eq_abs] at h1
    have h2 := (abs_le.1 h1).1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply] at h2
    have h3 : 0 ≤ (F.scale k : ℝ)⁻¹ * ((z₀.1 + u) j : ℝ) := by linarith [hy j]
    have h4 := nonneg_of_mul_nonneg_right h3 (inv_pos.2 hL)
    exact_mod_cast h4
  · rw [Matrix.mulVec_add, z₀.2.2]
    funext r
    have := hu r
    simp [Matrix.mulVec, dotProduct, this]

/-- Real solutions `p_k` of the scaled equations converging to a strictly positive point `q`. -/
structure Approx (F : FiberFamily D) (p : ℕ → E n) (q : E n) : Prop where
  covers : Covers D
  pos : ∀ j, 0 < q j
  tendsto : Tendsto p atTop (𝓝 q)
  solves : ∀ᶠ k in atTop, ∀ r, rowSum D (p k) r = F.rhs k r / F.scale k

variable {p : ℕ → E n} {q : E n}

theorem Approx.exists_slack (h : Approx F p q) : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ q j := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun j => (hn.false j).elim⟩
  · obtain ⟨j₀, h₀⟩ := Finite.exists_min fun j => q j
    exact ⟨q j₀, h.pos j₀, h₀⟩

theorem Approx.self_mem (h : Approx F p q) : q ∈ body D q := ⟨fun j => (h.pos j).le, fun _ => rfl⟩

/-- The points `p_k` give the hypothesis of Formulas. -/
theorem Approx.positivePoint (h : Approx F p q) : PositivePoint F := by
  obtain ⟨δ, hδ, hδq⟩ := h.exists_slack
  refine ⟨δ / 2, half_pos hδ, Eventually.frequently ?_⟩
  filter_upwards [h.solves, h.tendsto.eventually (ball_mem_nhds q (half_pos hδ))] with k h1 h2
  refine ⟨p k, fun j => ?_, h1⟩
  have h3 := (PiLp.norm_apply_le (p k - q) j).trans_lt ((dist_eq_norm _ _).symm.trans_lt h2)
  rw [Real.norm_eq_abs] at h3
  have h4 := (abs_lt.1 h3).1
  simp only [PiLp.sub_apply] at h4
  linarith [hδq j]

/-- The scaled fibers and the polytope are uniformly close. -/
theorem Approx.eventually_near (h : Approx F p q) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    (∀ z : F.State k, ∃ x ∈ body D q, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε) ∧
    ∀ x ∈ body D q, ∃ z : F.State k, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε := by
  obtain ⟨δ, hδ, hδq⟩ := h.exists_slack
  obtain ⟨R, hR0, hR⟩ := exists_state_near D
  have hbody : ∀ x ∈ body D q, ‖x‖ ≤ total D q := fun x hx =>
    (norm_le_total h.covers hx.1).trans (le_of_eq (sum_congr rfl fun r _ => hx.2 r))
  have hM0 : 0 ≤ total D q := (norm_nonneg q).trans (hbody q h.self_mem)
  set M := total D q with hM
  -- interpolation parameter for the lower inclusion
  set s : ℝ := ε / (4 * (2 * M + 1) + ε) with hs
  have hden : 0 < 4 * (2 * M + 1) + ε := by positivity
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith)
  have hsM : s * (2 * M) ≤ ε / 4 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  have hη : Tendsto (fun k => ‖p k - q‖) atTop (𝓝 0) := by
    have := (h.tendsto.sub_const q).norm
    rwa [sub_self, norm_zero] at this
  have htot : Tendsto (fun k => total D (p k)) atTop (𝓝 M) := by
    have hc : Continuous fun x : E n => total D x := by
      unfold total rowSum
      fun_prop
    exact (hc.tendsto q).comp h.tendsto
  have hC : 0 < (2 * M + 1) / δ + 2 := by positivity
  filter_upwards [h.solves, hη.eventually_lt_const (show 0 < ε / 4 by positivity),
    hη.eventually_lt_const (show 0 < s * δ / 2 by positivity),
    hη.eventually_lt_const (show 0 < ε / ((2 * M + 1) / δ + 2) by positivity),
    htot.eventually_lt_const (lt_add_one M),
    ((tendsto_scale_real (F := F)).const_div_atTop R).eventually_lt_const
      (show 0 < s * δ / 2 by positivity),
    ((tendsto_scale_real (F := F)).const_div_atTop R).eventually_lt_const
      (show 0 < ε / 4 by positivity)] with k hsol h1 h2 h3 h4 h5 h6
  set η := ‖p k - q‖ with hηdef
  have hη0 : 0 ≤ η := norm_nonneg _
  have hcoord (j) : |p k j - q j| ≤ η := by
    simpa using PiLp.norm_apply_le (p k - q) j
  refine ⟨fun z => ?_, fun x hx => ?_⟩
  · -- correct the margins by `q - p_k`, then interpolate toward `q`
    set y₀ := (F.scale k : ℝ)⁻¹ • toE z.1 with hy₀
    have hy₀0 (j) : 0 ≤ y₀ j := by
      have : (0 : ℝ) ≤ z.1 j := by exact_mod_cast z.2.1 j
      simpa [hy₀] using mul_nonneg (inv_nonneg.2 (F.scale_cast_pos k).le) this
    have hrow (r) : rowSum D y₀ r = rowSum D (p k) r := by rw [hy₀, rowSum_state, hsol]
    have hy₀M : ‖y₀‖ ≤ M + 1 := by
      refine (norm_le_total h.covers hy₀0).trans ?_
      have : total D y₀ = total D (p k) := sum_congr rfl fun r _ => hrow r
      linarith
    let t := η / (η + δ)
    have hηδ : 0 < η + δ := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hηδ).2 (by linarith)
    let y := y₀ + (q - p k)
    refine ⟨(1 - t) • y + t • q, ⟨fun j => ?_, fun r => ?_⟩, ?_⟩
    · have hyj : -η ≤ y j := by
        have := (abs_le.1 (hcoord j)).2
        have h0 := hy₀0 j
        simp only [y, PiLp.add_apply, PiLp.sub_apply]
        linarith
      have e : (1 - t) * -η + t * δ = 0 := by
        simp only [t]
        field_simp
        ring
      have g1 := mul_le_mul_of_nonneg_left hyj (sub_nonneg.2 ht1)
      have g2 := mul_le_mul_of_nonneg_left (hδq j) ht0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · rw [rowSum_add, rowSum_smul, rowSum_smul]
      have : rowSum D y r = rowSum D q r := by
        simp only [y]
        rw [rowSum_add, rowSum_sub, hrow]
        ring
      rw [this]
      ring
    · have e : y₀ - ((1 - t) • y + t • q) = (p k - q) + t • (y₀ - p k) := by
        simp only [y]
        module
      have hpk : ‖p k‖ ≤ M + η := by
        have := norm_add_le (p k - q) q
        rw [sub_add_cancel] at this
        linarith [hbody q h.self_mem]
      have ht : t * (2 * M + 1 + η) ≤ η * ((2 * M + 1) / δ + 2) - η := by
        have hη1 : t * (2 * M + 1 + η) = η * ((2 * M + 1 + η) / (η + δ)) := by
          simp only [t]
          ring
        have hη2 : (2 * M + 1 + η) / (η + δ) ≤ (2 * M + 1) / δ + 1 := by
          rw [div_add_one hδ.ne', div_le_div_iff₀ hηδ hδ]
          nlinarith [mul_nonneg hM0 hη0, mul_nonneg hη0 hδ.le]
        rw [hη1]
        nlinarith [mul_le_mul_of_nonneg_left hη2 hη0]
      rw [dist_eq_norm, e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg ht0]
      have g1 : ‖y₀ - p k‖ ≤ 2 * M + 1 + η := (norm_sub_le _ _).trans (by linarith)
      have g2 := mul_le_mul_of_nonneg_left g1 ht0
      rw [lt_div_iff₀ hC] at h3
      linarith
  · -- interpolate toward `q`, correct the margins by `p_k - q`, then round
    let y := (1 - s) • x + s • q + (p k - q)
    have hyj (j) : s * δ / 2 ≤ y j := by
      have g1 := (abs_le.1 (hcoord j)).1
      have g2 := mul_nonneg (sub_nonneg.2 hs1) (hx.1 j)
      have g3 := mul_le_mul_of_nonneg_left (hδq j) hs0.le
      simp only [y, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    obtain ⟨z, hz⟩ := hR F k y (fun j => h5.le.trans (hyj j)) fun r => by
      simp only [y]
      rw [rowSum_add, rowSum_add, rowSum_smul, rowSum_smul, rowSum_sub, hx.2, hsol]
      ring
    refine ⟨z, ?_⟩
    have hyx : dist y x ≤ s * (2 * M) + η := by
      have e : y - x = s • (q - x) + (p k - q) := by
        simp only [y]
        module
      rw [dist_eq_norm, e]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hs0.le
      linarith [hbody x hx, hbody q h.self_mem]
    have := dist_triangle ((F.scale k : ℝ)⁻¹ • toE z.1) y x
    linarith

/-- **The limit body.** The fibers satisfy the hypotheses of Chapter 4 with limit body `P - q`. -/
theorem Approx.exists_scalingLimit (h : Approx F p q) :
    ∃ S : ScalingLimit F, S.K = (fun x => x - q) '' body D q := by
  choose base hbase using fun k =>
    Finite.exists_min fun z : F.State k => dist ((F.scale k : ℝ)⁻¹ • toE z.1) q
  have hnt : (body D q).Nontrivial := by
    obtain ⟨δ, hδ, hδq⟩ := h.exists_slack
    obtain ⟨g, hg⟩ := D.moves_nonempty
    have hg0 : toE g ≠ 0 := fun h0 => D.ne_zero g hg <| funext fun j => by
      have := congrArg (fun x : E n => x j) h0
      simpa using this
    have hgA (r) : rowSum D (toE g) r = 0 := by
      have := congrFun (D.mulVec_eq_zero g hg) r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [rowSum, toE_apply]
      exact_mod_cast this
    have hN : 0 < ‖toE g‖ := norm_pos_iff.2 hg0
    refine ⟨q, h.self_mem, q + (δ / ‖toE g‖) • toE g, ⟨fun j => ?_, fun r => ?_⟩, fun he => ?_⟩
    · have h1 := (abs_le.1 (PiLp.norm_apply_le (toE g) j)).1
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hδ hN).le
      have h3 : δ / ‖toE g‖ * -‖toE g‖ = -δ := by field_simp
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hδq j]
    · rw [rowSum_add, rowSum_smul, hgA, mul_zero, add_zero]
    · have h1 : (δ / ‖toE g‖) • toE g = 0 := by simpa using he.symm
      exact (smul_ne_zero (div_pos hδ hN).ne' hg0) h1
  refine ⟨⟨base, (fun x => x - q) '' body D q, (isCompact_body h.covers q).image (by fun_prop),
    hnt.image sub_left_injective, ?_⟩, rfl⟩
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨ε, hε0, hεe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hε : 0 < ε := by simpa using hεe.1
  filter_upwards [h.eventually_near (half_pos hε)] with k ⟨h1, h2⟩
  have h0 : dist ((F.scale k : ℝ)⁻¹ • toE (base k).1) q < ε / 2 := by
    obtain ⟨z, hz⟩ := h2 q h.self_mem
    exact (hbase k z).trans_lt hz
  have key (z : F.State k) (x : E n) (hd : dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε / 2) :
      edist ((F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)) (x - q) ≤ ENNReal.ofReal ε := by
    rw [edist_dist, smul_sub]
    refine ENNReal.ofReal_le_ofReal ((dist_sub_sub_le _ _ _ _).trans ?_)
    linarith
  refine le_trans (hausdorffEDist_le_of_mem_edist ?_ ?_) hεe.2.le
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, hd⟩ := h1 z
    exact ⟨_, mem_image_of_mem _ hx, key z x hd⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hd⟩ := h2 x hx
    exact ⟨_, ⟨z, rfl⟩, by rw [edist_comm]; exact key z x hd⟩

/-- Every coordinate maximum diverges. -/
theorem Approx.tendsto_coordMax (h : Approx F p q) (i : Fin n) :
    Tendsto (fun k => F.coordMax k i) atTop atTop := by
  have hi := h.pos i
  have hlin : Tendsto (fun k => (F.scale k : ℝ) * (q i / 2)) atTop atTop :=
    (tendsto_scale_real (F := F)).atTop_mul_const (half_pos hi)
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [h.eventually_near (half_pos hi), hlin.eventually_ge_atTop (B : ℝ)] with k hk hB
  obtain ⟨z, hz⟩ := hk.2 q h.self_mem
  have h1 := (PiLp.norm_apply_le ((F.scale k : ℝ)⁻¹ • toE z.1 - q) i).trans_lt
    (by rw [← dist_eq_norm]; exact hz)
  rw [Real.norm_eq_abs] at h1
  have h2 := (abs_lt.1 h1).1
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply] at h2
  have hL := F.scale_cast_pos k
  have h3 : q i / 2 < (F.scale k : ℝ)⁻¹ * (z.1 i : ℝ) := by linarith
  rw [inv_mul_eq_div, lt_div_iff₀ hL] at h3
  have h4 : (B : ℝ) ≤ z.1 i := by linarith
  have h5 : B ≤ z.1 i := by exact_mod_cast h4
  exact h5.trans (Finset.le_sup' (fun z : F.State k => z.1 i) (Finset.mem_univ z))

/-- The labels of Theorem A, with no bounded coordinate. -/
def Approx.labels (h : Approx F p q) : BoundedLabels F where
  H := ∅
  bounded i hi := absurd hi (Finset.notMem_empty i)
  diverging i _ := h.tendsto_coordMax i
  Y := {0}
  shift := 0
  image_eq k := by
    classical
    have hsub : Subsingleton (((∅ : Finset (Fin n)) : Type) → ℤ) :=
      ⟨fun f g => funext fun i => absurd i.2 (Finset.notMem_empty i.1)⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨z⟩ : Nonempty (F.State k) := (F.nonempty k).to_subtype
    exact ⟨fun _ => ⟨0, rfl, Subsingleton.elim _ _⟩, fun _ => ⟨z, Subsingleton.elim _ _⟩⟩

end ReflectedFiber.Multiplicity.LimitBody
