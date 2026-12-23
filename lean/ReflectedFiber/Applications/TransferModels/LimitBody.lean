import ReflectedFiber.Consequences.Formulas
import ReflectedFiber.Consequences.Reflection.Coord
import ReflectedFiber.Cell

/-!
# The limit body under strict feasibility

The approximation argument of Chapter 48 (`paper/special.tex`, "Particles transferred on a graph"
and "Network constraints"): round the difference from a real point in the fixed kernel lattice,
absorb the error in the slack, and interpolate toward a strict point at the boundary.

This is the argument of `Multiplicity.LimitBody` with two changes, both needed for networks.

* The matrix may have negative entries. Boundedness comes from a combination of the rows whose
  coefficients are all at least one (`Approx.bounded`), for example the capacity equations.
* A coordinate is `Frozen` if it vanishes on the real kernel. No strictness is required there, so a
  bridge may be saturated in the limit.

Main statements, for `Approx F w p q`:

* `exists_scalingLimit`: the hypotheses of Chapter 4 hold with the body `{x ≥ 0 : A x = A q} - q`;
* `mem_V_iff`: `V = ker A`;
* `exists_operator`: `C v = p ∑ ⟪v, g⟫ g` is the matrix of Theorem A on every subsequence;
* `isSmoothFace`: points with exactly one active constraint lie on smooth faces.
-/

noncomputable section

open Finset Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels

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

theorem rowSum_move {g : Fin n → ℤ} (hg : g ∈ D.moves) (r) : rowSum D (toE g) r = 0 :=
  sum_move_eq_zero hg r

/-- The polytope `{x ≥ 0 : A x = A q}`. -/
def polytope (D : MoveData m n) (q : E n) : Set (E n) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ r, rowSum D x r = rowSum D q r}

/-- A coordinate that vanishes on the real kernel of `A`. -/
def Frozen (D : MoveData m n) (j : Fin n) : Prop := ∀ x : E n, (∀ r, rowSum D x r = 0) → x j = 0

/-- A combination of the row sums. -/
def total (D : MoveData m n) (w : Fin m → ℝ) (x : E n) : ℝ := ∑ r, w r * rowSum D x r

theorem norm_le_total {w : Fin m → ℝ} (hA : ∀ j, 1 ≤ ∑ r, w r * (D.A r j : ℝ)) {x : E n}
    (hx : ∀ j, 0 ≤ x j) : ‖x‖ ≤ total D w x := by
  have h1 : ‖x‖ ≤ ∑ j, |x j| := by
    refine le_of_sq_le_sq ?_ (sum_nonneg fun j _ => abs_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs] using
      sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |x j|) fun j _ => abs_nonneg _
  have e : total D w x = ∑ j, (∑ r, w r * (D.A r j : ℝ)) * x j := by
    simp only [total, rowSum, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [e]
  refine h1.trans (sum_le_sum fun j _ => ?_)
  rw [abs_of_nonneg (hx j)]
  exact le_mul_of_one_le_left (hx j) (hA j)

theorem isCompact_polytope {w : Fin m → ℝ} (hA : ∀ j, 1 ≤ ∑ r, w r * (D.A r j : ℝ)) (q : E n) :
    IsCompact (polytope D q) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [polytope, rowSum, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  · refine isBounded_iff_forall_norm_le.2 ⟨total D w q, fun x hx => ?_⟩
    refine (norm_le_total hA hx.1).trans (le_of_eq ?_)
    exact sum_congr rfl fun r _ => by rw [hx.2 r]

theorem rowSum_state (k : ℕ) (z : F.State k) (r) :
    rowSum D ((F.scale k : ℝ)⁻¹ • toE z.1) r = F.rhs k r / F.scale k := by
  have h := congrFun z.2.2 r
  simp only [Matrix.mulVec, dotProduct] at h
  have h' : rowSum D (toE z.1) r = F.rhs k r := by
    simp only [rowSum, toE_apply]
    exact_mod_cast h
  rw [rowSum_smul, h', inv_mul_eq_div]

/-- A real solution whose free coordinates exceed the rounding error is close to a state. -/
theorem exists_state_near (D : MoveData m n) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : FiberFamily D) (k : ℕ)
    (y : E n), (∀ j, ¬Frozen D j → R / F.scale k ≤ y j) →
    (∀ r, rowSum D y r = F.rhs k r / F.scale k) →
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
  · by_cases hj : Frozen D j
    · have h0 : toE u j = 0 := hj _ fun r => by
        have := hu r
        simp only [rowSum, toE_apply]
        exact_mod_cast this
      have h1 : u j = 0 := by
        rw [toE_apply] at h0
        exact_mod_cast h0
      change 0 ≤ z₀.1 j + u j
      rw [h1, add_zero]
      exact z₀.2.1 j
    · have h1 := (PiLp.norm_apply_le ((F.scale k : ℝ)⁻¹ • toE (z₀.1 + u) - y) j).trans
        ((dist_eq_norm _ _).symm.trans_le hd)
      rw [Real.norm_eq_abs] at h1
      have h2 := (abs_le.1 h1).1
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply] at h2
      have h3 : 0 ≤ (F.scale k : ℝ)⁻¹ * ((z₀.1 + u) j : ℝ) := by linarith [hy j hj]
      have h4 := nonneg_of_mul_nonneg_right h3 (inv_pos.2 hL)
      exact_mod_cast h4
  · rw [Matrix.mulVec_add, z₀.2.2]
    funext r
    have := hu r
    simp [Matrix.mulVec, dotProduct, this]

/-- **Strict feasibility.** Real solutions `p_k` of the scaled equations converge to `q`, which is
strictly positive in every coordinate that varies on the kernel. The combination `w` of the rows
bounds the fibers. -/
structure Approx (F : FiberFamily D) (w : Fin m → ℝ) (p : ℕ → E n) (q : E n) : Prop where
  bounded : ∀ j, 1 ≤ ∑ r, w r * (D.A r j : ℝ)
  nonneg : ∀ j, 0 ≤ q j
  pos : ∀ j, ¬Frozen D j → 0 < q j
  tendsto : Tendsto p atTop (𝓝 q)
  solves : ∀ᶠ k in atTop, ∀ r, rowSum D (p k) r = F.rhs k r / F.scale k

namespace Approx

variable {w : Fin m → ℝ} {p : ℕ → E n} {q : E n}

theorem exists_slack (h : Approx F w p q) : ∃ δ : ℝ, 0 < δ ∧ ∀ j, ¬Frozen D j → δ ≤ q j := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun j => (hn.false j).elim⟩
  · obtain ⟨j₀, h₀⟩ := Finite.exists_min fun j => if Frozen D j then 1 else q j
    refine ⟨_, ?_, fun j hj => (h₀ j).trans (by rw [ite_eq_right hj])⟩
    by_cases hj : Frozen D j₀
    · rw [ite_eq_left hj]; exact one_pos
    · rw [ite_eq_right hj]; exact h.pos j₀ hj

theorem self_mem (h : Approx F w p q) : q ∈ polytope D q := ⟨h.nonneg, fun _ => rfl⟩

/-- The scaled fibers and the polytope are uniformly close. -/
theorem eventually_near (h : Approx F w p q) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    (∀ z : F.State k, ∃ x ∈ polytope D q, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε) ∧
    ∀ x ∈ polytope D q, ∃ z : F.State k, dist ((F.scale k : ℝ)⁻¹ • toE z.1) x < ε := by
  obtain ⟨δ, hδ, hδq⟩ := h.exists_slack
  obtain ⟨R, hR0, hR⟩ := exists_state_near D
  have hbody : ∀ x ∈ polytope D q, ‖x‖ ≤ total D w q := fun x hx =>
    (norm_le_total h.bounded hx.1).trans (le_of_eq (sum_congr rfl fun r _ => by rw [hx.2 r]))
  have hM0 : 0 ≤ total D w q := (norm_nonneg q).trans (hbody q h.self_mem)
  set M := total D w q with hM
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
  have htot : Tendsto (fun k => total D w (p k)) atTop (𝓝 M) := by
    have hc : Continuous fun x : E n => total D w x := by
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
  · set y₀ := (F.scale k : ℝ)⁻¹ • toE z.1 with hy₀
    have hy₀0 (j) : 0 ≤ y₀ j := by
      have : (0 : ℝ) ≤ z.1 j := by exact_mod_cast z.2.1 j
      simpa [hy₀] using mul_nonneg (inv_nonneg.2 (F.scale_cast_pos k).le) this
    have hrow (r) : rowSum D y₀ r = rowSum D (p k) r := by rw [hy₀, rowSum_state, hsol]
    have hy₀M : ‖y₀‖ ≤ M + 1 := by
      refine (norm_le_total h.bounded hy₀0).trans ?_
      have : total D w y₀ = total D w (p k) := sum_congr rfl fun r _ => by rw [hrow r]
      linarith
    let t := η / (η + δ)
    have hηδ : 0 < η + δ := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hηδ).2 (by linarith)
    let y := y₀ + (q - p k)
    refine ⟨(1 - t) • y + t • q, ⟨fun j => ?_, fun r => ?_⟩, ?_⟩
    · by_cases hj : Frozen D j
      · have e0 : y₀ j - p k j = 0 := by
          have := hj (y₀ - p k) fun r => by rw [rowSum_sub, hrow, sub_self]
          simpa using this
        have e : ((1 - t) • y + t • q) j = q j := by
          simp only [y, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (1 - t) * e0
        rw [e]
        exact h.nonneg j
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
        have g2 := mul_le_mul_of_nonneg_left (hδq j hj) ht0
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
  · let y := (1 - s) • x + s • q + (p k - q)
    have hyj (j) (hj : ¬Frozen D j) : s * δ / 2 ≤ y j := by
      have g1 := (abs_le.1 (hcoord j)).1
      have g2 := mul_nonneg (sub_nonneg.2 hs1) (hx.1 j)
      have g3 := mul_le_mul_of_nonneg_left (hδq j hj) hs0.le
      simp only [y, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    obtain ⟨z, hz⟩ := hR F k y (fun j hj => h5.le.trans (hyj j hj)) fun r => by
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

/-- A short segment in every kernel direction stays in the polytope. -/
theorem exists_smul_mem (h : Approx F w p q) {v : E n} (hv : ∀ r, rowSum D v r = 0) :
    ∃ t : ℝ, 0 < t ∧ q + t • v ∈ polytope D q := by
  obtain ⟨δ, hδ, hδq⟩ := h.exists_slack
  have hN : 0 < ‖v‖ + 1 := by positivity
  refine ⟨δ / (‖v‖ + 1), by positivity, fun j => ?_, fun r => ?_⟩
  · by_cases hj : Frozen D j
    · simpa [hj v hv] using h.nonneg j
    · have h1 := (abs_le.1 (PiLp.norm_apply_le v j)).1
      have h2 : δ / (‖v‖ + 1) * -(‖v‖ + 1) ≤ δ / (‖v‖ + 1) * v j :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : δ / (‖v‖ + 1) * -(‖v‖ + 1) = -δ := by field_simp
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hδq j hj]
  · rw [rowSum_add, rowSum_smul, hv, mul_zero, add_zero]

/-- **The limit body.** The hypotheses of Chapter 4 hold with limit body `P - q`, and the scaled base
points converge to `q`. -/
theorem exists_scalingLimit (h : Approx F w p q) :
    ∃ S : ScalingLimit F, S.K = (fun x => x - q) '' polytope D q ∧
      ∀ j, Tendsto (fun k => offset S k j) atTop (𝓝 (q j)) := by
  choose base hbase using fun k =>
    Finite.exists_min fun z : F.State k => dist ((F.scale k : ℝ)⁻¹ • toE z.1) q
  have hnt : (polytope D q).Nontrivial := by
    obtain ⟨g, hg⟩ := D.moves_nonempty
    have hg0 : toE g ≠ 0 := fun h0 => D.ne_zero g hg <| funext fun j => by
      have := congrArg (fun x : E n => x j) h0
      simpa using this
    obtain ⟨t, ht, hm⟩ := h.exists_smul_mem (rowSum_move hg)
    refine ⟨q, h.self_mem, _, hm, fun he => ?_⟩
    have h1 : t • toE g = 0 := by simpa using he.symm
    exact (smul_ne_zero ht.ne' hg0) h1
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, dist ((F.scale k : ℝ)⁻¹ • toE (base k).1) q < ε := by
    filter_upwards [h.eventually_near hε] with k hk
    obtain ⟨z, hz⟩ := hk.2 q h.self_mem
    exact (hbase k z).trans_lt hz
  refine ⟨⟨base, (fun x => x - q) '' polytope D q,
    (isCompact_polytope h.bounded q).image (by fun_prop),
    hnt.image sub_left_injective, ?_⟩, rfl, fun j => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨ε, hε0, hεe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
    have hε : 0 < ε := by simpa using hεe.1
    filter_upwards [h.eventually_near (half_pos hε), hnear _ (half_pos hε)] with k ⟨h1, h2⟩ h0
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
  · refine Metric.tendsto_nhds.2 fun ε hε => (hnear ε hε).mono fun k hk => ?_
    refine lt_of_le_of_lt ?_ hk
    have := abs_apply_sub_le ((F.scale k : ℝ)⁻¹ • toE (base k).1) q j
    rw [Real.dist_eq]
    change |((base k).1 j : ℝ) / F.scale k - q j| ≤ _
    simpa [div_eq_inv_mul] using this

section Limit

variable {S : ScalingLimit F} (h : Approx F w p q) (hK : S.K = (fun x => x - q) '' polytope D q)
include h hK

omit h in
theorem mem_K_iff (v : E n) : v ∈ S.K ↔ q + v ∈ polytope D q := by
  rw [hK]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · exact fun hv => ⟨_, hv, by simp⟩

/-- **No collapse**: `V = ker A`. -/
theorem mem_V_iff (v : E n) : v ∈ S.V ↔ ∀ r, ∑ j, (D.A r j : ℝ) * v j = 0 := by
  constructor
  · intro hv
    rw [V_eq_W S] at hv
    exact ((mem_W S).1 hv).1
  · intro hv
    obtain ⟨t, ht, hm⟩ := h.exists_smul_mem (v := v) hv
    have h1 := S.V.smul_mem t⁻¹ (S.K_subset_V ((mem_K_iff hK (t • v)).2 hm))
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h1

theorem move_mem_V {g : Fin n → ℤ} (hg : g ∈ D.moves) : toE g ∈ S.V :=
  (h.mem_V_iff hK _).2 (sum_move_eq_zero hg)

/-- A coordinate vanishes on the body only if it is frozen. -/
theorem mem_tight_iff (j : Fin n) : j ∈ tight S ↔ Frozen D j := by
  rw [mem_tight]
  constructor
  · intro hj v hv
    obtain ⟨t, ht, hm⟩ := h.exists_smul_mem hv
    have := hj _ ((mem_K_iff hK (t • v)).2 hm)
    simpa [ht.ne'] using this
  · exact fun hj x hx => hj x ((h.mem_V_iff hK x).1 (S.K_subset_V hx))

/-- **Smooth faces.** A point at which exactly one of the varying coordinates is zero. -/
theorem isSmoothFace (hoff : ∀ j, Tendsto (fun k => offset S k j) atTop (𝓝 (q j))) {x₀ : S.V}
    {i : Fin n} (hi : ¬Frozen D i) (hact : q i + (x₀ : E n) i = 0)
    (hoth : ∀ j, ¬Frozen D j → j ≠ i → 0 < q j + (x₀ : E n) j) :
    Reflection.IsSmoothFace S.body x₀ (coordNormal S i) := by
  have hx : x₀ ∈ S.body := (mem_K_iff hK _).2 ⟨fun j => by
    by_cases hj : Frozen D j
    · have : (x₀ : E n) j = 0 := hj _ ((h.mem_V_iff hK _).1 x₀.2)
      simpa [this] using h.nonneg j
    · by_cases hji : j = i
      · subst hji; exact hact.ge
      · exact (hoth j hj hji).le,
    fun r => by
      rw [rowSum_add, show rowSum D (x₀ : E n) r = 0 from (h.mem_V_iff hK _).1 x₀.2 r, add_zero]⟩
  refine isSmoothFace_coord hx (mt (h.mem_tight_iff hK i).1 hi) ?_ fun j hj hji => ?_
  · rintro ⟨c, hc, hev⟩
    have h1 := (hoff i).add_const ((x₀ : E n) i)
    rw [hact] at h1
    exact absurd (ge_of_tendsto h1 hev) (not_le.2 hc)
  · have h1 := hoth j (mt (h.mem_tight_iff hK j).2 hj) hji
    exact ⟨_, half_pos h1, (((hoff j).add_const ((x₀ : E n) j)).eventually_const_lt
      (half_lt_self h1)).mono fun _ hk => hk.le⟩

/-- **The nondegenerate formula.** There is one matrix `C v = p ∑ ⟪v, g⟫ g` on `V = ker A`, and it is
the matrix of Theorem A for every admissible subsequence. -/
theorem exists_operator : ∃ C : S.V →L[ℝ] S.V, Body.IsPosDef C ∧
    (∀ v : S.V, (C v : E n) = D.prob • ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ • toE g) ∧
    ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (Λ : BoundedLabels (F.subseq φ hφ)),
      IsEffective (S.subseq φ hφ) Λ C := by
  have key (φ : ℕ → ℕ) (hφ : StrictMono φ) (Λ : BoundedLabels (F.subseq φ hφ))
      (C : S.V →L[ℝ] S.V) (hC : IsEffective (S.subseq φ hφ) Λ C) (v : S.V) :
      (C v : E n) = D.prob • ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ • toE g :=
    coe_apply_nondegenerate (S := S.subseq φ hφ) (h.mem_V_iff hK) hC v
  obtain ⟨φ₀, hφ₀, ⟨Λ₀⟩⟩ := Cell.subsequenceExists F
  obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq φ₀ hφ₀) Λ₀
  refine ⟨C, hC.toIsPosDef, key _ _ _ _ hC, fun φ hφ Λ => ?_⟩
  obtain ⟨C', hC', -⟩ := Cell.theoremA (S.subseq φ hφ) Λ
  have e : C = C' := ContinuousLinearMap.ext fun v => Subtype.ext
    ((key _ _ _ _ hC v).trans (key _ _ _ _ hC' v).symm)
  rw [e]
  exact hC'

end Limit

end Approx

end ReflectedFiber.TransferModels
