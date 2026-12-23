import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Matrix.Mul

/-! The parabolic Harnack inequality for finite graphs from two-sided Gaussian bounds.

`lem:transfer` (meshes.tex 175–207) quotes Delmotte's theorem for an infinite product graph. Here
the inequality is proved on the finite graph itself: a solution on a cylinder is written with the
walk killed outside the ball and nonnegative sources near a smaller sphere, and the killed kernels
at the two times are compared. The constant depends only on the constants of `Space`. -/
noncomputable section
namespace ReflectedFiber.SquareMesh.Harnack
open Finset Matrix

/-- A finite graph with a transition matrix, a volume function and two-sided heat bounds. -/
structure Space (c C : ℝ) (D : ℕ) (X : Type*) [Fintype X] [DecidableEq X] where
  G : SimpleGraph X
  conn : G.Connected
  P : Matrix X X ℝ
  v : ℝ → ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1
  local_ : ∀ x y, 1 < G.dist x y → P x y = 0
  edge : ∀ x y, G.dist x y ≤ 1 → c ≤ P x y
  v_pos : ∀ r, 1 ≤ r → 0 < v r
  v_mono : ∀ r s, 1 ≤ r → r ≤ s → v r ≤ v s
  v_grow : ∀ a r, 1 ≤ a → 1 ≤ r → v (a*r) ≤ a^D * v r
  ball : ∀ x r, 1 ≤ r → c * v r ≤ ((univ.filter fun y => (G.dist x y : ℝ) ≤ r).card : ℝ)
  far : ∀ (t : ℕ) x y, t < G.dist x y → (P^t) x y = 0
  lower : ∀ (t : ℕ) x y, 1 ≤ t → G.dist x y ≤ t →
    c * Real.exp (-C * (G.dist x y : ℝ)^2 / t) ≤ v √t * (P^t) x y
  upper : ∀ (t : ℕ) x y, 1 ≤ t → G.dist x y ≤ t →
    v √t * (P^t) x y ≤ C * Real.exp (-c * (G.dist x y : ℝ)^2 / t)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The walk killed outside `B`. -/
def killed (P : Matrix X X ℝ) (B : Finset X) : Matrix X X ℝ :=
  fun x y => if x ∈ B ∧ y ∈ B then P x y else 0

omit [Fintype X] in
theorem killed_nonneg {P : Matrix X X ℝ} (h : ∀ x y, 0 ≤ P x y) (B : Finset X) (x y) :
    0 ≤ killed P B x y := by unfold killed; split_ifs <;> simp [h]

theorem pow_nonneg' {P : Matrix X X ℝ} (h : ∀ x y, 0 ≤ P x y) (t : ℕ) (x y) : 0 ≤ (P^t) x y := by
  induction t generalizing y with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih => rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun z _ => mul_nonneg (ih z) (h z y)

theorem killed_pow_le {P : Matrix X X ℝ} (h : ∀ x y, 0 ≤ P x y) (B : Finset X) (t : ℕ) (x y) :
    (killed P B ^ t) x y ≤ (P^t) x y := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_le_sum fun z _ => mul_le_mul (ih z) ?_ (killed_nonneg h B z y) (pow_nonneg' h t x z)
    unfold killed; split_ifs
    · exact le_rfl
    · exact h z y

/-- Killing loses at most the largest value from outside the set at earlier times. -/
theorem pow_le_killed {P : Matrix X X ℝ} (h : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y = 1)
    (B : Finset X) (y : X) {M : ℝ} (hM : 0 ≤ M) (t : ℕ)
    (hout : ∀ i ≤ t, ∀ z ∉ B, (P^i) z y ≤ M) {x : X} (hx : x ∈ B) :
    (P^t) x y ≤ (killed P B ^ t) x y + M := by
  induction t generalizing x with
  | zero => simpa using hM
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ z, P x z * (P^t) z y
        ≤ ∑ z, (killed P B x z * (killed P B ^ t) z y + P x z * M) := by
          refine sum_le_sum fun z _ => ?_
          by_cases hz : z ∈ B
          · have h1 := ih (fun i hi => hout i (by omega)) hz
            rw [show killed P B x z = P x z from ite_eq_left ⟨hx,hz⟩, ← mul_add]
            exact mul_le_mul_of_nonneg_left h1 (h x z)
          · rw [show killed P B x z = 0 from ite_eq_right fun a => hz a.2, zero_mul, zero_add]
            exact mul_le_mul_of_nonneg_left (hout t (by omega) z hz) (h x z)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hs, one_mul]

private theorem pow_exp_le (D : ℕ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    x^D * Real.exp (-(b*x)) ≤ D.factorial / b^D := by
  have h := Real.pow_div_factorial_le_exp (b*x) (by positivity) D
  have hf : (0:ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

section Bounds
variable {c C : ℝ} {D : ℕ}

/-- On-ball upper bound at times of order `r²`, or at all times for distant points. -/
theorem upper_ball (hc : 0 < c) (hC : 0 < C) (D : ℕ) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) :
    ∃ U : ℝ, 0 < U ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Space c C D X) (r : ℝ), 1 ≤ r →
      ∀ (i : ℕ) (x y : X), κ*r ≤ S.G.dist x y ∨ θ*r^2 ≤ i → S.v r * (S.P^i) x y ≤ U := by
  refine ⟨C * (1 + D.factorial/(c*κ^2)^D + (1/θ)^D), by positivity, ?_⟩
  intro X _ _ S r hr i x y hxy
  have hr0 : 0 < r := by linarith
  have hU1 : 0 ≤ (D.factorial : ℝ)/(c*κ^2)^D := by positivity
  have hU2 : 0 ≤ (1/θ)^D := by positivity
  have hP := pow_nonneg' S.nonneg i x y
  rcases lt_or_ge i (S.G.dist x y) with hi | hi
  · rw [S.far i x y hi, mul_zero]; positivity
  have hi1 : 1 ≤ i := by
    rcases hxy with h | h
    · have : (0:ℝ) < S.G.dist x y := lt_of_lt_of_le (by positivity) h
      have : 0 < S.G.dist x y := by exact_mod_cast this
      omega
    · have : (0:ℝ) < i := lt_of_lt_of_le (by positivity) h
      exact_mod_cast this
  have hi0 : (0:ℝ) < i := by exact_mod_cast hi1
  have hs1 : 1 ≤ √(i:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hi1
  have hs0 : 0 < √(i:ℝ) := by linarith
  have up := S.upper i x y hi1 hi
  have hexp : Real.exp (-c * (S.G.dist x y : ℝ)^2 / i) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_div]; exact neg_nonpos.2 (by positivity)
  rcases le_total r √i with h | h
  · calc _ ≤ S.v √i * (S.P^i) x y := mul_le_mul_of_nonneg_right (S.v_mono _ _ hr h) hP
      _ ≤ C * 1 := up.trans (by gcongr)
      _ ≤ _ := by gcongr; linarith
  · set a := r/√i with ha
    have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ hs0]; linarith
    have ha2 : a^2 = r^2/i := by rw [ha, div_pow, Real.sq_sqrt hi0.le]
    have hv : S.v r ≤ a^D * S.v √i := by
      have := S.v_grow a √i ha1 hs1
      rwa [ha, div_mul_cancel₀ _ hs0.ne'] at this
    have haD : a^D ≤ (a^2)^D := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have h1 : S.v r * (S.P^i) x y ≤ a^D * (C * Real.exp (-c * (S.G.dist x y : ℝ)^2 / i)) := by
      calc _ ≤ a^D * S.v √i * (S.P^i) x y := mul_le_mul_of_nonneg_right hv hP
        _ = a^D * (S.v √i * (S.P^i) x y) := by ring
        _ ≤ _ := by gcongr
    refine h1.trans ?_
    rcases hxy with hfar | htime
    · have h2 : Real.exp (-c * (S.G.dist x y : ℝ)^2 / i) ≤ Real.exp (-(c*κ^2*a^2)) := by
        apply Real.exp_le_exp.2
        rw [ha2, neg_mul, neg_div, neg_le_neg_iff, ← mul_div_assoc,
          div_le_div_iff_of_pos_right hi0]
        have : (κ*r)^2 ≤ (S.G.dist x y : ℝ)^2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left this hc.le]
      calc _ ≤ (a^2)^D * (C * Real.exp (-(c*κ^2*a^2))) := by gcongr
        _ = C * ((a^2)^D * Real.exp (-(c*κ^2*a^2))) := by ring
        _ ≤ C * (D.factorial/(c*κ^2)^D) := by
            gcongr; exact pow_exp_le D (by positivity) (by positivity)
        _ ≤ _ := by gcongr; linarith
    · have h2 : a^2 ≤ 1/θ := by
        rw [ha2, div_le_div_iff₀ hi0 hθ]; linarith
      calc _ ≤ (1/θ)^D * (C * 1) := by
            exact mul_le_mul (haD.trans (pow_le_pow_left₀ (by positivity) h2 _)) (by gcongr)
              (by positivity) (by positivity)
        _ = C * (1/θ)^D := by ring
        _ ≤ _ := by gcongr; linarith

/-- Near the diagonal, killing far away keeps a fixed proportion. -/
theorem near (hc : 0 < c) (hC : 0 < C) (D : ℕ) : ∃ δ c₁ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c₁ ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Space c C D X) (B : Finset X) (x y : X)
      (t : ℕ) (ρ : ℝ), x ∈ B → 1 ≤ t → 0 < ρ → (∀ z ∉ B, ρ ≤ S.G.dist z y) → √t ≤ δ*ρ →
      (S.G.dist x y : ℝ) ≤ √t → c₁ ≤ S.v √t * (killed S.P B ^ t) x y := by
  let ε := c * Real.exp (-C) / 2
  have hε : 0 < ε := by positivity
  let K : ℝ := C * ((D+1).factorial / c^(D+1))
  have hK : 0 < K := by positivity
  let δ := min 1 (ε/K)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, ε, hδ, hδ1, hε, ?_⟩
  intro X _ _ S B x y t ρ hx ht hρ hout hts hxy
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have ht1 : 1 ≤ √(t:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast ht
  have hvt := S.v_pos _ ht1
  have hd : S.G.dist x y ≤ t := by
    have : √(t:ℝ) ≤ t := by nlinarith [Real.sq_sqrt ht0.le]
    exact_mod_cast hxy.trans this
  have low := S.lower t x y ht hd
  have low' : c * Real.exp (-C) ≤ S.v √t * (S.P^t) x y := by
    refine le_trans ?_ low
    gcongr
    rw [le_div_iff₀ ht0]
    have : (S.G.dist x y : ℝ)^2 ≤ t := by
      rw [← Real.sq_sqrt ht0.le]; gcongr
    nlinarith
  have hsmall : ∀ i ≤ t, ∀ z ∉ B, (S.P^i) z y ≤ ε/S.v √t := by
    intro i hi z hz
    rw [le_div_iff₀ hvt, mul_comm]
    have hdz := hout z hz
    rcases lt_or_ge i (S.G.dist z y) with h | h
    · rw [S.far i z y h, mul_zero]; exact hε.le
    have hi1 : 1 ≤ i := by
      have : (0:ℝ) < S.G.dist z y := by linarith
      have : 0 < S.G.dist z y := by exact_mod_cast this
      omega
    have hi0 : (0:ℝ) < i := by exact_mod_cast hi1
    have hs1 : 1 ≤ √(i:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hi1
    have hs0 : 0 < √(i:ℝ) := by linarith
    set a := √(t:ℝ)/√i with ha
    have ha1 : 1 ≤ a := by
      rw [ha, le_div_iff₀ hs0, one_mul]; exact Real.sqrt_le_sqrt (by exact_mod_cast hi)
    have ha2 : a^2 = t/i := by rw [ha, div_pow, Real.sq_sqrt hi0.le, Real.sq_sqrt ht0.le]
    have hv : S.v √t ≤ a^D * S.v √i := by
      have := S.v_grow a √i ha1 hs1
      rwa [ha, div_mul_cancel₀ _ hs0.ne'] at this
    have haD : a^D ≤ (a^2)^(D+1) := by
      calc a^D ≤ a^(2*(D+1)) := pow_le_pow_right₀ ha1 (by omega)
        _ = _ := pow_mul _ _ _
    have hexp : Real.exp (-c * (S.G.dist z y : ℝ)^2 / i) ≤ Real.exp (-(c/δ^2*a^2)) := by
      apply Real.exp_le_exp.2
      rw [ha2, neg_mul, neg_div, neg_le_neg_iff]
      have h1 : (t:ℝ) ≤ δ^2 * (S.G.dist z y : ℝ)^2 := by
        rw [← mul_pow, ← Real.sq_sqrt ht0.le]
        gcongr
        exact hts.trans (by gcongr)
      calc c/δ^2*(t/i) ≤ c/δ^2*(δ^2*(S.G.dist z y : ℝ)^2/i) := by gcongr
        _ = _ := by field_simp
    calc S.v √t * (S.P^i) z y ≤ a^D * S.v √i * (S.P^i) z y :=
          mul_le_mul_of_nonneg_right hv (pow_nonneg' S.nonneg i z y)
      _ = a^D * (S.v √i * (S.P^i) z y) := by ring
      _ ≤ (a^2)^(D+1) * (C * Real.exp (-(c/δ^2*a^2))) := by
          refine mul_le_mul haD ((S.upper i z y hi1 h).trans (by gcongr))
            (mul_nonneg (S.v_pos _ hs1).le (pow_nonneg' S.nonneg i z y)) (by positivity)
      _ = C * ((a^2)^(D+1) * Real.exp (-(c/δ^2*a^2))) := by ring
      _ ≤ C * ((D+1).factorial/(c/δ^2)^(D+1)) := by
          gcongr; exact pow_exp_le (D+1) (by positivity) (by positivity)
      _ = K * (δ^2)^(D+1) := by dsimp only [K]; rw [div_pow]; field_simp
      _ ≤ K * δ := by
          gcongr
          rw [← pow_mul]
          calc δ^(2*(D+1)) ≤ δ^1 := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
            _ = δ := pow_one _
      _ ≤ K * (ε/K) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  have h := pow_le_killed S.nonneg S.row_sum B y (by positivity) t hsmall hx
  have h2 := mul_le_mul_of_nonneg_left h hvt.le
  rw [mul_add, mul_div_cancel₀ _ hvt.ne'] at h2
  have : c * Real.exp (-C) = 2*ε := by dsimp only [ε]; ring
  linarith

end Bounds

/-! ### Paths -/

omit [Fintype X] [DecidableEq X] in
/-- A geodesic, as a function that stops at its end. -/
theorem geodesic {G : SimpleGraph X} (hG : G.Connected) (x y : X) : ∃ g : ℕ → X, g 0 = x ∧
    (∀ i, G.dist x y ≤ i → g i = y) ∧ (∀ i, G.dist (g i) (g (i+1)) ≤ 1) ∧
    ∀ i, G.dist x (g i) + G.dist (g i) y ≤ G.dist x y := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
  refine ⟨p.getVert, p.getVert_zero, fun i hi => p.getVert_of_length_le (by omega), fun i => ?_,
    fun i => ?_⟩
  · rcases lt_or_ge i p.length with h | h
    · exact (SimpleGraph.dist_eq_one_iff_adj.2 (p.adj_getVert_succ h)).le
    · rw [p.getVert_of_length_le h, p.getVert_of_length_le (by omega), SimpleGraph.dist_self]
      omega
  · have h1 := SimpleGraph.dist_le (p.take i)
    have h2 := SimpleGraph.dist_le (p.drop i)
    have h3 : (p.take i).length + (p.drop i).length = p.length := by
      rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]; omega
    omega

/-- Two points of a ball are joined through its centre. -/
theorem through {G : SimpleGraph X} (hG : G.Connected) (o x y : X) : ∃ (g : ℕ → X) (l : ℕ),
    g 0 = x ∧ g l = y ∧ l = G.dist o x + G.dist o y ∧ (∀ i, G.dist (g i) (g (i+1)) ≤ 1) ∧
    ∀ i, G.dist o (g i) ≤ max (G.dist o x) (G.dist o y) := by
  obtain ⟨g,g0,g1,g2,g3⟩ := geodesic hG x o
  obtain ⟨h,h0,h1,h2,h3⟩ := geodesic hG o y
  rw [SimpleGraph.dist_comm] at g1 g3
  refine ⟨fun i => if i ≤ G.dist o x then g i else h (i - G.dist o x),
    G.dist o x + G.dist o y, by simp [g0], ?_, rfl, fun i => ?_, fun i => ?_⟩
  · by_cases hy : G.dist o y = 0
    · have : o = y := hG.dist_eq_zero_iff.1 hy
      simp only [hy, add_zero, le_refl, ite_true]
      rw [g1 _ le_rfl, this]
    · dsimp only
      rw [ite_eq_right (by omega)]
      exact h1 _ (by omega)
  · dsimp only
    rcases lt_trichotomy i (G.dist o x) with hi | hi | hi
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact g2 i
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), g1 i (by omega), ← h0,
        show i+1-G.dist (h 0) x = 0+1 by rw [h0]; omega]
      exact h2 0
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show i+1-G.dist o x = (i-G.dist o x)+1 by omega]
      exact h2 _
  · dsimp only
    split_ifs with hi
    · have := g3 i
      rw [SimpleGraph.dist_comm (u := g i)] at this
      exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (by have := h3 (i-G.dist o x); omega)

/-- Composition of near-diagonal bounds along a path. -/
theorem chain (G : SimpleGraph X) (hG : G.Connected) (Q : Matrix X X ℝ) (hQ : ∀ x y, 0 ≤ Q x y)
    (Good : X → Prop) (o : X) (a : ℝ) (s τ : ℕ) {b V : ℝ} (hb : 0 < b) (hV : 0 < V)
    (hgood : ∀ q z, (G.dist o q : ℝ) ≤ a → G.dist q z ≤ s → Good z)
    (hball : ∀ q, b * V ≤ ((univ.filter fun z => G.dist q z ≤ s).card : ℝ)) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hnear : ∀ z w (t : ℕ), Good z → Good w → G.dist z w ≤ 3*s → τ ≤ t → t ≤ 2*τ →
      c₂/V ≤ (Q^t) z w) (j : ℕ) :
    ∀ (g : ℕ → X) (l : ℕ), (∀ i, G.dist (g i) (g (i+1)) ≤ 1) → (∀ i, (G.dist o (g i) : ℝ) ≤ a) →
      l ≤ (j+1)*s → ∀ z w, G.dist (g 0) z ≤ s → G.dist (g l) w ≤ s → ∀ m, (j+1)*τ ≤ m →
      m ≤ 2*((j+1)*τ) → c₂*(b*c₂)^j/V ≤ (Q^m) z w := by
  have step (g : ℕ → X) (hg : ∀ i, G.dist (g i) (g (i+1)) ≤ 1) (i : ℕ) : G.dist (g 0) (g i) ≤ i := by
    induction i with
    | zero => simp
    | succ i ih => exact hG.dist_triangle.trans (Nat.add_le_add ih (hg i))
  induction j with
  | zero =>
    intro g l hg ha hl z w hz hw m h1 h2
    rw [pow_zero, mul_one]
    refine hnear z w m (hgood _ _ (ha 0) hz) (hgood _ _ (ha l) hw) ?_ (by omega) (by omega)
    have t1 := hG.dist_triangle (u := z) (v := g 0) (w := w)
    have t2 := hG.dist_triangle (u := g 0) (v := g l) (w := w)
    have t3 := step g hg l
    rw [SimpleGraph.dist_comm (u := z) (v := g 0)] at t1
    omega
  | succ j ih =>
    intro g l hg ha hl z w hz hw m h1 h2
    have e1 : (j+1+1)*τ = (j+1)*τ + τ := by ring
    have e2 : (j+1+1)*s = (j+1)*s + s := by ring
    rw [e1] at h1 h2
    rw [e2] at hl
    obtain ⟨m₁,m₂,rfl,a1,a2,a3,a4⟩ : ∃ m₁ m₂, m = m₁+m₂ ∧ τ ≤ m₁ ∧ m₁ ≤ 2*τ ∧ (j+1)*τ ≤ m₂ ∧
        m₂ ≤ 2*((j+1)*τ) := by
      generalize (j+1)*τ = T at *
      rcases le_total (m-τ) (2*T) with h | h
      · exact ⟨τ, m-τ, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨m-2*T, 2*T, by omega, by omega, by omega, by omega, by omega⟩
    let i₀ := min s l
    have hi₀ : i₀ ≤ s := min_le_left _ _
    have hi₁ : i₀ ≤ l := min_le_right _ _
    have hi₂ : l - i₀ ≤ (j+1)*s := by dsimp only [i₀]; omega
    rw [pow_add Q, Matrix.mul_apply]
    have hterm (y) (hy : y ∈ univ.filter fun y => G.dist (g i₀) y ≤ s) :
        c₂/V * (c₂*(b*c₂)^j/V) ≤ (Q^m₁) z y * (Q^m₂) y w := by
      have hy' := (mem_filter.1 hy).2
      refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg' hQ _ _ _)
      · refine hnear z y m₁ (hgood _ _ (ha 0) hz) (hgood _ _ (ha i₀) hy') ?_ a1 a2
        have t1 := hG.dist_triangle (u := z) (v := g 0) (w := y)
        have t2 := hG.dist_triangle (u := g 0) (v := g i₀) (w := y)
        have t3 := step g hg i₀
        rw [SimpleGraph.dist_comm (u := z) (v := g 0)] at t1
        omega
      · refine ih (fun i => g (i₀+i)) (l-i₀) (fun i => hg _) (fun i => ha _) hi₂ y w (by simpa using hy')
          ?_ m₂ a3 a4
        rwa [show i₀+(l-i₀) = l by omega]
    calc c₂*(b*c₂)^(j+1)/V = b*V * (c₂/V * (c₂*(b*c₂)^j/V)) := by rw [pow_succ]; field_simp
      _ ≤ ((univ.filter fun y => G.dist (g i₀) y ≤ s).card : ℝ) * (c₂/V * (c₂*(b*c₂)^j/V)) :=
          mul_le_mul_of_nonneg_right (hball _) (by positivity)
      _ = ∑ y ∈ univ.filter fun y => G.dist (g i₀) y ≤ s, c₂/V * (c₂*(b*c₂)^j/V) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.filter fun y => G.dist (g i₀) y ≤ s, (Q^m₁) z y * (Q^m₂) y w :=
          sum_le_sum hterm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun y =>
          mul_nonneg (pow_nonneg' hQ _ _ _) (pow_nonneg' hQ _ _ _)

section Main
variable {c C : ℝ} {D : ℕ}

theorem Space.c_le_one (S : Space c C D X) (x : X) : c ≤ 1 :=
  (S.edge x x (by simp)).trans ((single_le_sum (fun y _ => S.nonneg x y) (mem_univ x)).trans
    (S.row_sum x).le)

set_option maxHeartbeats 1000000 in
/-- On-ball lower bound for the killed walk at times of order `r²`. -/
theorem lower_ball (hc : 0 < c) (hC : 0 < C) (D : ℕ) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) :
    ∃ c₃ R₀ : ℝ, 0 < c₃ ∧ 1 ≤ R₀ ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Space c C D X)
      (o : X) (r : ℝ), R₀ ≤ r → ∀ (m : ℕ) (x y : X), θ*r^2 ≤ m → m ≤ Θ*r^2 →
      (S.G.dist o x : ℝ) ≤ 3/4*r → (S.G.dist o y : ℝ) ≤ 3/4*r →
      c₃ ≤ S.v r * (killed S.P (univ.filter fun z => (S.G.dist o z : ℝ) ≤ r) ^ m) x y := by
  obtain ⟨δ₀,c₁,hδ₀,hδ₀1,hc₁,hN⟩ := near hc hC D
  let δ := min (δ₀*(3/80)) (min (θ/27) (1/16))
  have hδ : 0 < δ := by positivity
  have hδa : δ ≤ δ₀*(3/80) := min_le_left _ _
  have hδb : δ ≤ θ/27 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  let c₂ := c₁/5^D
  have hc₂ : 0 < c₂ := by positivity
  let J := ⌈4*Θ/(9*δ^2)⌉₊
  let κ := min 1 (c*c₂)
  have hκ : 0 < κ := by positivity
  refine ⟨c₂*κ^J, 1/δ, by positivity, by rw [le_div_iff₀ hδ]; linarith, ?_⟩
  intro X _ _ S o r hr m x y hm1 hm2 hx hy
  have hr1 : 1 ≤ δ*r := by rwa [div_le_iff₀' hδ] at hr
  have hr0 : 0 < r := by by_contra h; push Not at h; nlinarith
  let s := ⌊δ*r⌋₊
  have hs1 : 1 ≤ s := Nat.le_floor (by exact_mod_cast hr1)
  have hs1' : (1:ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (0:ℝ) < s := by linarith
  have hsu : (s:ℝ) ≤ δ*r := Nat.floor_le (by positivity)
  have hsl : δ*r/2 ≤ s := by have := Nat.lt_floor_add_one (δ*r); change δ*r < (s:ℝ)+1 at this; linarith
  have hsr : (s:ℝ) ≤ r/16 := hsu.trans (by nlinarith)
  let τ := 9*s^2
  have hτ1 : 1 ≤ τ := by dsimp only [τ]; nlinarith
  have hτ' : (τ:ℝ) = 9*s^2 := by dsimp only [τ]; push_cast; rfl
  have hτ0 : (0:ℝ) < τ := by exact_mod_cast hτ1
  set B := univ.filter fun z => (S.G.dist o z : ℝ) ≤ r with hB
  have memB (z : X) : z ∈ B ↔ (S.G.dist o z : ℝ) ≤ r := by simp [hB]
  let Good (z : X) : Prop := (S.G.dist o z : ℝ) ≤ 3/4*r + s
  have tri (u v w : X) : (S.G.dist u w : ℝ) ≤ S.G.dist u v + S.G.dist v w := by
    exact_mod_cast S.conn.dist_triangle
  have hvs := S.v_pos s hs1'
  have hnear (z w : X) (t : ℕ) (hz : Good z) (hw : Good w) (hzw : S.G.dist z w ≤ 3*s)
      (h1 : τ ≤ t) (h2 : t ≤ 2*τ) : c₂/S.v s ≤ (killed S.P B ^ t) z w := by
    have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have h1' : (τ:ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t:ℝ) ≤ 2*τ := by exact_mod_cast h2
    have hzw' : (S.G.dist z w : ℝ) ≤ 3*s := by exact_mod_cast hzw
    have e1 : (3*s:ℝ) ≤ √t := by
      apply Real.le_sqrt_of_sq_le; rw [hτ'] at h1'; linarith [mul_pow (3:ℝ) s 2]
    have e2 : √(t:ℝ) ≤ 5*s := by
      rw [Real.sqrt_le_left (by positivity)]; rw [hτ'] at h2'; nlinarith
    have hzz : (S.G.dist o z : ℝ) ≤ 3/4*r+s := hz
    have hww : (S.G.dist o w : ℝ) ≤ 3/4*r+s := hw
    have h := hN X S B z w t (3/16*r) ((memB z).2 (by linarith)) (by omega) (by positivity)
      (fun q hq => by
        have hq' := lt_of_not_ge fun h => hq ((memB q).2 h)
        have := tri o w q
        rw [SimpleGraph.dist_comm (u := w)] at this
        linarith) (by nlinarith) (by linarith)
    have hv : S.v √t ≤ 5^D * S.v s :=
      (S.v_mono _ _ (by linarith) e2).trans (S.v_grow 5 s (by norm_num) hs1')
    have hp := pow_nonneg' (killed_nonneg S.nonneg B) t z w
    have h3 := h.trans (mul_le_mul_of_nonneg_right hv hp)
    rw [div_le_iff₀ hvs, div_le_iff₀ (by positivity)]
    linarith
  -- the number of steps
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  let j₁ := ⌈(m:ℝ)/(2*τ)⌉₊
  have hj1 : (m:ℝ) ≤ 2*(j₁*τ) := by
    have := Nat.le_ceil ((m:ℝ)/(2*τ)); rw [div_le_iff₀ (by positivity)] at this
    change _ ≤ (j₁:ℝ)*_ at this; linarith
  have hjpos : 0 < j₁ := Nat.ceil_pos.2 (by positivity)
  have hssq : (s:ℝ)^2 ≤ δ^2*r^2 := by rw [← mul_pow]; gcongr
  have h18 : 2*(τ:ℝ) ≤ m := by
    have h1 : 18*δ^2 ≤ θ := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
    rw [hτ']; nlinarith
  have hj2 : (j₁:ℝ)*τ ≤ m := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)/(2*τ) by positivity)
    change (j₁:ℝ) < _ at this
    have h3 := mul_lt_mul_of_pos_right this hτ0
    have h4 : ((m:ℝ)/(2*τ)+1)*τ = m/2+τ := by field_simp
    linarith
  have hjJ : j₁ - 1 ≤ J := by
    have h1 : (j₁:ℝ) ≤ 4*Θ/(9*δ^2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (δ*r/2)^2 ≤ (s:ℝ)^2 := by gcongr
      have h3 : (j₁:ℝ)*(9*(δ*r/2)^2) ≤ Θ*r^2 := by
        refine le_trans ?_ (hj2.trans hm2)
        rw [hτ']; gcongr
      have h4 : ((j₁:ℝ)*(9*δ^2)-4*Θ)*r^2 ≤ 0 := by nlinarith
      have := nonpos_of_mul_nonpos_left h4 (by positivity)
      linarith
    have : j₁ ≤ J := by exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  obtain ⟨g,l,g0,gl,hl,g1,g2⟩ := through S.conn o x y
  have hsj : (l:ℝ) ≤ j₁*s := by
    have h1 : (l:ℝ) ≤ 3/2*r := by rw [hl]; push_cast; linarith
    have h2 : θ*r^2 ≤ 2*(j₁*(9*s^2)) := by rw [← hτ']; exact hm1.trans hj1
    have h3 : 27*(δ*r)*r ≤ θ*r^2 := by nlinarith [mul_le_mul_of_nonneg_right hδb (sq_nonneg r)]
    have h4 : 27*(s:ℝ)*r ≤ 18*(j₁*s)*s := by nlinarith
    have h5 : 27*r ≤ 18*(j₁*s) := le_of_mul_le_mul_right (by linarith) hs0
    linarith
  have hsj' : l ≤ (j₁-1+1)*s := by rw [Nat.sub_add_cancel hjpos]; exact_mod_cast hsj
  have hch := chain S.G S.conn (killed S.P B) (killed_nonneg S.nonneg B) Good o (3/4*r) s τ hc hvs
    (fun q z hq hz => by
      have := tri o q z
      have hz' : (S.G.dist q z : ℝ) ≤ s := by exact_mod_cast hz
      change (_:ℝ) ≤ _; linarith)
    (fun q => by simpa using S.ball q s hs1') hc₂ hnear (j₁-1) g l g1
    (fun i => by
      have := g2 i
      have h : (S.G.dist o (g i) : ℝ) ≤ max (S.G.dist o x : ℝ) (S.G.dist o y) := by exact_mod_cast this
      exact h.trans (max_le hx hy)) hsj' x y (by rw [g0]; simp) (by rw [gl]; simp) m
    (by rw [Nat.sub_add_cancel hjpos]; exact_mod_cast hj2)
    (by rw [Nat.sub_add_cancel hjpos]; exact_mod_cast hj1)
  have hvr : S.v s ≤ S.v r := S.v_mono _ _ hs1' (by linarith)
  have hp := pow_nonneg' (killed_nonneg S.nonneg B) m x y
  rw [div_le_iff₀ hvs] at hch
  calc c₂*κ^J ≤ c₂*(c*c₂)^(j₁-1) := by
        gcongr
        calc κ^J ≤ κ^(j₁-1) := pow_le_pow_of_le_one hκ.le (min_le_left _ _) hjJ
          _ ≤ _ := by gcongr; exact min_le_right _ _
    _ ≤ _ := hch
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- Duhamel's formula in discrete time. -/
theorem duhamel (Q : Matrix X X ℝ) (w s : ℕ → X → ℝ) (T : ℕ)
    (h : ∀ j < T, ∀ x, w (j+1) x = ∑ y, Q x y * w j y + s (j+1) x) (n : ℕ) (hn : n ≤ T) (x : X) :
    w n x = ∑ y, (Q^n) x y * w 0 y + ∑ i ∈ range n, ∑ y, (Q^i) x y * s (n-i) y := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [h n (by omega) x, sum_range_succ']
    have e0 : ∑ y, (Q^0) x y * s (n+1-0) y = s (n+1) x := by simp [Matrix.one_apply]
    have conv (i : ℕ) (f : X → ℝ) : ∑ z, Q x z * ∑ y, (Q^i) z y * f y = ∑ y, (Q^(i+1)) x y * f y := by
      simp only [pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    rw [e0, ← add_assoc]
    congr 1
    simp only [fun z => ih (by omega) z, mul_add, sum_add_distrib, conv]
    congr 1
    simp only [mul_sum (s := range n)]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [conv, show n+1-(i+1) = n-i by omega]

/-- Nonnegative data and sources are compared through the two kernels. -/
theorem compare (Q : Matrix X X ℝ) (hQ : ∀ x y, 0 ≤ Q x y) (w s : ℕ → X → ℝ) (n₁ n₂ : ℕ)
    (hn : n₁ ≤ n₂) (h : ∀ j < n₂, ∀ x, w (j+1) x = ∑ y, Q x y * w j y + s (j+1) x)
    (hw : ∀ y, 0 ≤ w 0 y) (hs : ∀ j, 1 ≤ j → j ≤ n₂ → ∀ y, 0 ≤ s j y) {H : ℝ} (hH : 0 ≤ H) (x₁ x₂ : X)
    (h0 : ∀ y, 0 < w 0 y → (Q^n₁) x₁ y ≤ H * (Q^n₂) x₂ y)
    (h1 : ∀ i < n₁, ∀ y, 0 < s (n₁-i) y → (Q^i) x₁ y ≤ H * (Q^(n₂-n₁+i)) x₂ y) :
    w n₁ x₁ ≤ H * w n₂ x₂ := by
  have term {a b f : ℝ} (hf : 0 ≤ f) (h : 0 < f → a ≤ H*b) : a*f ≤ H*(b*f) := by
    rcases hf.eq_or_lt with e | e
    · simp [← e]
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h e) hf
  rw [duhamel Q w s n₂ h n₁ hn x₁, duhamel Q w s n₂ h n₂ le_rfl x₂, mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_sum]; exact sum_le_sum fun y _ => term (hw y) (h0 y)
  · have e : ∑ i ∈ range n₂, ∑ y, (Q^i) x₂ y * s (n₂-i) y =
        ∑ i ∈ range (n₂-n₁), ∑ y, (Q^i) x₂ y * s (n₂-i) y +
          ∑ i ∈ range n₁, ∑ y, (Q^(n₂-n₁+i)) x₂ y * s (n₁-i) y := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, sum_range_add]
      rw [Nat.sub_add_cancel hn]
      congr 1
      refine sum_congr rfl fun i hi => sum_congr rfl fun y _ => ?_
      rw [show n₂-(n₂-n₁+i) = n₁-i by have := mem_range.1 hi; omega]
    have pos : 0 ≤ ∑ i ∈ range (n₂-n₁), ∑ y, (Q^i) x₂ y * s (n₂-i) y :=
      sum_nonneg fun i hi => sum_nonneg fun y _ => mul_nonneg (pow_nonneg' hQ _ _ _)
        (hs _ (by have := mem_range.1 hi; omega) (by omega) y)
    rw [e, mul_add]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hH pos))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [mul_sum]
    exact sum_le_sum fun y _ => term (hs _ (by omega) (by omega) y) (h1 i hi' y)

/-- A nonnegative solution of the discrete heat equation on the cylinder over the ball of radius
`r` and the integer times up to `T`. The extra spatial layer is needed for one step. -/
structure Solution (S : Space c C D X) (o : X) (r : ℝ) (T : ℝ) (u : ℕ → X → ℝ) : Prop where
  heat : ∀ j : ℕ, ((j+1 : ℕ) : ℝ) ≤ T → ∀ x, (S.G.dist o x : ℝ) ≤ r → u (j+1) x = ∑ y, S.P x y * u j y
  nonneg : ∀ j : ℕ, (j:ℝ) ≤ T → ∀ x, (S.G.dist o x : ℝ) ≤ r+1 → 0 ≤ u j x

/-- Comparison along a path, used for small radii. -/
theorem small (hc : 0 < c) (S : Space c C D X) (o : X) {r T : ℝ} {u : ℕ → X → ℝ}
    (hu : Solution S o r T u) (n₁ N : ℕ) (hN : ((n₁+N : ℕ) : ℝ) ≤ T) (x₁ x₂ : X)
    (h1 : (S.G.dist o x₁ : ℝ) ≤ r/2) (h2 : (S.G.dist o x₂ : ℝ) ≤ r/2) (hd : S.G.dist x₁ x₂ ≤ N) :
    c^N * u n₁ x₁ ≤ u (n₁+N) x₂ := by
  obtain ⟨g,g0,g1,g2,g3⟩ := geodesic S.conn x₁ x₂
  have hball (i : ℕ) : (S.G.dist o (g i) : ℝ) ≤ r := by
    have a := S.conn.dist_triangle (u := o) (v := x₁) (w := g i)
    have b := S.conn.dist_triangle (u := o) (v := x₂) (w := g i)
    have e := S.conn.dist_triangle (u := x₁) (v := o) (w := x₂)
    rw [SimpleGraph.dist_comm (u := x₂) (v := g i)] at b
    rw [SimpleGraph.dist_comm (u := x₁) (v := o)] at e
    have k := g3 i
    have : 2*S.G.dist o (g i) ≤ 2*(S.G.dist o x₁ + S.G.dist o x₂) := by omega
    have : (2*S.G.dist o (g i) : ℝ) ≤ 2*(S.G.dist o x₁ + S.G.dist o x₂) := by exact_mod_cast this
    linarith
  have key (i : ℕ) (hi : i ≤ N) : c^i * u n₁ x₁ ≤ u (n₁+i) (g i) := by
    induction i with
    | zero => simp [g0]
    | succ i ih =>
      have hT : ((n₁+i+1 : ℕ) : ℝ) ≤ T := le_trans (by exact_mod_cast (by omega)) hN
      have hT' : ((n₁+i : ℕ) : ℝ) ≤ T := le_trans (by exact_mod_cast (by omega)) hN
      rw [← add_assoc, hu.heat (n₁+i) hT _ (hball _)]
      have layer (y : X) (hy : S.P (g (i+1)) y ≠ 0) : (S.G.dist o y : ℝ) ≤ r+1 := by
        have a := S.conn.dist_triangle (u := o) (v := g (i+1)) (w := y)
        have b := not_lt.1 fun h => hy (S.local_ _ _ h)
        have : (S.G.dist o y : ℝ) ≤ S.G.dist o (g (i+1)) + 1 := by exact_mod_cast (by omega)
        linarith [hball (i+1)]
      have hterm (y : X) (_ : y ∈ univ) : 0 ≤ S.P (g (i+1)) y * u (n₁+i) y := by
        by_cases hy : S.P (g (i+1)) y = 0
        · simp [hy]
        · exact mul_nonneg (S.nonneg _ _) (hu.nonneg _ hT' _ (layer y hy))
      refine le_trans ?_ (single_le_sum hterm (mem_univ (g i)))
      have h3 := S.edge (g (i+1)) (g i) (by rw [SimpleGraph.dist_comm]; exact g2 i)
      calc c^(i+1)*u n₁ x₁ = c*(c^i*u n₁ x₁) := by ring
        _ ≤ c*u (n₁+i) (g i) := mul_le_mul_of_nonneg_left (ih (by omega)) hc.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hu.nonneg _ hT' _ (by linarith [hball i]))
  have := key N le_rfl
  rwa [g1 N hd] at this

/-- **The parabolic Harnack inequality.** The two time bands are `[θ₁r², θ₂r²]` and `[θ₃r², θ₄r²]`
and the spatial comparison ball has radius `r/2`. The condition on the distance is that of
Delmotte; it holds automatically for large radii. The constant depends only on the constants of the
heat bounds and on the proportions of the cylinder. -/
theorem harnack (hc : 0 < c) (hC : 0 < C) (D : ℕ) {θ₁ θ₂ θ₃ θ₄ : ℝ} (h₁ : 0 < θ₁) (_h₂ : θ₁ ≤ θ₂)
    (h₃ : θ₂ < θ₃) (h₄ : θ₃ ≤ θ₄) :
    ∃ H : ℝ, 0 < H ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Space c C D X) (o : X) (r : ℝ),
      0 < r → ∀ u : ℕ → X → ℝ, Solution S o r (θ₄*r^2) u → ∀ (n₁ n₂ : ℕ) (x₁ x₂ : X),
      θ₁*r^2 ≤ n₁ → n₁ ≤ θ₂*r^2 → θ₃*r^2 ≤ n₂ → n₂ ≤ θ₄*r^2 →
      (S.G.dist o x₁ : ℝ) ≤ r/2 → (S.G.dist o x₂ : ℝ) ≤ r/2 → n₁ + S.G.dist x₁ x₂ ≤ n₂ →
      u n₁ x₁ ≤ H * u n₂ x₂ := by
  have hθ3 : 0 < θ₃ := by linarith
  have hθ4 : 0 < θ₄ := by linarith
  obtain ⟨U,hU,up⟩ := upper_ball hc hC D (θ := θ₁) (κ := 1/8) h₁ (by norm_num)
  obtain ⟨c₃,R₀,hc₃,hR₀,low⟩ := lower_ball hc hC D (θ := θ₃-θ₂) (Θ := θ₄) (by linarith) hθ4
  let R₁ := max R₀ 8
  let N₀ := ⌈θ₄*R₁^2⌉₊
  have hm : 0 < min c 1 := by positivity
  refine ⟨max (U/c₃) ((min c 1)⁻¹^N₀), by positivity, ?_⟩
  intro X _ _ S o r hr u hu n₁ n₂ x₁ x₂ hn1 hn2 hn3 hn4 hx1 hx2 hd
  have hn : n₁ < n₂ := by
    have : (n₁:ℝ) < n₂ := lt_of_le_of_lt hn2 (lt_of_lt_of_le (by nlinarith [sq_pos_of_pos hr]) hn3)
    exact_mod_cast this
  have hu1 : 0 ≤ u n₁ x₁ := hu.nonneg _ ((by exact_mod_cast hn.le : (n₁:ℝ) ≤ n₂).trans hn4) _ (by linarith)
  have hu2 : 0 ≤ u n₂ x₂ := hu.nonneg _ hn4 _ (by linarith)
  rcases lt_or_ge r R₁ with hsm | hlg
  · have h := small hc S o hu n₁ (n₂-n₁) (by rwa [Nat.add_sub_cancel' hn.le]) x₁ x₂ hx1 hx2 (by omega)
    rw [Nat.add_sub_cancel' hn.le] at h
    have hcc : min c 1 = c := min_eq_left (S.c_le_one o)
    have hN : n₂-n₁ ≤ N₀ := by
      have : (n₂:ℝ) ≤ θ₄*R₁^2 := hn4.trans (by gcongr)
      have : n₂ ≤ N₀ := by exact_mod_cast this.trans (Nat.le_ceil _)
      omega
    have h2 : c^N₀ * u n₁ x₁ ≤ u n₂ x₂ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le (S.c_le_one o) hN) hu1).trans h
    calc u n₁ x₁ = (min c 1)⁻¹^N₀ * (c^N₀ * u n₁ x₁) := by
          rw [hcc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
      _ ≤ (min c 1)⁻¹^N₀ * u n₂ x₂ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hR0 : R₀ ≤ r := (le_max_left _ _).trans hlg
    have hr8 : 8 ≤ r := (le_max_right _ _).trans hlg
    have hr1 : 1 ≤ r := by linarith
    set B := univ.filter fun z => (S.G.dist o z : ℝ) ≤ r with hB
    have memB (z : X) : z ∈ B ↔ (S.G.dist o z : ℝ) ≤ r := by simp [hB]
    let A (x : X) : Prop := (S.G.dist o x : ℝ) ≤ 3/4*r
    have hAB (x : X) (h : A x) : (S.G.dist o x : ℝ) ≤ r := by
      have : (S.G.dist o x : ℝ) ≤ 3/4*r := h
      linarith
    have layer (x y : X) (h : S.P x y ≠ 0) : (S.G.dist o y : ℝ) ≤ S.G.dist o x + 1 := by
      have a := S.conn.dist_triangle (u := o) (v := x) (w := y)
      have b := not_lt.1 fun h' => h (S.local_ _ _ h')
      exact_mod_cast (by omega : S.G.dist o y ≤ S.G.dist o x + 1)
    classical
    let w : ℕ → X → ℝ := fun n => Nat.rec (fun x => if A x then u 0 x else 0)
      (fun j wj x => if A x then u (j+1) x else if x ∈ B then ∑ y, S.P x y * wj y else 0) n
    have w0 (x) : w 0 x = if A x then u 0 x else 0 := rfl
    have ws (j x) : w (j+1) x = if A x then u (j+1) x else
      if x ∈ B then ∑ y, S.P x y * w j y else 0 := rfl
    have wA (j x) (h : A x) : w j x = u j x := by cases j <;> simp [w0, ws, h]
    have wB (j x) (h : x ∉ B) : w j x = 0 := by
      have hA : ¬ A x := fun h' => h ((memB x).2 (hAB x h'))
      cases j <;> simp [w0, ws, h, hA]
    have wpos (j : ℕ) (hj : (j:ℝ) ≤ θ₄*r^2) : ∀ x, 0 ≤ w j x := by
      induction j with
      | zero =>
        intro x; rw [w0]; split_ifs with h
        · exact hu.nonneg 0 hj x (by linarith [hAB x h])
        · exact le_rfl
      | succ j ih =>
        intro x
        have := ih (le_trans (by exact_mod_cast j.le_succ) hj)
        rw [ws]; split_ifs with h
        · exact hu.nonneg _ hj x (by linarith [hAB x h])
        · exact sum_nonneg fun y _ => mul_nonneg (S.nonneg x y) (this y)
        · exact le_rfl
    have wle (j : ℕ) (hj : (j:ℝ) ≤ θ₄*r^2) : ∀ x, (S.G.dist o x : ℝ) ≤ r+1 → w j x ≤ u j x := by
      induction j with
      | zero =>
        intro x hx; rw [w0]; split_ifs
        · exact le_rfl
        · exact hu.nonneg 0 hj x hx
      | succ j ih =>
        intro x hx
        have ih := ih (le_trans (by exact_mod_cast j.le_succ) hj)
        rw [ws]; split_ifs with h h'
        · exact le_rfl
        · rw [hu.heat j hj x ((memB x).1 h')]
          refine sum_le_sum fun y _ => ?_
          by_cases hy : S.P x y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (ih y (by linarith [layer x y hy, (memB x).1 h']))
              (S.nonneg x y)
        · exact hu.nonneg _ hj x hx
    let s : ℕ → X → ℝ := fun n x => w n x - ∑ y, killed S.P B x y * w (n-1) y
    have hrec (j) (_ : j < n₂) (x) : w (j+1) x = ∑ y, killed S.P B x y * w j y + s (j+1) x := by
      simp only [s, Nat.add_sub_cancel]; ring
    have skey (j : ℕ) (hj : ((j+1 : ℕ):ℝ) ≤ θ₄*r^2) (x : X) :
        0 ≤ s (j+1) x ∧ (0 < s (j+1) x → A x ∧ 3/4*r-1 < S.G.dist o x) := by
      have hj' : (j:ℝ) ≤ θ₄*r^2 := le_trans (by exact_mod_cast j.le_succ) hj
      have es : s (j+1) x = w (j+1) x - ∑ y, killed S.P B x y * w j y := by
        simp only [s, Nat.add_sub_cancel]
      by_cases hxB : x ∈ B
      · have ek : ∑ y, killed S.P B x y * w j y = ∑ y, S.P x y * w j y := by
          refine sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ B
          · rw [show killed S.P B x y = S.P x y from ite_eq_left ⟨hxB,hy⟩]
          · rw [wB j y hy, mul_zero, mul_zero]
        rw [ek] at es
        by_cases hA : A x
        · have e2 : s (j+1) x = ∑ y, S.P x y * (u j y - w j y) := by
            rw [es, wA (j+1) x hA, hu.heat j hj x (hAB x hA), ← sum_sub_distrib]
            exact sum_congr rfl fun y _ => by ring
          constructor
          · rw [e2]
            refine sum_nonneg fun y _ => ?_
            by_cases hy : S.P x y = 0
            · simp [hy]
            · exact mul_nonneg (S.nonneg x y) (sub_nonneg.2
                (wle j hj' y (by linarith [layer x y hy, hAB x hA])))
          · intro hpos
            refine ⟨hA, ?_⟩
            by_contra hne
            push Not at hne
            rw [e2] at hpos
            refine hpos.ne' (sum_eq_zero fun y _ => ?_)
            by_cases hy : S.P x y = 0
            · simp [hy]
            · have : A y := by change (_:ℝ) ≤ _; linarith [layer x y hy]
              rw [wA j y this, sub_self, mul_zero]
        · have : s (j+1) x = 0 := by
            rw [es, ws, ite_eq_right hA, ite_eq_left hxB, sub_self]
          rw [this]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · have : s (j+1) x = 0 := by
          rw [es, wB (j+1) x hxB, zero_sub, neg_eq_zero]
          refine sum_eq_zero fun y _ => ?_
          rw [show killed S.P B x y = 0 from ite_eq_right fun a => hxB a.1, zero_mul]
        rw [this]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
    have time (j : ℕ) (h : j ≤ n₂) : (j:ℝ) ≤ θ₄*r^2 := le_trans (by exact_mod_cast h) hn4
    have hvr := S.v_pos r hr1
    have hA1 : A x₁ := by change (_:ℝ) ≤ _; linarith
    have hA2 : A x₂ := by change (_:ℝ) ≤ _; linarith
    have ratio (i i' : ℕ) (y : X) (hy : A y) (hi : 1/8*r ≤ S.G.dist x₁ y ∨ θ₁*r^2 ≤ i)
        (hi1 : (θ₃-θ₂)*r^2 ≤ i') (hi2 : i' ≤ θ₄*r^2) :
        (killed S.P B ^ i) x₁ y ≤ U/c₃ * (killed S.P B ^ i') x₂ y := by
      have a := (mul_le_mul_of_nonneg_left (killed_pow_le S.nonneg B i x₁ y) hvr.le).trans
        (up X S r hr1 i x₁ y hi)
      have b := low X S o r hR0 i' x₂ y hi1 hi2 hA2 hy
      have b' : U ≤ U/c₃ * (S.v r * (killed S.P B ^ i') x₂ y) := by
        calc U = U/c₃*c₃ := by field_simp
          _ ≤ _ := by gcongr
      have := a.trans b'
      refine le_of_mul_le_mul_left (this.trans_eq (by ring)) hvr
    have hfin := compare (killed S.P B) (killed_nonneg S.nonneg B) w s n₁ n₂ hn.le hrec
      (wpos 0 (time 0 (Nat.zero_le _)))
      (fun j h1 h2 y => by
        obtain ⟨j,rfl⟩ : ∃ l, j = l+1 := ⟨j-1, by omega⟩
        exact (skey j (time _ h2) y).1) (H := U/c₃) (by positivity) x₁ x₂
      (fun y hy => ratio n₁ n₂ y (by
          by_contra h; rw [w0, ite_eq_right h] at hy; exact lt_irrefl _ hy)
        (Or.inr hn1) (by nlinarith [sq_nonneg r]) hn4)
      (fun i hi y hy => by
        obtain ⟨j,hj⟩ : ∃ l, n₁-i = l+1 := ⟨n₁-i-1, by omega⟩
        rw [hj] at hy
        obtain ⟨hyA,hyd⟩ := (skey j (time _ (by omega)) y).2 hy
        refine ratio i (n₂-n₁+i) y hyA (Or.inl ?_) ?_ (time _ (by omega))
        · have : (S.G.dist o y : ℝ) ≤ S.G.dist o x₁ + S.G.dist x₁ y := by
            exact_mod_cast S.conn.dist_triangle
          linarith
        · push_cast [Nat.cast_sub hn.le]
          have : (0:ℝ) ≤ i := Nat.cast_nonneg i
          linarith)
    rw [wA _ _ hA1, wA _ _ hA2] at hfin
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu2)

end Main

end ReflectedFiber.SquareMesh.Harnack
