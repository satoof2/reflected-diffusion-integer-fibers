import ReflectedFiber.GaussianHeat

/-! A quantitative spatial modulus for the walk on any family of fibers (meshes.tex 225–265).
The paper iterates the parabolic Harnack inequality over nested cylinders. Here the two-sided
Gaussian estimate gives a common part of two laws after `R²` steps, and an induction on the time
gives the Hölder exponent directly. The constants depend only on the matrix and the moves. -/
noncomputable section
namespace ReflectedFiber.SquareMesh.Holder
open Finset Matrix Gaussian
open ReflectedFiber.Contract (ball GaussianBounds)

variable {m n : ℕ} {D : MoveData m n}

/-- Two laws started within distance `R` have a common part of fixed mass after `R²` steps. -/
theorem common_mass (hG : GaussianBounds D) : ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
    ∀ (F : FiberFamily D) (k R : ℕ), 2 ≤ R → ∀ x y : F.State k, (F.graph k).dist x y ≤ R →
      ∃ μ : F.State k → ℝ, (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = η ∧
        (∀ v, μ v ≤ (F.P k ^ R^2) x v) ∧ ∀ v, μ v ≤ (F.P k ^ R^2) y v := by
  obtain ⟨K, hK, hd⟩ := ball_doubling hG
  obtain ⟨c, C, hc, hC, h⟩ := hG
  set q : ℝ := c * Real.exp (-(4 * C)) with hq
  have hqpos : 0 < q := by positivity
  have hKpos : 0 < K := by linarith
  refine ⟨min (1 / 2) (q / K), by positivity, min_le_left _ _, fun F k R hR x y hxy => ?_⟩
  set η := min (1 / 2) (q / K) with hη
  have hηpos : 0 < η := by positivity
  have hηq : η * K ≤ q := (le_div_iff₀ hKpos).1 (min_le_right _ _)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hxy' : ((F.graph k).dist x y : ℝ) ≤ R := by exact_mod_cast hxy
  have hsq : √((R ^ 2 : ℕ) : ℝ) = R := by push_cast; exact Real.sqrt_sq hR0.le
  have tri (u v w : F.State k) : ((F.graph k).dist u w : ℝ) ≤
      (F.graph k).dist u v + (F.graph k).dist v w := by
    exact_mod_cast (F.connected k).dist_triangle
  have dcomm (u v : F.State k) : ((F.graph k).dist u v : ℝ) = (F.graph k).dist v u := by
    rw [SimpleGraph.dist_comm]
  set V : ℝ := ((ball D x (R : ℝ)).card : ℝ) with hV
  have hV0 : 0 < V := by linarith [one_le_card_ball (D := D) x hR0.le]
  have low (u v : F.State k) (huv : ((F.graph k).dist u v : ℝ) ≤ 2 * R) :
      q ≤ (ball D u (R : ℝ)).card * (F.P k ^ R ^ 2) u v := by
    have h0 : ((F.graph k).dist u v : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have h1 := (h F k u v (R ^ 2) (max_le (Nat.one_le_pow _ _ (by omega)) (by exact_mod_cast h0))).1
    rw [hsq] at h1
    refine le_trans ?_ h1
    rw [hq]
    gcongr
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((F.graph k).dist u v : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by gcongr
    nlinarith
  classical
  refine ⟨fun v => if v ∈ ball D x (R : ℝ) then η / V else 0, fun v => by positivity, ?_, ?_, ?_⟩
  · simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hV]
    field_simp
  · intro v
    dsimp only
    split_ifs with hv
    · have h1 := low x v ((mem_ball.1 hv).trans (by linarith))
      rw [div_le_iff₀ hV0, mul_comm]
      nlinarith
    · exact P_pow_nonneg _ x v
  · have hVy : ((ball D y (R : ℝ)).card : ℝ) ≤ K * V := by
      have h1 := hd F k x (R ^ 2) (Nat.one_le_pow _ _ (by omega))
      rw [hsq] at h1
      refine le_trans ?_ h1
      exact Nat.cast_le.2 (card_le_card fun v hv => mem_ball.2 (by
        linarith [tri x y v, mem_ball.1 hv]))
    intro v
    dsimp only
    split_ifs with hv
    · have h1 := low y v (by linarith [tri y x v, dcomm y x, mem_ball.1 hv])
      have h2 := mul_le_mul_of_nonneg_right hVy (P_pow_nonneg (F := F) (R ^ 2) y v)
      rw [div_le_iff₀ hV0]
      have h3 : K * η ≤ K * ((F.P k ^ R ^ 2) y v * V) := by linarith
      exact le_of_mul_le_mul_left h3 hKpos
    · exact P_pow_nonneg _ y v

private theorem rpow_le_linear {r β : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    r^β ≤ 1 + β*r := by
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ r-1 by linarith) h0 h1
  rw [add_sub_cancel] at h
  linarith

/-- Two sub-probability vectors of equal mass and a function with a linear modulus. -/
private theorem coupled {ι : Type*} [Fintype ι] {p q g a b : ι → ℝ} {s M A B : ℝ} (hs : 0 < s)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hps : ∑ v, p v = s) (hqs : ∑ v, q v = s)
    (hg : ∀ v w, g v - g w ≤ M + a v + b w) (hA : ∑ v, p v * a v ≤ A) (hB : ∑ w, q w * b w ≤ B) :
    ∑ v, p v * g v - ∑ w, q w * g w ≤ s*M + A + B := by
  have e : s * (∑ v, p v * g v - ∑ w, q w * g w) = ∑ v, ∑ w, p v * q w * (g v - g w) := by
    have h1 : ∑ v, ∑ w, p v * q w * g v = s * ∑ v, p v * g v := by
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← hqs, sum_mul]
      exact sum_congr rfl fun w _ => by ring
    have h2 : ∑ v, ∑ w, p v * q w * g w = s * ∑ w, q w * g w := by
      rw [← hps, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by ring
    simp only [mul_sub, sum_sub_distrib, h1, h2]
  have e' : ∑ v, ∑ w, p v * q w * (M + a v + b w) =
      s * (s*M + ∑ v, p v * a v + ∑ w, q w * b w) := by
    have h0 (v : ι) : ∑ w, p v * q w * (M + a v + b w) =
        p v * (s*M) + s * (p v * a v) + p v * ∑ w, q w * b w := by
      calc _ = ∑ w, (p v * (q w * M) + p v * a v * q w + p v * (q w * b w)) :=
            sum_congr rfl fun w _ => by ring
        _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
                      ← sum_mul, hqs]; ring
    simp only [h0, sum_add_distrib, ← sum_mul, ← mul_sum, hps]
    ring
  refine le_of_mul_le_mul_left ?_ hs
  rw [e]
  calc _ ≤ ∑ v, ∑ w, p v * q w * (M + a v + b w) :=
        sum_le_sum fun v _ => sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hg v w) (mul_nonneg (hp v) (hq w))
    _ = s * (s*M + ∑ v, p v * a v + ∑ w, q w * b w) := e'
    _ ≤ _ := by gcongr

/-- One block contracts a Hölder modulus, up to a loss proportional to the exponent. -/
theorem block (hG : GaussianBounds D) : ∃ η K : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < K ∧
    ∀ (F : FiberFamily D) (k R : ℕ), 2 ≤ R → ∀ x y : F.State k, (F.graph k).dist x y ≤ R →
      ∀ (g : F.State k → ℝ) (M β : ℝ), 0 ≤ M → 0 ≤ β → β ≤ 1 →
      (∀ v w, g v - g w ≤ M * (max 1 ((F.graph k).dist v w : ℝ) / R)^β) →
      ((F.P k ^ R^2) *ᵥ g) x - ((F.P k ^ R^2) *ᵥ g) y ≤ (1 - η + β*K) * M := by
  obtain ⟨C₀,hmom⟩ := momentBounds hG 1
  obtain ⟨η,hη,hη',hμ⟩ := common_mass hG
  refine ⟨η, 2 + 2*|C₀|, hη, hη', by positivity, fun F k R hR x y hxy g M β hM hβ hβ' hg => ?_⟩
  obtain ⟨μ,h0,hs,hx,hy⟩ := hμ F k R hR x y hxy
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hxy' : ((F.graph k).dist x y : ℝ) ≤ R := by exact_mod_cast hxy
  have hsq : √((R ^ 2 : ℕ) : ℝ) = R := by push_cast; exact Real.sqrt_sq hR0.le
  set dd : F.State k → F.State k → ℝ := fun u v => ((F.graph k).dist u v : ℝ) with hdd
  have mom (u : F.State k) : ∑ v, (F.P k ^ R ^ 2) u v * dd u v ≤ |C₀| * R := by
    have h1 := hmom F k (R ^ 2) u
    simp only [_root_.pow_one, hsq] at h1
    exact h1.trans (by gcongr; exact le_abs_self _)
  have part (u : F.State k) (hu : ∀ v, μ v ≤ (F.P k ^ R^2) u v) :
      ∑ v, ((F.P k ^ R^2) u v - μ v) * (M * β * (dd u v / R)) ≤ M*β*|C₀| := by
    calc _ ≤ ∑ v, M*β/R * ((F.P k ^ R^2) u v * dd u v) := by
          refine sum_le_sum fun v _ => ?_
          have h1 : 0 ≤ M * β * (dd u v / R) := by positivity
          calc _ ≤ (F.P k ^ R^2) u v * (M * β * (dd u v / R)) :=
                mul_le_mul_of_nonneg_right (by linarith [h0 v]) h1
            _ = _ := by ring
      _ ≤ M*β/R * (|C₀| * R) := by rw [← mul_sum]; gcongr; exact mom u
      _ = _ := by field_simp
  have hmod (v w : F.State k) :
      g v - g w ≤ M*(1+2*β) + M*β*(dd x v / R) + M*β*(dd y w / R) := by
    refine (hg v w).trans ?_
    have h1 : max 1 (dd v w) / R ≤ 2 + dd x v / R + dd y w / R := by
      have t1 : dd v w ≤ dd x v + dd x y + dd y w := by
        have a : (F.graph k).dist v w ≤ (F.graph k).dist v x + (F.graph k).dist x w :=
          (F.connected k).dist_triangle
        have b : (F.graph k).dist x w ≤ (F.graph k).dist x y + (F.graph k).dist y w :=
          (F.connected k).dist_triangle
        rw [SimpleGraph.dist_comm (u := v) (v := x)] at a
        simp only [hdd]
        exact_mod_cast (by omega : (F.graph k).dist v w ≤
          (F.graph k).dist x v + (F.graph k).dist x y + (F.graph k).dist y w)
      have p1 : 0 ≤ dd x v := Nat.cast_nonneg _
      have p2 : 0 ≤ dd y w := Nat.cast_nonneg _
      rw [div_le_iff₀ hR0, add_mul, add_mul, div_mul_cancel₀ _ hR0.ne', div_mul_cancel₀ _ hR0.ne']
      refine max_le (by linarith) ?_
      have : dd x y ≤ R := hxy'
      linarith
    have h2 := rpow_le_linear (show 0 ≤ max 1 (dd v w) / R by positivity) hβ hβ'
    calc _ ≤ M * (1 + β * (2 + dd x v / R + dd y w / R)) := by
          gcongr; exact h2.trans (by gcongr)
      _ = _ := by ring
  have hc := coupled (show 0 < 1-η by linarith) (fun v => sub_nonneg.2 (hx v))
    (fun v => sub_nonneg.2 (hy v)) (by rw [sum_sub_distrib, sum_P_pow, hs])
    (by rw [sum_sub_distrib, sum_P_pow, hs]) hmod (part x hx) (part y hy)
  have e : ((F.P k ^ R^2) *ᵥ g) x - ((F.P k ^ R^2) *ᵥ g) y =
      ∑ v, ((F.P k ^ R^2) x v - μ v) * g v - ∑ v, ((F.P k ^ R^2) y v - μ v) * g v := by
    simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib]
    ring
  rw [e]
  refine hc.trans ?_
  nlinarith [mul_nonneg (mul_nonneg hM hβ) hη.le]

/-- Hölder continuity of the law in the starting point, uniformly over all fibers, starts and
positive times. -/
theorem law (hG : GaussianBounds D) : ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ (F : FiberFamily D) (k t : ℕ), 1 ≤ t → ∀ x y : F.State k,
      ∑ v, |(F.P k ^ t) x v - (F.P k ^ t) y v| ≤
        A * (max 1 ((F.graph k).dist x y : ℝ) / √t)^β := by
  obtain ⟨η,K,hη,hη',hK,hB⟩ := block hG
  let β := η/(3*K+2)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hβK : β*(3*K+2) = η := div_mul_cancel₀ _ (by positivity)
  have key : ∀ (F : FiberFamily D) (k t : ℕ), 1 ≤ t → ∀ (x y : F.State k) (f : F.State k → ℝ),
      (∀ v, |f v| ≤ 1) → ((F.P k ^ t) *ᵥ f) x - ((F.P k ^ t) *ᵥ f) y ≤
        6 * (max 1 ((F.graph k).dist x y : ℝ) / √t)^β := by
    intro F k t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht x y f hf
      set p := max 1 ((F.graph k).dist x y) with hp
      have hpc : max 1 ((F.graph k).dist x y : ℝ) = (p : ℝ) := by rw [hp]; push_cast; rfl
      have hp1 : 1 ≤ p := le_max_left _ _
      have hp1' : (1:ℝ) ≤ p := by exact_mod_cast hp1
      have ht0 : (0:ℝ) < t := by exact_mod_cast ht
      have hst : 0 < √(t:ℝ) := Real.sqrt_pos.2 ht0
      rw [hpc]
      by_cases hc : t < 2*(2*p)^2
      · have h1 := abs_le.1 (abs_mulVec_le t hf x)
        have h2 := abs_le.1 (abs_mulVec_le t hf y)
        have h3 : (1/3 : ℝ) ≤ p/√t := by
          rw [le_div_iff₀ hst]
          have : √(t:ℝ) ≤ 3*p := by
            rw [Real.sqrt_le_left (by positivity)]
            have : (t:ℝ) < 2*(2*p)^2 := by exact_mod_cast hc
            nlinarith
          linarith
        have h4 : (1/3 : ℝ) ≤ (p/√t)^β :=
          calc (1/3 : ℝ) = (1/3)^(1:ℝ) := (Real.rpow_one _).symm
            _ ≤ (1/3)^β := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ1
            _ ≤ _ := Real.rpow_le_rpow (by norm_num) h3 hβ.le
        linarith
      · push Not at hc
        have hR : 2 ≤ 2*p := by omega
        have hle : (2*p)^2 ≤ t := by omega
        obtain ⟨s,hs⟩ : ∃ s, t = (2*p)^2 + s := ⟨t-(2*p)^2, by omega⟩
        have hpos : 0 < (2*p)^2 := by positivity
        have hs1 : 1 ≤ s := by omega
        have hs2 : t ≤ 2*s := by omega
        have hs0 : (0:ℝ) < s := by exact_mod_cast hs1
        have hss : 0 < √(s:ℝ) := Real.sqrt_pos.2 hs0
        have hRr : (0:ℝ) < ((2*p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*p)
        have h1 := hB F k (2*p) hR x y (by omega) ((F.P k ^ s) *ᵥ f)
          (6 * (((2*p : ℕ) : ℝ)/√s)^β) β (by positivity) hβ.le hβ1 (fun v w => by
            refine (ih s (by omega) hs1 v w f hf).trans_eq ?_
            rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
            congr 2
            field_simp)
        rw [mulVec_mulVec, ← pow_add, ← hs] at h1
        have h2 : ((2*p : ℕ) : ℝ)/√s ≤ 3*(p/√t) := by
          have : √(t:ℝ) ≤ 3/2*√s := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hs0.le]
            have : (t:ℝ) ≤ 2*s := by exact_mod_cast hs2
            linarith
          rw [← mul_div_assoc, div_le_div_iff₀ hss hst]
          push_cast
          nlinarith
        have h3 : (((2*p : ℕ) : ℝ)/√s)^β ≤ (1+2*β)*(p/√t)^β := by
          refine (Real.rpow_le_rpow (by positivity) h2 hβ.le).trans ?_
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          gcongr
          have h := rpow_one_add_le_one_add_mul_self (show (-1:ℝ) ≤ 2 by norm_num) hβ.le hβ1
          norm_num at h
          linarith
        have h4 : (1-η+β*K)*(1+2*β) ≤ 1 := by nlinarith [mul_pos hβ hK, mul_pos hβ hη]
        refine h1.trans ?_
        have h5 : 0 ≤ 1-η+β*K := by have := mul_pos hβ hK; linarith
        calc _ ≤ (1-η+β*K)*(6*((1+2*β)*(p/√t)^β)) := by gcongr
          _ = ((1-η+β*K)*(1+2*β))*(6*(p/√t)^β) := by ring
          _ ≤ 1*(6*(p/√t)^β) := by gcongr
          _ = _ := one_mul _
  refine ⟨6, β, by norm_num, hβ, hβ1, fun F k t ht x y => ?_⟩
  classical
  let f : F.State k → ℝ := fun v => if 0 ≤ (F.P k ^ t) x v - (F.P k ^ t) y v then 1 else -1
  have hf (v : F.State k) : |f v| ≤ 1 := by dsimp only [f]; split_ifs <;> simp
  refine le_trans (le_of_eq ?_) (key F k t ht x y f hf)
  simp only [mulVec, dotProduct, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [f]
  split_ifs with hv
  · rw [abs_of_nonneg hv]; ring
  · rw [abs_of_neg (not_le.1 hv)]; ring

end ReflectedFiber.SquareMesh.Holder
