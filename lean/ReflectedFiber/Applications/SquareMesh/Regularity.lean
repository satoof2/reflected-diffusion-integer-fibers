import ReflectedFiber.Applications.SquareMesh.Balls
import ReflectedFiber.Applications.SquareMesh.Harnack
import ReflectedFiber.Applications.SquareMesh.Holder
import ReflectedFiber.Applications.SquareMesh.Limit

/-! Chapter 73 for the square tables (meshes.tex 153–270): the parabolic Harnack inequality of
`lem:transfer`, the bound at small times and the regularity in space and time.

Every constant is chosen after the side length `k` (and the proportions or the lower time cutoff)
and before the margin `n`. Nothing is claimed about the growth of the constants in `k`. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open FiberMix.Rect Finset Filter Topology

private theorem kernel_add {X : Type*} [Fintype X] [DecidableEq X] (K : FiberMix.Kernel X)
    (l l' : ℕ) (x y : X) : (K ^ (l+l')) x y = ∑ v, (K ^ l) x v * (K ^ l') v y := by
  simp only [FiberMix.Kernel.mat_pow, pow_add, Matrix.mul_apply]

variable (k : ℕ) [Nontrivial (Fin k)]

/-- The density `H_t(x,y) = M_n K_n^t(x,y)` of the walk relative to the uniform law. -/
def density {n : ℕ} (hn : 0 < n) (t : ℕ) (x y : Point k n) : ℝ :=
  ((mesh k n hn).M : ℝ) * ((mesh k n hn).P ^ t) x y

/-- The two-sided heat bounds with the volume `(min r n)^((k-1)^2)`. -/
def Heat (c C : ℝ) : Prop := ∀ (n : ℕ) (hn : 0 < n),
  (∀ (x : Point k n) (r : ℝ), 1 ≤ r → c * (min r n)^((k-1)^2) ≤ (mesh k n hn).V x r) ∧
  (∀ x y : Point k n, (mesh k n hn).d x y ≤ 1 → c ≤ (mesh k n hn).P x y) ∧
  ∀ (t : ℕ) (x y : Point k n), 1 ≤ t → (mesh k n hn).d x y ≤ t →
    c * Real.exp (-C * ((mesh k n hn).d x y : ℝ)^2 / t) ≤
        (min √t n)^((k-1)^2) * ((mesh k n hn).P ^ t) x y ∧
      (min √t n)^((k-1)^2) * ((mesh k n hn).P ^ t) x y ≤
        C * Real.exp (-c * ((mesh k n hn).d x y : ℝ)^2 / t)

theorem exists_heat : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Heat k c C := by
  obtain ⟨c,C,hc,hC,g⟩ := gaussian k
  obtain ⟨a,A,ha,hA,b⟩ := balls k
  let c' := min (min c (c/A)) (min a (c*Real.exp (-C)/A))
  have h1 : c' ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : c' ≤ c/A := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : c' ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : c' ≤ c*Real.exp (-C)/A := (min_le_right _ _).trans (min_le_right _ _)
  have hc' : 0 < c' := by positivity
  refine ⟨c', max C (C/a), hc', by positivity, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have key (t : ℕ) (x y : Point k n) (ht : 1 ≤ t) (hd : (mesh k n hn).d x y ≤ t) :
      c/A * Real.exp (-C * ((mesh k n hn).d x y : ℝ)^2 / t) ≤
        (min √t n)^((k-1)^2) * ((mesh k n hn).P ^ t) x y ∧
      (min √t n)^((k-1)^2) * ((mesh k n hn).P ^ t) x y ≤
        C/a * Real.exp (-c * ((mesh k n hn).d x y : ℝ)^2 / t) := by
    obtain ⟨l,u⟩ := g n hn x y t (max_le ht hd)
    have hs1 : 1 ≤ √(t:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast ht
    obtain ⟨b1,b2⟩ := b n hn x √t hs1
    have hP : 0 ≤ ((mesh k n hn).P ^ t) x y := ((mesh k n hn).P ^ t).nonneg x y
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hA]
      refine l.trans ((mul_le_mul_of_nonneg_right b2 hP).trans_eq (by ring))
    · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right b1 hP).trans u)
  refine ⟨fun x r hr => (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (b n hn x r hr).1,
    fun x y hd => ?_, fun t x y ht hd => ?_⟩
  · have h := (key 1 x y le_rfl hd).1
    have e1 : min √((1:ℕ):ℝ) (n:ℝ) = 1 := by simp [hn1]
    have e2 : ((mesh k n hn).P ^ 1) x y = (mesh k n hn).P x y := by
      rw [FiberMix.Kernel.mat_pow, pow_one]
    rw [e1, one_pow, one_mul, e2] at h
    refine h4.trans (le_trans ?_ h)
    rw [mul_div_right_comm]
    gcongr
    have : ((mesh k n hn).d x y : ℝ) ≤ 1 := by exact_mod_cast hd
    have hd0 : (0:ℝ) ≤ (mesh k n hn).d x y := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show ((mesh k n hn).d x y : ℝ)^2 ≤ 1 by nlinarith) hC.le]
  · obtain ⟨l,u⟩ := key t x y ht hd
    have ht0 : (0:ℝ) < t := by exact_mod_cast ht
    constructor
    · refine le_trans ?_ l
      gcongr
      exact le_max_left _ _
    · refine u.trans ?_
      gcongr
      exact le_max_right _ _

variable {k}

/-- The square tables as a space of `Harnack`. -/
def space {c C : ℝ} (h : Heat k c C) {n : ℕ} (hn : 0 < n) :
    Harnack.Space c C ((k-1)^2) (Point k n) :=
  { G := FiberMix.graph (marginMat (Fin k) (Fin k)) (rectMoves (Fin k) (Fin k))
      (margins (margin k n) (margin k n))
    conn := (mesh k n hn).connected
    P := (mesh k n hn).P.mat
    v := fun r => (min r n)^((k-1)^2)
    nonneg := (mesh k n hn).P.nonneg
    row_sum := (mesh k n hn).P.row_sum
    local_ := fun x y hxy => by
      have := finiteSpeed k n hn x y 1 hxy
      rwa [FiberMix.Kernel.mat_pow, pow_one] at this
    edge := (h n hn).2.1
    v_pos := fun r hr => by
      have : (0:ℝ) < n := by exact_mod_cast hn
      have : 0 < min r (n:ℝ) := lt_min (by linarith) this
      positivity
    v_mono := fun r s hr hrs => by
      have : 0 ≤ min r (n:ℝ) := le_min (by linarith) (Nat.cast_nonneg n)
      gcongr
    v_grow := fun a r ha hr => by
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h0 : 0 ≤ min (a*r) (n:ℝ) := le_min (by nlinarith) hn0
      rw [← mul_pow]
      refine pow_le_pow_left₀ h0 ?_ _
      rw [mul_min_of_nonneg _ _ (by linarith)]
      exact min_le_min le_rfl (by nlinarith)
    ball := fun x r hr => by
      refine ((h n hn).1 x r hr).trans (le_of_eq ?_)
      change ((FiberMix.ball _ x r).card : ℝ) = _
      congr 2
    far := fun t x y ht => finiteSpeed k n hn x y t ht
    lower := fun t x y ht hd => ((h n hn).2.2 t x y ht hd).1
    upper := fun t x y ht hd => ((h n hn).2.2 t x y ht hd).2 }

variable (k)

/-- **The parabolic Harnack inequality of `lem:transfer`** (meshes.tex 175–207), with a constant
that depends on `k` and the cylinder proportions `θ` but not on `n`. The cylinder is the ball of
radius `r` around `o` over the integer times `s, …, s + θ₄ r²`; nonnegativity is required on one
extra spatial layer. Any two points of the ball of radius `r/2` are compared. -/
theorem parabolicHarnack {θ₁ θ₂ θ₃ θ₄ : ℝ} (h₁ : 0 < θ₁) (h₂ : θ₁ ≤ θ₂) (h₃ : θ₂ < θ₃)
    (h₄ : θ₃ ≤ θ₄) : ∃ H : ℝ, 0 < H ∧ ∀ (n : ℕ) (hn : 0 < n) (o : Point k n) (r : ℝ), 0 < r →
      ∀ (s : ℕ) (u : ℕ → Point k n → ℝ),
      (∀ j : ℕ, ((j+1 : ℕ) : ℝ) ≤ θ₄*r^2 → ∀ x, ((mesh k n hn).d o x : ℝ) ≤ r →
        u (s+j+1) x = ∑ y, (mesh k n hn).P x y * u (s+j) y) →
      (∀ j : ℕ, (j:ℝ) ≤ θ₄*r^2 → ∀ x, ((mesh k n hn).d o x : ℝ) ≤ r+1 → 0 ≤ u (s+j) x) →
      ∀ (n₁ n₂ : ℕ) (x₁ x₂ : Point k n), θ₁*r^2 ≤ n₁ → n₁ ≤ θ₂*r^2 → θ₃*r^2 ≤ n₂ → n₂ ≤ θ₄*r^2 →
      ((mesh k n hn).d o x₁ : ℝ) ≤ r/2 → ((mesh k n hn).d o x₂ : ℝ) ≤ r/2 →
      n₁ + (mesh k n hn).d x₁ x₂ ≤ n₂ → u (s+n₁) x₁ ≤ H * u (s+n₂) x₂ := by
  obtain ⟨c,C,hc,hC,hk⟩ := exists_heat k
  obtain ⟨H,hH,h⟩ := Harnack.harnack hc hC ((k-1)^2) h₁ h₂ h₃ h₄
  refine ⟨H,hH,fun n hn o r hr s u hu hp => ?_⟩
  exact h (Point k n) (space hk hn) o r hr (fun j => u (s+j)) ⟨hu,hp⟩

theorem density_nonneg {n : ℕ} (hn : 0 < n) (t : ℕ) (x y : Point k n) : 0 ≤ density k hn t x y :=
  mul_nonneg (Nat.cast_nonneg _) (((mesh k n hn).P ^ t).nonneg x y)

theorem density_comm {n : ℕ} (hn : 0 < n) (t : ℕ) (x y : Point k n) :
    density k hn t x y = density k hn t y x :=
  congrArg _ (((mesh k n hn).P ^ t).symm x y)

/-- The upper half of `eq:twoside` for every margin and all times `t ≥ a n²`. -/
theorem density_le {a : ℝ} (ha : 0 < a) : ∃ U : ℝ, 0 < U ∧ ∀ (n : ℕ) (hn : 0 < n) (t : ℕ),
    a*(n:ℝ)^2 ≤ t → ∀ x y : Point k n, density k hn t x y ≤ U := by
  obtain ⟨c,C,hc,hC,hk⟩ := exists_heat k
  obtain ⟨U,hU,h⟩ := Harnack.upper_ball hc hC ((k-1)^2) ha one_pos
  obtain ⟨_,B,_,hB,hM⟩ := card_order k
  refine ⟨B*U, by positivity, fun n hn t ht x y => ?_⟩
  have h1 : (min (n:ℝ) n)^((k-1)^2) * ((mesh k n hn).P ^ t) x y ≤ U :=
    h (Point k n) (space hk hn) n (by exact_mod_cast hn) t x y (Or.inr ht)
  rw [min_self] at h1
  have hP : 0 ≤ ((mesh k n hn).P ^ t) x y := ((mesh k n hn).P ^ t).nonneg x y
  calc density k hn t x y ≤ B*(n:ℝ)^((k-1)^2) * ((mesh k n hn).P ^ t) x y :=
        mul_le_mul_of_nonneg_right (hM n hn).2 hP
    _ = B*((n:ℝ)^((k-1)^2) * ((mesh k n hn).P ^ t) x y) := by ring
    _ ≤ _ := by gcongr

/-- The tail bound `eq:tailwalk` (meshes.tex 220–229), for all `t ≥ 1`, all starting points and
all margins; the right side is the Gaussian to which the series of the paper sums. -/
theorem tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (x : Point k n) (t : ℕ), 1 ≤ t →
    ∀ R : ℝ, 0 ≤ R → ∑ y with R*√t < (mesh k n hn).d x y, ((mesh k n hn).P ^ t) x y ≤
      C * Real.exp (-c*R^2) := by
  obtain ⟨c,C,hc,hC,h⟩ := Gaussian.gaussian_tail (Gaussian.gaussianBounds (data k))
  refine ⟨c,C,hc,hC,fun n hn x t ht R hR => ?_⟩
  let e : (single k n).State 0 ≃ Point k n := toPoint k 0
  have h' := h (single k n) 0 (e.symm x) t ht R hR
  rw [sum_filter] at h' ⊢
  refine (e.sum_comp fun y => if R*√t < (mesh k n hn).d x y then
    ((mesh k n hn).P ^ t) x y else 0).symm.le.trans ?_
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) h'
  have h1 : ((mesh k n hn).P ^ t) x (e y) = ((single k n).P 0 ^ t) (e.symm x) y := by
    have := toPoint_pow k (L := fun m => m+1) (N := fun _ => n) (hL := fun m => m.succ_pos)
      (hlim := tendsto_add_atTop_nat 1) 0 hn t (e.symm x) y
    rw [this]
    change _ = ((mesh k n hn).P ^ t) (e (e.symm x)) (e y)
    rw [Equiv.apply_symm_apply]
  have h2 : (mesh k n hn).d x (e y) = ((single k n).graph 0).dist (e.symm x) y := by
    rw [← toPoint_dist k (L := fun m => m+1) (N := fun _ => n) (hL := fun m => m.succ_pos)
      (hlim := tendsto_add_atTop_nat 1) 0 (e.symm x) y]
    change _ = FiberMix.d _ (e (e.symm x)) (e y)
    rw [Equiv.apply_symm_apply]; rfl
  rw [h1, h2]

/-- The laws after `t ≥ 1` steps from two starting points, in total variation. -/
theorem law_regular : ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ β ≤ 1 ∧ ∀ (n : ℕ) (hn : 0 < n) (t : ℕ), 1 ≤ t →
    ∀ x x' : Point k n, ∑ y, |((mesh k n hn).P ^ t) x y - ((mesh k n hn).P ^ t) x' y| ≤
      A*(max 1 ((mesh k n hn).d x x' : ℝ)/√t)^β := by
  obtain ⟨A,β,hA,hβ,hβ1,h⟩ := Holder.law (Gaussian.gaussianBounds (data k))
  refine ⟨A,β,hA,hβ,hβ1,fun n hn t ht x x' => ?_⟩
  let e : (single k n).State 0 ≃ Point k n := toPoint k 0
  have h' := h (single k n) 0 t ht (e.symm x) (e.symm x')
  have h1 (x y) : ((single k n).P 0 ^ t) (e.symm x) y = ((mesh k n hn).P ^ t) x (e y) := by
    have := toPoint_pow k (L := fun m => m+1) (N := fun _ => n) (hL := fun m => m.succ_pos)
      (hlim := tendsto_add_atTop_nat 1) 0 hn t (e.symm x) y
    rw [this]
    change ((mesh k n hn).P ^ t) (e (e.symm x)) (e y) = _
    rw [Equiv.apply_symm_apply]
  have h2 : ((single k n).graph 0).dist (e.symm x) (e.symm x') = (mesh k n hn).d x x' := by
    rw [← toPoint_dist k (L := fun m => m+1) (N := fun _ => n) (hL := fun m => m.succ_pos)
      (hlim := tendsto_add_atTop_nat 1) 0 (e.symm x) (e.symm x')]
    change FiberMix.d _ (e (e.symm x)) (e (e.symm x')) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  refine (e.sum_comp fun y => |((mesh k n hn).P ^ t) x y -
    ((mesh k n hn).P ^ t) x' y|).symm.le.trans ?_
  simp only [h1, h2] at h'
  exact h'

/-- **Spatial regularity** (meshes.tex 246–287): Hölder continuity at the scale `n` in the first
variable at all times `t ≥ a n²`. The other variable follows from `density_comm`. -/
theorem spatial {a : ℝ} (ha : 0 < a) : ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ (n : ℕ) (hn : 0 < n) (t : ℕ), a*(n:ℝ)^2 ≤ t → ∀ x x' y : Point k n,
      |density k hn t x y - density k hn t x' y| ≤ A*((1+(mesh k n hn).d x x')/n)^β := by
  obtain ⟨A,β,hA,hβ,hβ1,h⟩ := law_regular k
  obtain ⟨U,hU,hd⟩ := density_le k (a := a/3) (by positivity)
  let b := √(a/3)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  refine ⟨U*A/b^β + U/b^β, β, by positivity, hβ, hβ1, fun n hn t ht x x' y => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set ρ : ℝ := ((mesh k n hn).d x x' : ℝ)
  have hρ : 0 ≤ ρ := Nat.cast_nonneg _
  set z := (1+ρ)/n with hz
  have hz0 : 0 < z := by positivity
  have hsplit : (U*A/b^β + U/b^β)*z^β = U*(A*(z/b)^β) + U*(z/b)^β := by
    rw [Real.div_rpow hz0.le hb.le]; ring
  rw [hsplit]
  have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have ht1 : 1 ≤ t := by exact_mod_cast ht0
  have hbn : (b*n)^2 = a/3*(n:ℝ)^2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · have e : t = 1 := by omega
    subst e
    have h3 : b*n ≤ 1 := by
      have : (b*n)^2 ≤ 1^2 := by rw [hbn]; push_cast at ht; nlinarith
      exact le_of_sq_le_sq this (by norm_num)
    have h4 : 1 ≤ z/b := by
      rw [le_div_iff₀ hb, one_mul, hz, le_div_iff₀ hn0]; linarith
    have h5 : 1 ≤ (z/b)^β := Real.one_le_rpow h4 hβ.le
    have h6 : a/3*(n:ℝ)^2 ≤ ((1:ℕ):ℝ) := le_trans (by nlinarith [sq_nonneg (n:ℝ)]) ht
    have u1 := hd n hn 1 h6 x y
    have u2 := hd n hn 1 h6 x' y
    have l1 := density_nonneg k hn 1 x y
    have l2 := density_nonneg k hn 1 x' y
    have : |density k hn 1 x y - density k hn 1 x' y| ≤ U := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ U*1 := by linarith
      _ ≤ U*(z/b)^β := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · obtain ⟨l,l',rfl,hl,hl',hl1⟩ : ∃ l l' : ℕ, t = l+l' ∧ a/3*(n:ℝ)^2 ≤ l ∧ a/3*(n:ℝ)^2 ≤ l' ∧ 1 ≤ l := by
      have e1 : (t:ℝ) ≤ 3*(t/2 : ℕ) := by exact_mod_cast (by omega : t ≤ 3*(t/2))
      have e2 : (t:ℝ) ≤ 3*(t-t/2 : ℕ) := by exact_mod_cast (by omega : t ≤ 3*(t-t/2))
      exact ⟨t/2, t-t/2, by omega, by linarith, by linarith, by omega⟩
    have split (w : Point k n) : density k hn (l+l') w y =
        ∑ v, ((mesh k n hn).P ^ l) w v * density k hn l' v y := by
      refine (congrArg (((mesh k n hn).M : ℝ) * ·) (kernel_add (mesh k n hn).P l l' w y)).trans ?_
      refine (mul_sum _ _ _).trans (sum_congr rfl fun v _ => ?_)
      exact mul_left_comm _ _ _
    have hs : b*n ≤ √l := by
      apply Real.le_sqrt_of_sq_le; rw [hbn]; exact hl
    have hquot : max 1 ρ/√l ≤ z/b := by
      calc max 1 ρ/√l ≤ (1+ρ)/(b*n) := by gcongr; exact max_le (by linarith) (by linarith)
        _ = z/b := by rw [hz]; field_simp
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc |density k hn (l+l') x y - density k hn (l+l') x' y|
        = |∑ v, (((mesh k n hn).P ^ l) x v - ((mesh k n hn).P ^ l) x' v) * density k hn l' v y| := by
          rw [split, split, ← sum_sub_distrib]
          exact congrArg _ (sum_congr rfl fun v _ => by ring)
      _ ≤ ∑ v, |((mesh k n hn).P ^ l) x v - ((mesh k n hn).P ^ l) x' v| * U := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
          rw [abs_mul, abs_of_nonneg (density_nonneg k hn l' v y)]
          exact mul_le_mul_of_nonneg_left (hd n hn l' hl' v y) (abs_nonneg _)
      _ = U * ∑ v, |((mesh k n hn).P ^ l) x v - ((mesh k n hn).P ^ l) x' v| := by
          rw [← sum_mul, mul_comm]
      _ ≤ U*(A*(max 1 ρ/√l)^β) := by gcongr; exact h n hn l hl1 x x'
      _ ≤ _ := by gcongr

/-- **Time regularity** (meshes.tex 231–244): one step changes the density by `O(n⁻²)`. -/
theorem one_step {a : ℝ} (ha : 0 < a) : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (hn : 0 < n) (t : ℕ),
    a*(n:ℝ)^2 ≤ t → ∀ x y : Point k n,
      |density k hn (t+1) x y - density k hn t x y| ≤ B/(n:ℝ)^2 := by
  have hN (m : ℕ) : 0 < m+1 := m.succ_pos
  obtain ⟨C,hC,h⟩ := Kernel.time_step (limit k hN (tendsto_add_atTop_nat 1)) ha
  obtain ⟨m₀,h⟩ := eventually_atTop.1 h
  obtain ⟨U,hU,hd⟩ := density_le k ha
  refine ⟨C+U*((m₀:ℝ)+1)^2, by positivity, fun n hn t ht x y => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (m₀+1) n with hm | hm
  · obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    let e : (family k (fun m => m+1) (fun m => m+1) hN (tendsto_add_atTop_nat 1)).State m ≃
      Point k (m+1) := toPoint k m
    have h1 := h m (by omega) t (e.symm x) (e.symm y) ht
    have h2 (s : ℕ) : (family k (fun m => m+1) (fun m => m+1) hN
        (tendsto_add_atTop_nat 1)).density m s (e.symm x) (e.symm y) = density k hn s x y := by
      refine (toPoint_density k m hn s _ _).trans ?_
      change density k hn s (e (e.symm x)) (e (e.symm y)) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h2, h2] at h1
    refine h1.trans ?_
    change C/((m+1 : ℕ):ℝ)^2 ≤ _
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hm' : (n:ℝ) ≤ m₀+1 := by exact_mod_cast hm.le
    have u1 := hd n hn t ht x y
    have u2 := hd n hn (t+1) (ht.trans (by exact_mod_cast t.le_succ)) x y
    have l1 := density_nonneg k hn t x y
    have l2 := density_nonneg k hn (t+1) x y
    have h1 : |density k hn (t+1) x y - density k hn t x y| ≤ U := by
      rw [abs_le]; constructor <;> linarith
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc U*(n:ℝ)^2 ≤ U*((m₀:ℝ)+1)^2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hC.le

theorem temporal {a : ℝ} (ha : 0 < a) : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (hn : 0 < n) (s t : ℕ),
    a*(n:ℝ)^2 ≤ s → a*(n:ℝ)^2 ≤ t → ∀ x y : Point k n,
      |density k hn s x y - density k hn t x y| ≤ B*(|(s:ℝ)-t|/(n:ℝ)^2) := by
  obtain ⟨B,hB,h⟩ := one_step k ha
  refine ⟨B,hB,fun n hn => ?_⟩
  have key (s i : ℕ) (hs : a*(n:ℝ)^2 ≤ s) (x y : Point k n) :
      |density k hn (s+i) x y - density k hn s x y| ≤ i*(B/(n:ℝ)^2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := h n hn (s+i) (hs.trans (by exact_mod_cast Nat.le_add_right s i)) x y
      have := abs_sub_le (density k hn (s+(i+1)) x y) (density k hn (s+i) x y) (density k hn s x y)
      rw [← add_assoc] at this ⊢
      push_cast
      linarith
  intro s t hs ht x y
  rcases le_total s t with e | e
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [abs_sub_comm, abs_sub_comm (s:ℝ)]
    refine (key s i hs x y).trans (le_of_eq ?_)
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg i)]; ring
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
    refine (key t i ht x y).trans (le_of_eq ?_)
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg i)]; ring

/-- Joint space-time regularity, uniformly over all margins and all times `≥ a n²`. -/
theorem regular {a : ℝ} (ha : 0 < a) : ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ (n : ℕ) (hn : 0 < n) (s t : ℕ), a*(n:ℝ)^2 ≤ s → a*(n:ℝ)^2 ≤ t → ∀ x x' y y' : Point k n,
      |density k hn s x y - density k hn t x' y'| ≤ A*(((1+(mesh k n hn).d x x')/n)^β +
        ((1+(mesh k n hn).d y y')/n)^β + |(s:ℝ)-t|/(n:ℝ)^2) := by
  obtain ⟨A,β,hA,hβ,hβ1,h⟩ := spatial k ha
  obtain ⟨B,hB,h'⟩ := temporal k ha
  refine ⟨A+B,β,by positivity,hβ,hβ1,fun n hn s t hs ht x x' y y' => ?_⟩
  have h1 := h n hn s hs x x' y
  have h2 := h n hn s hs y y' x'
  rw [density_comm k hn s y, density_comm k hn s y'] at h2
  have h3 := h' n hn s t hs ht x' y'
  have h4 := abs_sub_le (density k hn s x y) (density k hn s x' y) (density k hn t x' y')
  have h5 := abs_sub_le (density k hn s x' y) (density k hn s x' y') (density k hn t x' y')
  have p1 : 0 ≤ ((1+(mesh k n hn).d x x' : ℝ)/n)^β := by positivity
  have p2 : 0 ≤ ((1+(mesh k n hn).d y y' : ℝ)/n)^β := by positivity
  have p3 : 0 ≤ |(s:ℝ)-t|/(n:ℝ)^2 := by positivity
  nlinarith [mul_nonneg hB.le p1, mul_nonneg hB.le p2, mul_nonneg hA.le p3]

end ReflectedFiber.SquareMesh
