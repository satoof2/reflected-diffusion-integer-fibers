module

public import ReflectedFiber.Applications.FiniteCells.LeastSquares
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The anchored equations

The section "The anchored equations" of `paper/computation.tex`. A finite cell problem is a list of
triples `(u, v, d)`, one oriented representative of each edge with its multiplicity. Its objective
is `∑ (d + f v - f u)²`.

* `isLeast_iff_div`: `f` is a minimizer if and only if its current has divergence zero everywhere.
  Connectedness is not needed.
* `div_anchor`: the equation at the anchor follows from the others.
* `div_eq`: the divergence is the right-hand side minus the graph Laplacian. Loops do not occur in
  either (`lap_loop`, `rhs_loop`), but they add `d²` to the value (`cost_loop`).
* `reduced_solution`: a solution of the reduced equations, extended by zero, is a minimizer.
* `isUnit_reduced_iff`: the reduced matrix is invertible **if and only if** the graph is connected.
  For a disconnected graph the minimum is still attained (`exists_div_eq_zero`) and the currents are
  unique (`res_unique`), but elimination on the anchored matrix fails.
-/

@[expose] public section

open Matrix

namespace ReflectedFiber.FiniteCells

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [DecidableEq α]

/-- The corrected increment of the edge `(u, v, d)`. -/
def res (f : α → K) (e : α × α × K) : K := e.2.2 + f e.2.1 - f e.1

/-- The objective, without the factor `p / h`. -/
def cost (E : List (α × α × K)) (f : α → K) : K := (E.map fun e => res f e ^ 2).sum

/-- The indicator `δ_u - δ_v` of the endpoints of an edge. It vanishes for a loop. -/
def bd (e : α × α × K) (w : α) : K := (if e.1 = w then 1 else 0) - if e.2.1 = w then 1 else 0

/-- The net current out of `w`. -/
def div (E : List (α × α × K)) (f : α → K) (w : α) : K := (E.map fun e => res f e * bd e w).sum

/-- The graph Laplacian with multiplicity. -/
def lap (E : List (α × α × K)) : Matrix α α K := fun w w' => (E.map fun e => bd e w * bd e w').sum

/-- The right-hand side: `d` at `u` and `-d` at `v`. -/
def rhs (E : List (α × α × K)) (w : α) : K := (E.map fun e => e.2.2 * bd e w).sum

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem cost_loop (E : List (α × α × K)) (f : α → K) (u : α) (d : K) :
    cost ((u, u, d) :: E) f = d ^ 2 + cost E f := by simp [cost, res]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lap_loop (E : List (α × α × K)) (u : α) (d : K) : lap ((u, u, d) :: E) = lap E := by
  funext w w'; simp [lap, bd]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rhs_loop (E : List (α × α × K)) (u : α) (d : K) : rhs ((u, u, d) :: E) = rhs E := by
  funext w; simp [rhs, bd]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lap_cons (E : List (α × α × K)) (u v : α) (d : K) (h : u ≠ v) (w w' : α) :
    lap ((u, v, d) :: E) w w' = lap E w w' + if w = w' then (if w = u ∨ w = v then 1 else 0)
      else if (w = u ∧ w' = v) ∨ (w = v ∧ w' = u) then -1 else 0 := by
  simp only [lap, bd, List.map_cons, List.sum_cons]
  rw [add_comm]
  congr 1
  by_cases h1 : u = w <;> by_cases h2 : v = w <;> by_cases h3 : u = w' <;> by_cases h4 : v = w' <;>
    by_cases h5 : w = w' <;> simp_all [eq_comm]

section Fintype

variable [Fintype α]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_mul_bd (φ : α → K) (e : α × α × K) : ∑ w, φ w * bd e w = φ e.1 - φ e.2.1 := by
  simp [bd, mul_sub, Finset.sum_sub_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem sum_mul_list (φ : α → K) (E : List (α × α × K)) (F : α × α × K → α → K) :
    ∑ w, φ w * (E.map fun e => F e w).sum = (E.map fun e => ∑ w, φ w * F e w).sum := by
  induction E with
  | nil => simp
  | cons e E ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Summation by parts. -/
theorem sum_mul_div (E : List (α × α × K)) (f φ : α → K) :
    ∑ w, φ w * div E f w = (E.map fun e => res f e * (φ e.1 - φ e.2.1)).sum := by
  rw [show (fun w => φ w * div E f w) = fun w => φ w * (E.map fun e => res f e * bd e w).sum
    from rfl, sum_mul_list]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [← sum_mul_bd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The divergences add up to zero, so the equation at the anchor is redundant. -/
theorem div_anchor {E : List (α × α × K)} {f : α → K} {r : α} (h : ∀ w ≠ r, div E f w = 0)
    (w : α) : div E f w = 0 := by
  rcases eq_or_ne w r with rfl | hw
  · have h1 := sum_mul_div E f fun _ => 1
    simp only [one_mul, sub_self, mul_zero, List.map_const', List.sum_replicate, smul_zero] at h1
    rwa [Finset.sum_eq_single w (fun w' _ hw' => h w' hw') (by simp)] at h1
  · exact h w hw

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lap_mulVec (E : List (α × α × K)) (f : α → K) (w : α) :
    (lap E *ᵥ f) w = (E.map fun e => bd e w * (f e.1 - f e.2.1)).sum := by
  have h1 : (lap E *ᵥ f) w = ∑ w', f w' * (E.map fun e => bd e w * bd e w').sum :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, sum_mul_list f E fun e w' => bd e w * bd e w']
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [← sum_mul_bd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The divergence is the residual of the linear system `lap f = rhs`. -/
theorem div_eq (E : List (α × α × K)) (f : α → K) : div E f = rhs E - lap E *ᵥ f := by
  funext w
  rw [Pi.sub_apply, lap_mulVec, div, rhs]
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, res]
    ring

/-! ### Minimizers -/

/-- The incidence matrix. -/
def inc (E : List (α × α × K)) : Matrix (Fin E.length) α K := fun i w => -bd (E.get i) w

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem residual_eq (E : List (α × α × K)) (f : α → K) :
    (fun i => (E.get i).2.2) + inc E *ᵥ f = fun i => res f (E.get i) := by
  funext i
  have := sum_mul_bd f (E.get i)
  simp only [Pi.add_apply, mulVec, dotProduct, inc, neg_mul, Finset.sum_neg_distrib,
    mul_comm (bd _ _), this, res]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] [Fintype α] in
theorem sum_get (E : List (α × α × K)) (F : α × α × K → K) :
    ∑ i : Fin E.length, F (E.get i) = (E.map F).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun n h1 h2 => by simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lsq_inc (E : List (α × α × K)) :
    lsq (inc E) (fun i => (E.get i).2.2) = cost E := by
  funext f
  rw [lsq, residual_eq, cost, ← sum_get]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem isNormal_inc {E : List (α × α × K)} {f : α → K} :
    IsNormal (inc E) (fun i => (E.get i).2.2) f ↔ ∀ w, div E f w = 0 := by
  rw [IsNormal, residual_eq, funext_iff]
  refine forall_congr' fun w => ?_
  have : ((inc E)ᵀ *ᵥ fun i => res f (E.get i)) w = -div E f w := by
    rw [div, ← sum_get, mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transpose_apply, inc]
    ring
  rw [this, Pi.zero_apply, neg_eq_zero]

/-- **Optimality.** A potential is a minimizer exactly when its current is conserved. -/
theorem isLeast_iff_div {E : List (α × α × K)} {f : α → K} :
    IsLeast (Set.range (cost E)) (cost E f) ↔ ∀ w, div E f w = 0 := by
  rw [← isNormal_inc, ← isLeast_iff, lsq_inc]

/-- Minimizers exist for every edge list, connected or not. -/
theorem exists_div_eq_zero (E : List (α × α × K)) : ∃ f, ∀ w, div E f w = 0 :=
  (exists_isNormal (inc E) _).imp fun _ => isNormal_inc.1

/-- The corrected increments of any two minimizers agree on every edge. -/
theorem res_unique {E : List (α × α × K)} {f f' : α → K} (h : ∀ w, div E f w = 0)
    (h' : ∀ w, div E f' w = 0) : ∀ e ∈ E, res f e = res f' e := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
  have := residual_unique (isNormal_inc.2 h) (isNormal_inc.2 h')
  rw [residual_eq, residual_eq] at this
  exact congrFun this i

/-- A minimizer with value zero at the anchor always exists. -/
theorem exists_anchored (E : List (α × α × K)) (r : α) :
    ∃ f, f r = 0 ∧ ∀ w, div E f w = 0 := by
  obtain ⟨f, hf⟩ := exists_div_eq_zero E
  refine ⟨fun w => f w - f r, sub_self _, fun w => ?_⟩
  rw [← hf w, div, div]
  congr 1
  exact List.map_congr_left fun e _ => by simp only [res]; ring

/-! ### The reduced matrix -/

/-- The Laplacian without the row and the column of the anchor. -/
def reduced (E : List (α × α × K)) (r : α) : Matrix {w // w ≠ r} {w // w ≠ r} K :=
  (lap E).submatrix (↑) (↑)

/-- Extension by zero at the anchor. -/
def extend (r : α) (x : {w // w ≠ r} → K) (w : α) : K := if h : w ≠ r then x ⟨w, h⟩ else 0

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] in
@[simp] theorem extend_anchor (r : α) (x : {w // w ≠ r} → K) : extend r x r = 0 := by simp [extend]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] in
@[simp] theorem extend_coe (r : α) (x : {w // w ≠ r} → K) (w : {w // w ≠ r}) :
    extend r x w = x w := by simp [extend, w.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_ne_anchor {r : α} {F : α → K} (h : F r = 0) :
    ∑ w : {w // w ≠ r}, F w = ∑ w, F w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ r) F, left_eq_add]
  refine Finset.sum_eq_zero ?_
  rintro ⟨w', hw'⟩ -
  exact (congrArg F (not_not.1 hw')).trans h

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reduced_mulVec (E : List (α × α × K)) (r : α) (x : {w // w ≠ r} → K) (w : {w // w ≠ r}) :
    (reduced E r *ᵥ x) w = (lap E *ᵥ extend r x) w := by
  rw [mulVec, mulVec, dotProduct, dotProduct,
    ← sum_ne_anchor (r := r) (by rw [extend_anchor, mul_zero])]
  simp [reduced]

/-- **The anchored equations.** Solving the reduced system is equivalent to minimizing among the
potentials which vanish at the anchor. The deleted equation is satisfied automatically. -/
theorem reduced_solution {E : List (α × α × K)} {r : α} {x : {w // w ≠ r} → K} :
    reduced E r *ᵥ x = (fun w => rhs E w.1) ↔
      IsLeast (Set.range (cost E)) (cost E (extend r x)) := by
  rw [isLeast_iff_div]
  have h (w : {w // w ≠ r}) : (reduced E r *ᵥ x) w = rhs E w ↔ div E (extend r x) w = 0 := by
    rw [reduced_mulVec, div_eq, Pi.sub_apply, sub_eq_zero, eq_comm]
  rw [funext_iff]
  constructor
  · exact fun h1 => div_anchor (r := r) fun w hw => (h ⟨w, hw⟩).1 (h1 _)
  · exact fun h1 w => (h w).2 (h1 _)

/-- The graph on the labels: `u` and `v` are adjacent if some listed edge joins them. -/
def labelGraph (E : List (α × α × K)) : SimpleGraph α :=
  SimpleGraph.fromRel fun u v => ∃ d, (u, v, d) ∈ E

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The quadratic form of the Laplacian is the Dirichlet energy. -/
theorem dotProduct_lap (E : List (α × α × K)) (φ : α → K) :
    φ ⬝ᵥ lap E *ᵥ φ = (E.map fun e => (φ e.2.1 - φ e.1) ^ 2).sum := by
  have h1 : φ ⬝ᵥ lap E *ᵥ φ = ∑ w, φ w * (E.map fun e => bd e w * (φ e.1 - φ e.2.1)).sum :=
    Finset.sum_congr rfl fun w _ => by rw [lap_mulVec]
  rw [h1, sum_mul_list φ E fun e w => bd e w * (φ e.1 - φ e.2.1)]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, sum_mul_bd]
  ring

omit [DecidableEq α] [Fintype α] in
theorem eq_of_dirichlet {E : List (α × α × K)} {φ : α → K}
    (h : (E.map fun e => (φ e.2.1 - φ e.1) ^ 2).sum = 0) {e : α × α × K} (he : e ∈ E) :
    φ e.2.1 = φ e.1 := by
  have h1 := List.single_le_sum (l := E.map fun e => (φ e.2.1 - φ e.1) ^ 2)
    (fun x hx => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; exact sq_nonneg _) _
    (List.mem_map_of_mem he)
  rw [h] at h1
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

omit [DecidableEq α] [Fintype α] in
theorem const_of_dirichlet {E : List (α × α × K)} (hE : (labelGraph E).Preconnected) {φ : α → K}
    (h : (E.map fun e => (φ e.2.1 - φ e.1) ^ 2).sum = 0) (u v : α) : φ u = φ v := by
  obtain ⟨p⟩ := hE u v
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    refine Eq.trans ?_ ih
    obtain ⟨-, ⟨d, hd⟩ | ⟨d, hd⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    · exact (eq_of_dirichlet h hd).symm
    · exact eq_of_dirichlet h hd

/-- For a connected graph the reduced matrix is positive definite. -/
theorem reduced_pos {E : List (α × α × K)} (hE : (labelGraph E).Preconnected) (r : α)
    {x : {w // w ≠ r} → K} (hx : x ≠ 0) : 0 < x ⬝ᵥ reduced E r *ᵥ x := by
  have h1 : x ⬝ᵥ reduced E r *ᵥ x = extend r x ⬝ᵥ lap E *ᵥ extend r x := by
    simp only [dotProduct, reduced_mulVec]
    rw [← sum_ne_anchor (r := r) (by rw [extend_anchor, zero_mul])]
    simp
  rw [h1, dotProduct_lap]
  refine lt_of_le_of_ne (List.sum_nonneg ?_) fun h => hx (funext fun w => ?_)
  · intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    exact sq_nonneg _
  · rw [← extend_coe r x w, const_of_dirichlet hE h.symm w r, extend_anchor, Pi.zero_apply]

/-- **Applicability.** The anchored matrix is invertible exactly for a connected label graph. -/
theorem isUnit_reduced_iff {E : List (α × α × K)} (r : α) :
    IsUnit (reduced E r) ↔ (labelGraph E).Preconnected := by
  classical
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h
    -- the indicator of the labels not connected to the anchor
    let x : {w // w ≠ r} → K := fun w => if (labelGraph E).Reachable w r then 0 else 1
    have hx (w : α) : extend r x w = if (labelGraph E).Reachable w r then 0 else 1 := by
      by_cases hw : w = r
      · subst hw; simp
      · simp [extend, hw, x]
    have h0 (e) (he : e ∈ E) : extend r x e.1 = extend r x e.2.1 := by
      have : (labelGraph E).Reachable e.1 e.2.1 := by
        by_cases huv : e.1 = e.2.1
        · rw [huv]
        · exact SimpleGraph.Adj.reachable
            ((SimpleGraph.fromRel_adj _ _ _).2 ⟨huv, Or.inl ⟨e.2.2, he⟩⟩)
      have h1 : (labelGraph E).Reachable e.1 r ↔ (labelGraph E).Reachable e.2.1 r :=
        ⟨this.symm.trans, this.trans⟩
      simp only [hx, h1]
    have h1 : reduced E r *ᵥ x = reduced E r *ᵥ 0 := by
      funext w
      rw [reduced_mulVec, mulVec_zero, Pi.zero_apply, lap_mulVec]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      rw [h0 e he, sub_self, mul_zero]
    have h2 := h h1
    have h3 (w : α) : (labelGraph E).Reachable w r := by
      by_cases hw : w = r
      · rw [hw]
      · by_contra hne
        have := congrFun h2 ⟨w, hw⟩
        simp [x, hne] at this
    exact fun u v => (h3 u).trans (h3 v).symm
  · intro hE x y hxy
    by_contra hne
    have h1 := reduced_pos hE r (sub_ne_zero.2 hne)
    rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at h1
    exact lt_irrefl _ h1

end Fintype

end ReflectedFiber.FiniteCells
