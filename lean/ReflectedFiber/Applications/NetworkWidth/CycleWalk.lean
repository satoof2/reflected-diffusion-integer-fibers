import FiberMix.Flow

/-!
# The cycle walk on integer flows

`paper/families.tex` L238–256 and `paper/benchmarks.tex` L248–267. The library FiberMix defines the
kernel of the cycle walk through the lifted fiber. Here the walk is described on the flows
themselves: propose one of the signed simple cycles uniformly, accept if all lower and upper bounds
hold, stay put otherwise, and add holding probability `1 / 2`.
-/

noncomputable section

namespace ReflectedFiber.NetworkWidth

open FiberMix FiberMix.Network Finset

/-! ### Signed proposals -/

section Proposals

variable {I J : Type*} [Fintype I] {A : Matrix J I ℤ} (B : Moves A)

theorem mem_signed_iff_exists {v : I → ℤ} : v ∈ signed B ↔ ∃ a : Proposal B, signedVec a = v := by
  rw [mem_signed]
  constructor
  · rintro (h | h)
    · exact ⟨(⟨v, h⟩, true), rfl⟩
    · exact ⟨(⟨-v, h⟩, false), neg_neg v⟩
  · rintro ⟨⟨⟨g, hg⟩, s⟩, rfl⟩
    cases s
    · exact .inr (by simpa [signedVec] using hg)
    · exact .inl hg

theorem sum_proposal (f : (I → ℤ) → ℝ) : ∑ a : Proposal B, f (signedVec a) = ∑ g ∈ signed B, f g := by
  classical
  have h : signed B = univ.image (signedVec (B := B)) := by
    ext v
    rw [mem_signed_iff_exists, mem_image]
    simp only [mem_univ, true_and]
  rw [h, sum_image fun _ _ _ _ e => signedVec_injective B e]

theorem card_signed : (signed B).card = 2 * B.val.card := by
  have h := sum_proposal B fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  have h2 : Fintype.card (Proposal B) = 2 * B.val.card := by
    change Fintype.card (↥B.val × Bool) = _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  rw [h2] at h
  exact_mod_cast h.symm

end Proposals

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : Network V E)

/-! ### Cycles of length two -/

/-- Two parallel arcs form a cycle. -/
theorem parallel_mem_cycleVecs {e e' : E} (hne : e ≠ e') (ht : N.tail e = N.tail e')
    (hh : N.head e = N.head e') : (Pi.single e 1 - Pi.single e' 1 : E → ℤ) ∈ N.cycleVecs := by
  let C : N.SimpleCycle :=
    { len := 2
      len_pos := two_pos
      arc := ![e, e']
      fwd := ![true, false]
      vert := ![N.tail e, N.head e]
      arc_inj := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
      vert_inj := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [N.tail_ne_head, (N.tail_ne_head _).symm]
      tail_eq := by
        intro i
        fin_cases i <;> simp [stail, hh]
      head_eq := by
        intro i
        fin_cases i <;> simp [shead, succMod, ht] }
  refine N.mem_cycleVecs.2 ⟨C, funext fun a => ?_⟩
  change ∑ i : Fin 2, (if (![e, e'] : Fin 2 → E) i = a then sgn ((![true, false] : Fin 2 → Bool) i)
    else 0) = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sgn, Pi.sub_apply,
    Pi.single_apply, eq_comm (a := a)]
  split_ifs <;> simp_all

/-- Two opposite arcs form a cycle. -/
theorem antiparallel_mem_cycleVecs {e e' : E} (hne : e ≠ e') (ht : N.tail e = N.head e')
    (hh : N.head e = N.tail e') : (Pi.single e 1 + Pi.single e' 1 : E → ℤ) ∈ N.cycleVecs := by
  let C : N.SimpleCycle :=
    { len := 2
      len_pos := two_pos
      arc := ![e, e']
      fwd := ![true, true]
      vert := ![N.tail e, N.head e]
      arc_inj := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
      vert_inj := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [N.tail_ne_head, (N.tail_ne_head _).symm]
      tail_eq := by
        intro i
        fin_cases i <;> simp [stail, hh]
      head_eq := by
        intro i
        fin_cases i <;> simp [shead, succMod, ht] }
  refine N.mem_cycleVecs.2 ⟨C, funext fun a => ?_⟩
  change ∑ i : Fin 2, (if (![e, e'] : Fin 2 → E) i = a then sgn ((![true, true] : Fin 2 → Bool) i)
    else 0) = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sgn, Pi.add_apply,
    Pi.single_apply, eq_comm (a := a)]
  split_ifs <;> simp_all

/-! ### Conformal decomposition -/

variable {b : V → ℤ} {l u : E → ℤ}

/-- The difference of two feasible flows is a sum of simple cycles, of total length `‖y - x‖₁`, and
all intermediate flows are feasible. -/
theorem cycle_decomposition (x y : N.Flow b l u) :
    ∃ L : List N.SimpleCycle,
      (L.map SimpleCycle.vec).sum = y.1 - x.1 ∧ (∀ C ∈ L, 2 ≤ C.len) ∧
      ((L.map SimpleCycle.len).sum : ℤ) = ∑ e, |y.1 e - x.1 e| ∧
      ∀ k, N.Feasible b l u (x.1 + ((L.take k).map SimpleCycle.vec).sum) := by
  have hz : N.div (y.1 - x.1) = 0 := by rw [N.div_sub, y.2.2, x.2.2, sub_self]
  obtain ⟨L, hs, hc, hl⟩ := N.exists_decomp hz
  refine ⟨L, hs, fun C _ => C.two_le_len, hl, fun k => ⟨fun e => ?_, ?_⟩⟩
  · have h := prefix_between L hc hs k e
    have hx := x.2.1 e
    have hy := y.2.1 e
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · have h0 : ∀ M : List N.SimpleCycle, N.div (M.map SimpleCycle.vec).sum = 0 := by
      intro M
      induction M with
      | nil => simp
      | cons C M ih => simp [N.div_add, C.div_vec, ih]
    rw [N.div_add, x.2.2, h0, add_zero]

/-! ### The walk -/

variable {N} in
/-- Add `g` if the result is feasible, otherwise stay. -/
def cycleStep (x : N.Flow b l u) (g : E → ℤ) : N.Flow b l u := by
  classical
  exact if h : N.Feasible b l u (x.1 + g) then ⟨_, h⟩ else x

omit [DecidableEq E] in
/-- A circulation is rejected only through a lower or upper bound. -/
theorem feasible_add_iff (x : N.Flow b l u) {g : E → ℤ} (hg : N.div g = 0) :
    N.Feasible b l u (x.1 + g) ↔ ∀ e, l e ≤ x.1 e + g e ∧ x.1 e + g e ≤ u e :=
  and_iff_left (by rw [N.div_add, x.2.2, hg, add_zero])

/-- A violated bound is a negative coordinate of the lifted state. -/
theorem lift_nonneg_iff (x : N.Flow b l u) (g : E → ℤ) :
    (∀ a, 0 ≤ ((N.flowLift b l u x).1 + liftVec g) a) ↔
      ∀ e, l e ≤ x.1 e + g e ∧ x.1 e + g e ≤ u e := by
  rw [Sum.forall, ← forall_and]
  refine forall_congr' fun e => ?_
  simp only [Pi.add_apply, flowLift_val_inl, flowLift_val_inr, liftVec, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The signed proposals are the lifts of all simple cycles in both orientations. -/
theorem signed_flowMoves (hne : N.cycleVecs.Nonempty) :
    signed (N.flowMoves hne) = N.cycleVecs.image liftVec := by
  have hbasis : N.cycleBasis ⊆ N.cycleVecs := by
    unfold cycleBasis
    exact @filter_subset _ _ (Classical.decPred _) _
  ext v
  constructor
  · intro h
    have hsub : ∀ w ∈ (N.flowMoves hne).val, ∃ g ∈ N.cycleVecs, liftVec g = w := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := mem_image.1 (show w ∈ N.cycleBasis.image liftVec from hw)
      exact ⟨g, hbasis hg, rfl⟩
    rcases (mem_signed _ _).1 h with h | h
    · obtain ⟨g, hg, rfl⟩ := hsub _ h
      exact mem_image_of_mem _ hg
    · obtain ⟨g, hg, e⟩ := hsub _ h
      exact mem_image.2 ⟨-g, N.neg_mem_cycleVecs hg, by rw [liftVec_neg, e, neg_neg]⟩
  · intro h
    obtain ⟨g, hg, rfl⟩ := mem_image.1 h
    exact N.liftVec_mem_signed_flowMoves hg

theorem card_cycleVecs (hne : N.cycleVecs.Nonempty) :
    N.cycleVecs.card = 2 * (N.flowMoves hne).val.card := by
  rw [← card_signed, signed_flowMoves, card_image_of_injective _ liftVec_injective]

/-- One step of the lifted fiber is one step of the flow. -/
theorem step_flowLift {hne : N.cycleVecs.Nonempty} (x : N.Flow b l u)
    (a : Proposal (N.flowMoves hne)) {g : E → ℤ} (hg : N.div g = 0) (ha : signedVec a = liftVec g) :
    step (N.flowLift b l u x) a = N.flowLift b l u (cycleStep x g) := by
  have h := (lift_nonneg_iff N x g).trans (feasible_add_iff N x hg).symm
  rw [← ha] at h
  unfold step cycleStep
  by_cases hf : N.Feasible b l u (x.1 + g)
  · erw [dite_eq_left hf, dite_eq_left (h.2 hf)]
    refine Subtype.ext (funext fun r => ?_)
    simp only [ha, Pi.add_apply]
    cases r with
    | inl e =>
      change x.1 e - l e + g e = x.1 e + g e - l e
      ring
    | inr e =>
      change u e - x.1 e + -g e = u e - (x.1 e + g e)
      ring
  · erw [dite_eq_right hf, dite_eq_right (mt h.1 hf)]

open Classical in
/-- **The cycle walk.** Its kernel is one half of the identity plus one half of the law of a uniform
signed simple cycle proposal with rejection. -/
theorem flowKernelP_apply (hne : N.cycleVecs.Nonempty) (x y : N.Flow b l u) :
    N.flowKernelP hne b l u x y =
      ((if x = y then 1 else 0) +
        (#{g ∈ N.cycleVecs | cycleStep x g = y} : ℝ) / N.cycleVecs.card) / 2 := by
  let B := N.flowMoves hne
  have hpos : (0 : ℝ) < B.val.card := by exact_mod_cast B.property.1.card_pos
  have hK : K_w (equalWeights B) (N.flowRhs b l u) (N.flowLift b l u x) (N.flowLift b l u y) =
      (#{g ∈ N.cycleVecs | cycleStep x g = y} : ℝ) / N.cycleVecs.card := by
    let f (v : E ⊕ E → ℤ) : ℝ :=
      if cycleStep x (fun e => v (Sum.inl e)) = y then 1 / (B.val.card : ℝ) / 2 else 0
    have h1 : K_w (equalWeights B) (N.flowRhs b l u) (N.flowLift b l u x) (N.flowLift b l u y) =
        ∑ a : Proposal B, f (signedVec a) := by
      change (∑ a : Proposal B, _) = _
      refine sum_congr rfl fun a _ => ?_
      have hm := (mem_signed_iff_exists B).2 ⟨a, rfl⟩
      rw [signed_flowMoves] at hm
      obtain ⟨g, hg, hga⟩ := mem_image.1 hm
      have hproj : (fun e => signedVec a (Sum.inl e)) = g := by rw [← hga]; rfl
      simp only [f, hproj, step_flowLift N x a (N.cycleVecs_div hg) hga.symm,
        (N.flowLift b l u).injective.eq_iff]
      rfl
    rw [h1, sum_proposal, signed_flowMoves, sum_image fun _ _ _ _ e => liftVec_injective e]
    change ∑ g ∈ N.cycleVecs, (if cycleStep x g = y then 1 / (B.val.card : ℝ) / 2 else 0) = _
    have hcard : (N.cycleVecs.card : ℝ) = 2 * B.val.card := by
      exact_mod_cast card_cycleVecs N hne
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcard]
    field_simp
  change P (N.flowMoves hne) (N.flowRhs b l u) (N.flowLift b l u x) (N.flowLift b l u y) = _
  unfold P
  rw [P_w_apply, hK]
  simp only [(N.flowLift b l u).injective.eq_iff]

end ReflectedFiber.NetworkWidth
