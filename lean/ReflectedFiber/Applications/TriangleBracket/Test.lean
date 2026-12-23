import ReflectedFiber.Applications.TriangleBracket

/-!
# The statements of TriangleBracket, without auxiliary definitions

`written_out` is stated with definitions of mathlib only (and `Triple`, `IsParticleWalk` below). The rest
compares `tableTime` with the walk as it is described in `paper/tables.tex`.
-/

open Filter Topology ReflectedFiber ReflectedFiber.TriangleBracket

/-- Triples of natural numbers with sum `n`. -/
abbrev Triple (n : ℕ) : Type := {r : Fin 3 → ℕ // r 0 + r 1 + r 2 = n}

/-- Off the diagonal: `1/12` if `w` arises from `r` by moving one particle, otherwise `0`. The
diagonal entry is what is missing to one. -/
def IsParticleWalk {n : ℕ} (P : Matrix (Triple n) (Triple n) ℝ) : Prop :=
  (∀ r, ∑ w, P r w = 1) ∧ ∀ r w, r ≠ w →
    ((∃ i j, i ≠ j ∧ r.1 i = w.1 i + 1 ∧ w.1 j = r.1 j + 1 ∧ ∀ k, k ≠ i → k ≠ j → w.1 k = r.1 k) →
      P r w = 1 / 12) ∧
    ((¬∃ i j, i ≠ j ∧ r.1 i = w.1 i + 1 ∧ w.1 j = r.1 j + 1 ∧
      ∀ k, k ≠ i → k ≠ j → w.1 k = r.1 k) → P r w = 0)

theorem transfer_eq_iff {n : ℕ} {r w : Triple n} (h : r ≠ w) (i j : Fin 3) :
    (i ≠ j ∧ transfer r i j = w) ↔ i ≠ j ∧ r.1 i = w.1 i + 1 ∧ w.1 j = r.1 j + 1 ∧
      ∀ k, k ≠ i → k ≠ j → w.1 k = r.1 k := by
  refine and_congr_right fun hij => ?_
  unfold transfer
  split_ifs with h1
  · rw [Subtype.ext_iff, funext_iff]
    constructor
    · intro e
      have ei := e i
      have ej := e j
      simp only [ite_true, hij.symm, ite_false] at ei ej
      refine ⟨by omega, ej.symm, fun k h2 h3 => ?_⟩
      have ek := e k
      simp only [h2, h3, ite_false] at ek
      exact ek.symm
    · rintro ⟨h2, h3, h4⟩ k
      dsimp only
      split_ifs with e1 e2
      · subst e1; omega
      · subst e2; omega
      · exact (h4 k e1 e2).symm
  · refine ⟨fun e => (h e).elim, fun e => (h1 ⟨hij, by omega⟩).elim⟩

theorem isParticleWalk (n : ℕ) : IsParticleWalk (particleP n) := by
  constructor
  · intro r
    simp only [particleP, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Triple n)))]
    have h (i j : Fin 3) : (∑ w, if i = j then 0 else
        1 / 12 * if transfer r i j = w then (1 : ℝ) else 0) = if i = j then 0 else 1 / 12 := by
      split_ifs <;> simp
    simp only [h, Fin.sum_univ_three]
    norm_num
  · intro r w h
    have e (i j : Fin 3) : (if i = j then 0 else
        1 / 12 * if transfer r i j = w then (1 : ℝ) else 0) =
        if i ≠ j ∧ transfer r i j = w then 1 / 12 else 0 := by
      by_cases h1 : i = j <;> by_cases h2 : transfer r i j = w <;> simp [h1, h2]
    simp only [particleP, h, ite_false, zero_add, e, transfer_eq_iff h]
    constructor
    · rintro ⟨i, j, hij⟩
      have hu (a b : Fin 3) : (a ≠ b ∧ r.1 a = w.1 a + 1 ∧ w.1 b = r.1 b + 1 ∧
          ∀ k, k ≠ a → k ≠ b → w.1 k = r.1 k) ↔ a = i ∧ b = j := by
        refine ⟨fun hab => ?_, fun hab => hab.1 ▸ hab.2 ▸ hij⟩
        constructor
        · by_contra hne
          by_cases hj : a = j
          · subst hj; omega
          · have := hij.2.2.2 a hne hj; omega
        · by_contra hne
          by_cases hi : b = i
          · subst hi; omega
          · have := hij.2.2.2 b hi hne; omega
      simp only [hu, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.mem_univ, ite_true]
    · intro hne
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun hij => hne ⟨i, j, hij⟩

theorem IsParticleWalk.eq {n : ℕ} {P : Matrix (Triple n) (Triple n) ℝ} (hP : IsParticleWalk P) :
    P = particleP n := by
  have hQ := isParticleWalk n
  have ho (r w : Triple n) (h : r ≠ w) : P r w = particleP n r w := by
    by_cases e : ∃ i j, i ≠ j ∧ r.1 i = w.1 i + 1 ∧ w.1 j = r.1 j + 1 ∧
        ∀ k, k ≠ i → k ≠ j → w.1 k = r.1 k
    · rw [(hP.2 r w h).1 e, (hQ.2 r w h).1 e]
    · rw [(hP.2 r w h).2 e, (hQ.2 r w h).2 e]
  ext r w
  by_cases h : r = w
  · subst h
    have h1 := hP.1 r
    have h2 := hQ.1 r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h1 h2
    rw [Finset.sum_congr rfl fun w hw => ho r w (Finset.ne_of_mem_erase hw).symm] at h1
    linarith
  · exact ho r w h

/-- **The bracket, written out.** For any walks as in the paper, the smallest `m` at which the worst
total variation distance is at most `1/4` satisfies the two inequalities for all large `n`. -/
theorem written_out (P : ∀ n, Matrix (Triple n) (Triple n) ℝ) (hP : ∀ n, IsParticleWalk (P n))
    (T : ℕ → ℕ) (hT : ∀ n, IsLeast {m | ∀ r : Triple n,
      1 / 2 * ∑ w, |(P n ^ m) r w - 1 / (Fintype.card (Triple n) : ℝ)| ≤ 1 / 4} (T n)) :
    (∃ c : ℝ, 0.071266462 < c ∧ c < 0.071266463 ∧
      Tendsto (fun n => (T n : ℝ) / (3 * n : ℝ) ^ 2) atTop (𝓝 c)) ∧
    ∀ᶠ n in atTop, 0.641398158 < (T n : ℝ) / (n : ℝ) ^ 2 ∧
      (T n : ℝ) / (n : ℝ) ^ 2 < 0.641398167 := by
  have h : T = particleTime := by
    funext n
    have : Nonempty (Triple n) := ⟨⟨![n, 0, 0], by simp⟩⟩
    have e : {m | ∀ r : Triple n,
        1 / 2 * ∑ w, |(P n ^ m) r w - 1 / (Fintype.card (Triple n) : ℝ)| ≤ 1 / 4} =
        {m | particleTV n m ≤ 1 / 4} := by
      ext m
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, particleTV,
        ciSup_le_iff (Set.finite_range _).bddAbove, (hP n).eq]
      simp only [one_div]
    exact (e ▸ hT n).csInf_eq.symm
  rw [h]
  exact ⟨particle_bracket, particle_eventually⟩

/-- The least `m` in `written_out` exists for every `n`. -/
theorem least_exists (n : ℕ) : IsLeast {m | ∀ r : Triple n,
    1 / 2 * ∑ w, |(particleP n ^ m) r w - 1 / (Fintype.card (Triple n) : ℝ)| ≤ 1 / 4}
    (particleTime n) := by
  have : Nonempty (Triple n) := ⟨⟨![n, 0, 0], by simp⟩⟩
  have e (m : ℕ) : (∀ r : Triple n,
      1 / 2 * ∑ w, |(particleP n ^ m) r w - 1 / (Fintype.card (Triple n) : ℝ)| ≤ 1 / 4) ↔
      particleTV n m ≤ 1 / 4 := by
    rw [particleTV, ciSup_le_iff (Set.finite_range _).bddAbove]
    simp only [one_div]
  constructor
  · rw [Set.mem_ofPred_eq, e, particleTime_eq, particleTV_eq]
    exact (tableTime_spec n).1
  · intro m hm
    exact Nat.sInf_le ((e m).1 hm)

/-- The states of `tableWalk n` are the nonnegative integer tables with the margins of the paper. -/
example (n : ℕ) (z : (tableWalk n).State) : (∀ i j, 0 ≤ cell z i j) ∧
    (∑ j, cell z 0 j = n ∧ ∑ j, cell z 1 j = 2 * n) ∧ ∀ j, ∑ i, cell z i j = n := by
  have h := cells z
  have h0 := h.2 0
  have h1 := h.2 1
  have h2 := h.2 2
  refine ⟨cell_nonneg z, ⟨?_, ?_⟩, fun j => by rw [Fin.sum_univ_two]; exact h.2 j⟩ <;>
    rw [Fin.sum_univ_three] <;> have := h.1 <;> omega

/-- Three rectangles with two signs, each with probability `1/12`. -/
example : moves.s = 3 ∧ moves.prob = 1 / 12 := by
  refine ⟨?_, prob_eq⟩
  rw [ThinMargins.tableMoveData_s]
  rfl

/-- The conversion of the two ends is exact. -/
example : (9 * 0.071266462 : ℚ) = 0.641398158 ∧ (9 * 0.071266463 : ℚ) = 0.641398167 := by
  norm_num
