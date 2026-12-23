import ReflectedFiber.Applications.ThinMargins

/-!
# Appending margins

`paper/tables.tex`, "The cost of adding a margin", and `paper/transport.tex`, "Ratios on a common
body".

* `append`: one more row and one more column with the same sum, after the existing ones.
* `addUnit`: the appended sum is one. `addRoot`: the appended sum is `⌊√L⌋`.
* `square k`: the `k × k` tables with every margin equal to `L`. `triangle`: the `2 × 3` tables with
  row sums `L, 2 L` and column sums `L, L, L`. Here `L = n + 1` for the index `n`.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.UnitMargins

open Finset Filter Topology ThinMargins

variable {r s M N : ℕ}

/-- The list `a` followed by `x`. -/
def snoc {n : ℕ} (a : Fin n → ℕ) (x : ℕ) : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) a x

@[simp] theorem snoc_castSucc {n : ℕ} (a : Fin n → ℕ) (x : ℕ) (i : Fin n) :
    snoc a x i.castSucc = a i := by simp [snoc]

@[simp] theorem snoc_last {n : ℕ} (a : Fin n → ℕ) (x : ℕ) : snoc a x (Fin.last n) = x := by
  simp [snoc]

theorem sum_snoc {n : ℕ} (a : Fin n → ℕ) (x : ℕ) : ∑ i, snoc a x i = ∑ i, a i + x := by
  simp [Fin.sum_univ_castSucc]

/-- The scaled limits after a sublinear margin is appended. -/
private theorem snoc_lim {n p : ℕ} (hpn : p ≤ n) {L : ℕ → ℕ} {a : ℕ → Fin n → ℕ} {α : Fin p → ℝ}
    (ha : ∀ i : Fin n, Tendsto (fun k => (a k i : ℝ) / L k) atTop
      (𝓝 (if h : i.1 < p then α ⟨i.1, h⟩ else 0))) {x : ℕ → ℕ}
    (hx : Tendsto (fun k => (x k : ℝ) / L k) atTop (𝓝 0)) (i : Fin (n + 1)) :
    Tendsto (fun k => (snoc (a k) (x k) i : ℝ) / L k) atTop
      (𝓝 (if h : i.1 < p then α ⟨i.1, h⟩ else 0)) := by
  induction i using Fin.lastCases with
  | last => simpa [Nat.not_lt.2 hpn] using hx
  | cast i => simpa using ha i

/-- The scale tends to infinity, so constants are sublinear. -/
theorem const_sublinear {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (c : ℝ) :
    Tendsto (fun k => c / (L k : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)

theorem sqrt_sublinear {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun k => ((L k).sqrt : ℝ) / L k) atTop (𝓝 0) := by
  have h : Tendsto (fun k => (√(L k : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL)).inv_tendsto_atTop
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  rw [← Real.sqrt_div_self]
  exact div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg _)

theorem tendsto_sqrt {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun k => (L k).sqrt) atTop atTop :=
  (tendsto_atTop.2 fun b => (eventually_ge_atTop (b * b)).mono fun _ h => Nat.le_sqrt.2 h).comp hL

variable (d : ThinMarginData r M M s N N)

/-- **An extra row and column of sum one**, for a table all of whose margins diverge. -/
def addUnit : ThinMarginData r M (M + 1) s N (N + 1) where
  hr := d.hr
  hrM := d.hrM
  hMR := M.le_succ
  hs := d.hs
  hsN := d.hsN
  hNS := N.le_succ
  scale := d.scale
  scale_pos := d.scale_pos
  tendsto_scale := d.tendsto_scale
  rowSum k := snoc (d.rowSum k) 1
  colSum k := snoc (d.colSum k) 1
  total_eq k := by rw [sum_snoc, sum_snoc, d.total_eq]
  α := d.α
  β := d.β
  α_pos := d.α_pos
  β_pos := d.β_pos
  row_lim := snoc_lim d.hrM d.row_lim (by simpa using const_sublinear d.tendsto_scale 1)
  col_lim := snoc_lim d.hsN d.col_lim (by simpa using const_sublinear d.tendsto_scale 1)
  row_div i hi := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_of_lt (show i < Fin.last M from hi))
    simpa using d.row_div i i.2
  col_div j hj := by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_of_lt (show j < Fin.last N from hj))
    simpa using d.col_div j j.2
  rowBound _ := 1
  colBound _ := 1
  row_fixed i hi k := by
    obtain rfl : i = Fin.last M := Fin.ext (by have := i.2; simp; omega)
    simp
  col_fixed j hj k := by
    obtain rfl : j = Fin.last N := Fin.ext (by have := j.2; simp; omega)
    simp

/-- An extra row and column of sum `⌊√L⌋`. All margins still diverge. -/
def addRoot : ThinMarginData r (M + 1) (M + 1) s (N + 1) (N + 1) where
  hr := d.hr
  hrM := d.hrM.trans M.le_succ
  hMR := le_rfl
  hs := d.hs
  hsN := d.hsN.trans N.le_succ
  hNS := le_rfl
  scale := d.scale
  scale_pos := d.scale_pos
  tendsto_scale := d.tendsto_scale
  rowSum k := snoc (d.rowSum k) (d.scale k).sqrt
  colSum k := snoc (d.colSum k) (d.scale k).sqrt
  total_eq k := by rw [sum_snoc, sum_snoc, d.total_eq]
  α := d.α
  β := d.β
  α_pos := d.α_pos
  β_pos := d.β_pos
  row_lim := snoc_lim d.hrM d.row_lim (sqrt_sublinear d.tendsto_scale)
  col_lim := snoc_lim d.hsN d.col_lim (sqrt_sublinear d.tendsto_scale)
  row_div i _ := by
    induction i using Fin.lastCases with
    | last => simpa using tendsto_sqrt d.tendsto_scale
    | cast i => simpa using d.row_div i i.2
  col_div j _ := by
    induction j using Fin.lastCases with
    | last => simpa using tendsto_sqrt d.tendsto_scale
    | cast j => simpa using d.col_div j j.2
  rowBound _ := 0
  colBound _ := 0
  row_fixed i hi := absurd i.2 (Nat.not_lt.2 hi)
  col_fixed j hj := absurd j.2 (Nat.not_lt.2 hj)

/-- Tables whose margins are fixed positive multiples `a i L`, `b j L` of `L = 1, 2, …`. -/
def dilated (hr : 2 ≤ r) (hs : 2 ≤ s) (a : Fin r → ℕ) (b : Fin s → ℕ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (h : ∑ j, b j = ∑ i, a i) : ThinMarginData r r r s s s where
  hr := hr
  hrM := le_rfl
  hMR := le_rfl
  hs := hs
  hsN := le_rfl
  hNS := le_rfl
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  rowSum k i := a i * (k + 1)
  colSum k j := b j * (k + 1)
  total_eq k := by rw [← sum_mul, ← sum_mul, h]
  α i := a i
  β j := b j
  α_pos i := Nat.cast_pos.2 (ha i)
  β_pos j := Nat.cast_pos.2 (hb j)
  row_lim i := by
    simp only [i.2, dite_true]
    refine tendsto_const_nhds.congr fun k => ?_
    push_cast
    field_simp
  col_lim j := by
    simp only [j.2, dite_true]
    refine tendsto_const_nhds.congr fun k => ?_
    push_cast
    field_simp
  row_div i _ := (tendsto_add_atTop_nat 1).const_mul_atTop' (ha i)
  col_div j _ := (tendsto_add_atTop_nat 1).const_mul_atTop' (hb j)
  rowBound _ := 0
  colBound _ := 0
  row_fixed i hi := absurd i.2 (Nat.not_lt.2 hi)
  col_fixed j hj := absurd j.2 (Nat.not_lt.2 hj)

/-- The `k × k` tables with every margin equal to `L`, `L = 1, 2, …`. -/
def square (k : ℕ) (hk : 2 ≤ k) : ThinMarginData k k k k k k :=
  dilated hk hk (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) rfl

/-- The `2 × 3` tables with row sums `L, 2 L` and column sums `L, L, L`, `L = 1, 2, …`. -/
def triangle : ThinMarginData 2 2 2 3 3 3 :=
  dilated le_rfl (by norm_num) ![1, 2] (fun _ => 1) (fun i => by fin_cases i <;> simp)
    (fun _ => one_pos) (by simp)

end ReflectedFiber.UnitMargins
