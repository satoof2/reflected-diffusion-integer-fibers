import ReflectedFiber.Applications.UniformOrder
import FiberMix.Multi
import FiberMix.Hierarchy

/-! Higher-order tables, families.tex Ch. 12 (co:three, rare labels, two-way margins,
hierarchical specifications) and benchmarks.tex Ch. 42 §§4–7. -/

noncomputable section
namespace ReflectedFiber.HigherMargins
open FiberMix Finset Module

/-! ### Transport of UniformOrder to arbitrary finite index types -/

section Transport

private theorem fin_order {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Moves A) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ T : Slice A B, Times T.P (T.D : ℝ) a b d₀ := by
  obtain ⟨a, b, d₀, ha, hb, hd₀, h⟩ := UniformOrder.uniform_order (MoveData.ofMoves A B)
  refine ⟨a, b, d₀, ha, hb, hd₀, fun T => ?_⟩
  let S := SingleFiber.ofSlice (D := MoveData.ofMoves A B) T
  have hS : 1 < S.card := SingleFiber.one_lt_card_ofSlice (D := MoveData.ofMoves A B) T
  have hD : (S.width : ℝ) = (T.D : ℝ) :=
    congrArg (Nat.cast (R := ℝ)) (SingleFiber.width_slice hS).symm
  refine ⟨?_, fun hge ε hε0 hεq => ?_⟩
  · refine ⟨_, (S.hit_slice_P hS (by norm_num : (0 : ℝ) < 1 / 4)).2 rfl, ?_⟩
    simpa [hD] using (h S hS).2.1
  · refine ⟨_, (S.hit_slice_P hS hε0).2 rfl, ?_⟩
    rw [← hD] at hge ⊢
    exact (h S hS).2.2 hge ε hε0 hεq

variable {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix Y X ℤ}
  (B : Moves A) {m n : ℕ} (e : Fin n ≃ X) (f : Fin m ≃ Y)

private def vec (v : X → ℤ) : Fin n → ℤ := v ∘ e

omit [Fintype X] in
private theorem inj : Function.Injective (vec e) :=
  fun _ _ h => funext (e.surjective.forall.mpr (congrFun h))

private def mat (A : Matrix Y X ℤ) := A.submatrix f e

omit [Fintype Y] in
private theorem mul (v : X → ℤ) :
    (mat e f A).mulVec (vec e v) = vec f (A.mulVec v) := by
  funext i
  exact e.sum_comp (fun j => A (f i) j * v j)

private def moves : Moves (mat e f A) := by
  classical
  refine ⟨B.val.image (vec e), B.property.1.image _, ?_⟩
  intro g hg
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hg
  obtain ⟨hn, hk, hs⟩ := B.property.2 v hv
  refine ⟨fun h => hn (inj e (a₂ := 0) h), by rw [mul, hk]; rfl, ?_⟩
  intro h
  obtain ⟨w, hw, he⟩ := mem_image.mp h
  exact hs ((show w = -v from inj e he) ▸ hw)

private def states (b : Y → ℤ) : State A b ≃ State (mat e f A) (vec f b) :=
  Equiv.ofBijective (fun x => ⟨vec e x.val, fun i => x.property.1 (e i),
    by rw [mul, x.property.2]⟩) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (inj e (congrArg Subtype.val h))
    · intro y
      have hy : vec e (y.val ∘ e.symm) = y.val := funext fun i => by simp [vec]
      exact ⟨⟨y.val ∘ e.symm, fun i => y.property.1 (e.symm i),
        inj f (by rw [← mul (A := A) e f (y.val ∘ e.symm), hy, y.property.2])⟩, Subtype.ext hy⟩

omit [Fintype Y] in
private theorem adj {b : Y → ℤ} (x y : State A b) :
    Adj (moves B e f) (states e f b x) (states e f b y) ↔ Adj B x y := by
  classical
  simp only [Adj, mem_signed]
  change vec e (y.val - x.val) ∈ B.val.image (vec e) ∨
    vec e (-(y.val - x.val)) ∈ B.val.image (vec e) ↔ _
  simp only [Finset.mem_image, (inj e).eq_iff, exists_eq_right]

private theorem order (A : Matrix Y X ℤ) (B : Moves A) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ T : Slice A B, Times T.P (T.D : ℝ) a b d₀ := by
  classical
  let u := (Fintype.equivFin X).symm
  let v := (Fintype.equivFin Y).symm
  let C := moves B u v
  obtain ⟨a, b, d₀, ha, hb, hd₀, h⟩ := fin_order _ C
  refine ⟨a, b, d₀, ha, hb, hd₀, fun T => ?_⟩
  let E := states (A := A) u v T.b
  let G : graph A B T.b ≃g graph _ C (vec v T.b) :=
    ⟨E, by intro x y; rw [graph_adj, graph_adj]; exact adj B u v x y⟩
  let : Finite (State (mat u v A) (vec v T.b)) := Finite.of_equiv _ E
  let U : Slice _ C := ⟨_, Finite.of_equiv _ E, E.symm.nontrivial, G.connected_iff.mp T.connected⟩
  have hw : U.D = T.D := by
    apply le_antisymm
    · apply (width_le_iff _ _ _).2
      intro x _ y _ i
      obtain ⟨x, rfl⟩ := E.surjective x
      obtain ⟨y, rfl⟩ := E.surjective y
      exact natAbs_le_D x y (u i)
    · apply (width_le_iff _ _ _).2
      intro x _ y _ i
      obtain ⟨i, rfl⟩ := u.surjective i
      exact natAbs_le_D (E x) (E y) i
  have M : ModelEquiv T.P U.P := ModelEquiv.of_offDiag E fun x y hxy => by
    have hn := E.injective.ne hxy
    change P C _ (E x) (E y) = P B _ x y
    by_cases ha' : Adj B x y
    · rw [P_of_adj ((adj B u v x y).2 ha'), P_of_adj ha']
      have hc : C.val.card = B.val.card := card_image_of_injective _ (inj u)
      rw [hc]
    · unfold P
      rw [P_w_apply, P_w_apply, ite_eq_right hn, ite_eq_right hxy,
        K_w_of_not_adj _ hn (mt (adj B u v x y).1 ha'), K_w_of_not_adj _ hxy ha']
  have : Nonempty (State (mat u v A) U.b) := U.nontrivial.to_nonempty
  exact (M.times_iff _ _ _ _).mp (hw ▸ h U)

end Transport

/-! ### General k-way one-way margins (benchmarks.tex §§4–5) -/

section OneWayGeneral

/-- Cell range and separate attainability for k-way tables with fixed one-way margins. -/
theorem oneWayEndpoints {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    {Lv : K → Type} [∀ a, Fintype (Lv a)] [∀ a, DecidableEq (Lv a)]
    {m : ∀ a, Lv a → ℕ} {N : ℕ} (hm : ∀ a, ∑ ℓ, m a ℓ = N) (c : ∀ a, Lv a) :
    (∀ x : State (OneWay.marginMat Lv) (OneWay.marginVec m),
        OneWay.cellLower m N c ≤ x.val c ∧ x.val c ≤ OneWay.cellUpper m c) ∧
      (∃ x : State (OneWay.marginMat Lv) (OneWay.marginVec m),
        x.val c = OneWay.cellLower m N c) ∧
      (∃ x : State (OneWay.marginMat Lv) (OneWay.marginVec m),
        x.val c = OneWay.cellUpper m c) :=
  OneWay.cell_range hm c

/-- Width, connectivity, and uniform mixing time for general k-way one-way margins via 41. -/
theorem oneWay (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
    (Lv : K → Type) [∀ a, Fintype (Lv a)] [∀ a, DecidableEq (Lv a)] [∀ a, Nonempty (Lv a)]
    (hrep : (OneWay.swapRep Lv).Nonempty) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ (N : ℕ) (m : ∀ a, Lv a → ℕ) (hm : ∀ a, ∑ ℓ, m a ℓ = N),
        haveI : Finite (State (OneWay.marginMat Lv) (OneWay.marginVec m)) := finite_oneWay hm
        D (OneWay.marginMat Lv) (OneWay.marginVec m) = oneWayWidth m N ∧
        (graph (OneWay.marginMat Lv) (OneWay.swapMoves hrep) (OneWay.marginVec m)).Connected ∧
        ∀ hM : 1 < Fintype.card (State (OneWay.marginMat Lv) (OneWay.marginVec m)),
          Times (oneWaySlice hrep hm hM).P (oneWayWidth m N : ℝ) a b d₀ := by
  obtain ⟨a, b, d₀, ha, hb, hd₀, H⟩ := order (OneWay.marginMat Lv) (OneWay.swapMoves hrep)
  refine ⟨a, b, d₀, ha, hb, hd₀, fun N m hm => ?_⟩
  have : Finite (State (OneWay.marginMat Lv) (OneWay.marginVec m)) := finite_oneWay hm
  have : Nonempty (State (OneWay.marginMat Lv) (OneWay.marginVec m)) := nonempty_oneWay hm
  refine ⟨oneWay_D_eq_width hm, ⟨OneWay.swapMoves_preconnected hrep _⟩, fun hM => ?_⟩
  have hD : (oneWaySlice hrep hm hM).D = oneWayWidth m N := oneWay_D_eq_width hm
  simpa [hD] using H (oneWaySlice hrep hm hM)

end OneWayGeneral

/-! ### Explicit three-way tables with one-way margins (families.tex co:three) -/

section ThreeWay

/-- The three axis level sets `I, J, K` packaged over `Fin 3`. -/
abbrev ThreeLv (I J K : Type) : Fin 3 → Type
  | ⟨0, _⟩ => I
  | ⟨1, _⟩ => J
  | ⟨2, _⟩ => K

instance (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :
    ∀ t : Fin 3, Fintype (ThreeLv I J K t)
  | ⟨0, _⟩ => ‹Fintype I›
  | ⟨1, _⟩ => ‹Fintype J›
  | ⟨2, _⟩ => ‹Fintype K›

instance (I J K : Type) [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    ∀ t : Fin 3, DecidableEq (ThreeLv I J K t)
  | ⟨0, _⟩ => ‹DecidableEq I›
  | ⟨1, _⟩ => ‹DecidableEq J›
  | ⟨2, _⟩ => ‹DecidableEq K›

instance (I J K : Type) [Nonempty I] [Nonempty J] [Nonempty K] :
    ∀ t : Fin 3, Nonempty (ThreeLv I J K t)
  | ⟨0, _⟩ => ‹Nonempty I›
  | ⟨1, _⟩ => ‹Nonempty J›
  | ⟨2, _⟩ => ‹Nonempty K›

/-- Three one-way margin vectors `a, b, c` packaged over `Fin 3`. -/
def threeMargins {I J K : Type} (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) :
    ∀ t : Fin 3, ThreeLv I J K t → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Package `(i, j, k)` as a cell `∀ t : Fin 3, ThreeLv I J K t`. -/
def threeCell {I J K : Type} (i : I) (j : J) (k : K) : ∀ t : Fin 3, ThreeLv I J K t
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

/-- Upper Fréchet endpoint `U_{ijk} = min(a_i, b_j, c_k)`. -/
def threeUpper {I J K : Type} (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (i : I) (j : J) (k : K) : ℕ :=
  min (min (a i) (b j)) (c k)

/-- Lower Fréchet endpoint `L_{ijk} = (a_i + b_j + c_k - 2N)_+`. -/
def threeLower {I J K : Type} (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (N : ℕ)
    (i : I) (j : J) (k : K) : ℕ :=
  a i + b j + c k - 2 * N

/-- Largest coordinate range `W = max_{ijk} (U_{ijk} - L_{ijk})`. -/
def threeWidth {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (N : ℕ) : ℕ :=
  univ.sup fun p : I × J × K =>
    threeUpper a b c p.1 p.2.1 p.2.2 - threeLower a b c N p.1 p.2.1 p.2.2

theorem threeMargins_sum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {a : I → ℕ} {b : J → ℕ} {c : K → ℕ} {N : ℕ}
    (ha : ∑ i, a i = N) (hb : ∑ j, b j = N) (hc : ∑ k, c k = N) :
    ∀ t : Fin 3, ∑ ℓ, threeMargins a b c t ℓ = N
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb
  | ⟨2, _⟩ => hc

theorem cellUpper_threeMargins {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (i : I) (j : J) (k : K) :
    OneWay.cellUpper (threeMargins a b c) (threeCell i j k) = threeUpper a b c i j k := by
  unfold OneWay.cellUpper threeUpper
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) ?_
    · exact Finset.inf'_le (f := fun t : Fin 3 => threeMargins a b c t (threeCell i j k t))
        (mem_univ (0 : Fin 3))
    · exact Finset.inf'_le (f := fun t : Fin 3 => threeMargins a b c t (threeCell i j k t))
        (mem_univ (1 : Fin 3))
    · exact Finset.inf'_le (f := fun t : Fin 3 => threeMargins a b c t (threeCell i j k t))
        (mem_univ (2 : Fin 3))
  · refine Finset.le_inf' _ _ fun t _ => ?_
    fin_cases t
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _

theorem cellLower_threeMargins {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (N : ℕ) (i : I) (j : J) (k : K) :
    OneWay.cellLower (threeMargins a b c) N (threeCell i j k) = (threeLower a b c N i j k : ℤ) := by
  simp only [OneWay.cellLower, Fin.sum_univ_three, Fintype.card_fin, threeLower]
  change max (0 : ℤ) ((a i : ℤ) + (b j : ℤ) + (c k : ℤ) - ((3 : ℤ) - 1) * (N : ℤ)) = _
  omega

theorem oneWayWidth_threeMargins {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (N : ℕ) :
    oneWayWidth (threeMargins a b c) N = threeWidth a b c N := by
  unfold oneWayWidth threeWidth
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    have hp : p = threeCell (p 0) (p 1) (p 2) := by
      funext t; fin_cases t <;> rfl
    rw [hp, cellUpper_threeMargins, cellLower_threeMargins]
    have hle : ((threeUpper a b c (p 0) (p 1) (p 2) : ℤ) -
        (threeLower a b c N (p 0) (p 1) (p 2) : ℤ)).toNat =
        threeUpper a b c (p 0) (p 1) (p 2) - threeLower a b c N (p 0) (p 1) (p 2) := by omega
    rw [hle]
    exact Finset.le_sup (f := fun q : I × J × K =>
      threeUpper a b c q.1 q.2.1 q.2.2 - threeLower a b c N q.1 q.2.1 q.2.2)
      (mem_univ (p 0, p 1, p 2))
  · refine Finset.sup_le fun q _ => ?_
    have hle := Finset.le_sup (f := fun p : ∀ t : Fin 3, ThreeLv I J K t =>
      ((OneWay.cellUpper (threeMargins a b c) p : ℤ) -
        OneWay.cellLower (threeMargins a b c) N p).toNat)
      (mem_univ (threeCell q.1 q.2.1 q.2.2))
    rw [cellUpper_threeMargins, cellLower_threeMargins] at hle
    omega

/-- Explicit Fréchet endpoints for `co:three`: `L_{ijk} = (a_i + b_j + c_k - 2N)_+` and
`U_{ijk} = min(a_i, b_j, c_k)`, both attained separately. -/
theorem threeWayEndpoints {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {a : I → ℕ} {b : J → ℕ} {c : K → ℕ} {N : ℕ}
    (ha : ∑ i, a i = N) (hb : ∑ j, b j = N) (hc : ∑ k, c k = N) (i : I) (j : J) (k : K) :
    (∀ x : State (OneWay.marginMat (ThreeLv I J K)) (OneWay.marginVec (threeMargins a b c)),
        (threeLower a b c N i j k : ℤ) ≤ x.val (threeCell i j k) ∧
        x.val (threeCell i j k) ≤ (threeUpper a b c i j k : ℤ)) ∧
      (∃ x : State (OneWay.marginMat (ThreeLv I J K)) (OneWay.marginVec (threeMargins a b c)),
        x.val (threeCell i j k) = (threeLower a b c N i j k : ℤ)) ∧
      (∃ x : State (OneWay.marginMat (ThreeLv I J K)) (OneWay.marginVec (threeMargins a b c)),
        x.val (threeCell i j k) = (threeUpper a b c i j k : ℤ)) := by
  simpa only [cellLower_threeMargins, cellUpper_threeMargins] using
    oneWayEndpoints (threeMargins_sum ha hb hc) (threeCell i j k)

/-- `co:three` (families.tex L112–123): for fixed dimensions `I, J, K` with at least two
nontrivial axes, `D = W = max_{ijk} (U_{ijk} - L_{ijk})`, the single-label exchange graph is
connected, and the exchange walk mixes in `Θ(W^2)` at fixed precision `1/4` (and `Θ(W^2 log(1/ε))`
for `d₀ ≤ W`, `0 < ε ≤ 1/4`) on every nontrivial fiber, proved from 41 (`UniformOrder`). -/
theorem threeWay (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nontrivial I] [Nontrivial J] :
    let hrep : (OneWay.swapRep (ThreeLv I J K)).Nonempty :=
      swapRep_nonempty_of_two_nontrivial (Lv := ThreeLv I J K) (a := (0 : Fin 3)) (b := 1) (by decide)
    ∃ c₀ C₀ d₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < d₀ ∧
      ∀ (N : ℕ) (a : I → ℕ) (b : J → ℕ) (c : K → ℕ)
        (ha : ∑ i, a i = N) (hb : ∑ j, b j = N) (hc : ∑ k, c k = N),
        haveI : Finite (State (OneWay.marginMat (ThreeLv I J K))
            (OneWay.marginVec (threeMargins a b c))) :=
          finite_oneWay (threeMargins_sum ha hb hc)
        D (OneWay.marginMat (ThreeLv I J K)) (OneWay.marginVec (threeMargins a b c)) =
          threeWidth a b c N ∧
        (graph (OneWay.marginMat (ThreeLv I J K)) (OneWay.swapMoves hrep)
          (OneWay.marginVec (threeMargins a b c))).Connected ∧
        ∀ hM : 1 < Fintype.card (State (OneWay.marginMat (ThreeLv I J K))
            (OneWay.marginVec (threeMargins a b c))),
          Times (oneWaySlice hrep (threeMargins_sum ha hb hc) hM).P
            (threeWidth a b c N : ℝ) c₀ C₀ d₀ := by
  intro hrep
  obtain ⟨c₀, C₀, d₀, hc₀, hC₀, hd₀, H⟩ := oneWay (Fin 3) (ThreeLv I J K) hrep
  refine ⟨c₀, C₀, d₀, hc₀, hC₀, hd₀, fun N a b c ha hb hc => ?_⟩
  simpa only [oneWayWidth_threeMargins] using H N (threeMargins a b c) (threeMargins_sum ha hb hc)

end ThreeWay

/-! ### Rare labels example (families.tex L131–141) -/

section RareLabels

/-- Binary `2 × 2 × 2` with counts `(H, n)` on each axis (`H ≥ 2n`, `N = H + n`):
the common cell `(0,0,0)` has range `[H - 2n, H]` and the fiber width is `D = 2n`. -/
theorem rareLabelsThreeWay {H n : ℕ} (hHn : 2 * n ≤ H) :
    let m : Fin 2 → ℕ := fun ℓ => if ℓ = 0 then H else n
    have hm : ∀ t : Fin 3, ∑ ℓ, threeMargins m m m t ℓ = H + n :=
      threeMargins_sum (by simp [m, Fin.sum_univ_two]) (by simp [m, Fin.sum_univ_two])
        (by simp [m, Fin.sum_univ_two])
    haveI : Finite (State (OneWay.marginMat (ThreeLv (Fin 2) (Fin 2) (Fin 2)))
        (OneWay.marginVec (threeMargins m m m))) := finite_oneWay hm
    threeLower m m m (H + n) 0 0 0 = H - 2 * n ∧
    threeUpper m m m 0 0 0 = H ∧
    threeWidth m m m (H + n) = 2 * n ∧
    D (OneWay.marginMat (ThreeLv (Fin 2) (Fin 2) (Fin 2)))
      (OneWay.marginVec (threeMargins m m m)) = 2 * n := by
  intro m hm
  have : Finite (State (OneWay.marginMat (ThreeLv (Fin 2) (Fin 2) (Fin 2)))
      (OneWay.marginVec (threeMargins m m m))) := finite_oneWay hm
  have hW : threeWidth m m m (H + n) = 2 * n := by
    apply le_antisymm
    · refine Finset.sup_le fun ⟨i, j, k⟩ _ => ?_
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [threeUpper, threeLower, m] <;> omega
    · have h0 : threeUpper m m m 0 0 0 - threeLower m m m (H + n) 0 0 0 ≤
          threeWidth m m m (H + n) :=
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 × Fin 2 =>
          threeUpper m m m p.1 p.2.1 p.2.2 - threeLower m m m (H + n) p.1 p.2.1 p.2.2)
          (mem_univ ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)))
      have h0' : threeUpper m m m 0 0 0 - threeLower m m m (H + n) 0 0 0 = 2 * n := by
        simp [threeUpper, threeLower, m]; omega
      omega
  refine ⟨by simp [threeLower, m]; omega, by simp [threeUpper, m], hW, ?_⟩
  rw [oneWay_D_eq_width hm, oneWayWidth_threeMargins, hW]

end RareLabels

/-! ### Labeled assignment law vs. uniform table walk (families.tex L125–127, L141, L188–193) -/

section LabeledVsUniform

/-- The exchange walk `S.P` is symmetric (hence stationary for the uniform distribution on tables)
and its off-diagonal transition probabilities depend only on the fixed move list cardinality,
not on the current table counts. -/
theorem exchangeWalk_uniform_and_count_independent {K : Type} [Fintype K] [DecidableEq K]
    [Nonempty K] {Lv : K → Type} [∀ a, Fintype (Lv a)] [∀ a, DecidableEq (Lv a)]
    [∀ a, Nonempty (Lv a)] (hrep : (OneWay.swapRep Lv).Nonempty)
    {m : ∀ a, Lv a → ℕ} {N : ℕ} (hm : ∀ a, ∑ ℓ, m a ℓ = N)
    [Finite (State (OneWay.marginMat Lv) (OneWay.marginVec m))]
    (hM : 1 < Fintype.card (State (OneWay.marginMat Lv) (OneWay.marginVec m))) :
    let S := oneWaySlice hrep hm hM
    (∀ x y, S.P x y = S.P y x) ∧
    (∀ y, ∑ x, uniform x * S.P x y = uniform y) ∧
    (∀ x y, Adj (OneWay.swapMoves hrep) x y →
      S.P x y = 1 / (4 * ((OneWay.swapRep Lv).card : ℝ))) := by
  intro S
  refine ⟨fun x y => S.P.symm x y, fun y => ?_, fun x y hadj => P_of_adj hadj⟩
  have hconst : ∀ x, uniform x * S.P x y = uniform y * S.P y x := fun x => by
    rw [S.P.symm x y]; rfl
  simp_rw [hconst, ← Finset.mul_sum, S.P.row_sum y, mul_one]

private theorem tableOf_comp_perm {N : ℕ} (ps : ∀ _ : Fin 3, Fin N → Fin 2)
    (τ : Equiv.Perm (Fin N)) :
    OneWay.tableOf (fun a i => ps a (τ i)) = OneWay.tableOf ps := by
  funext c
  simp only [OneWay.tableOf, count]
  congr 1
  exact Finset.card_bij (fun i _ => τ i)
    (fun i hi => by
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, hi.2⟩)
    (fun _ _ _ _ h => τ.injective h)
    (fun j hj => by
      rw [mem_filter] at hj
      refine ⟨τ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, τ.apply_symm_apply j⟩
      change assemble ps (τ (τ.symm j)) = c
      rw [τ.apply_symm_apply]
      exact hj.2)

/-- On `2 × 2 × 2` with one-way margins `(2, 1)` on each axis (`N = 3`), two feasible tables
`x₁, x₂` in the same fiber have `3` and `6` label assignments respectively (`3 ≠ 6`).
Thus the uniform law on label assignments pushes forward to a non-uniform (multinomial) law on
tables, distinct from the uniform table stationary distribution of the exchange walk. -/
theorem labeled_assignment_not_uniform_on_tables :
    let Lv : Fin 3 → Type := fun _ => Fin 2
    let m : ∀ _ : Fin 3, Fin 2 → ℕ := fun _ ℓ => if ℓ = 0 then 2 else 1
    ∃ x₁ x₂ : State (OneWay.marginMat Lv) (OneWay.marginVec m),
      (univ.filter fun ps : ∀ _ : Fin 3, Fin 3 → Fin 2 => OneWay.tableOf ps = x₁.val).card = 3 ∧
      (univ.filter fun ps : ∀ _ : Fin 3, Fin 3 → Fin 2 => OneWay.tableOf ps = x₂.val).card = 6 ∧
      (univ.filter fun ps : ∀ _ : Fin 3, Fin 3 → Fin 2 => OneWay.tableOf ps = x₁.val).card ≠
      (univ.filter fun ps : ∀ _ : Fin 3, Fin 3 → Fin 2 => OneWay.tableOf ps = x₂.val).card := by
  intro Lv m
  let ps₁ : ∀ _ : Fin 3, Fin 3 → Fin 2 := fun _ i => if i = 0 then 1 else 0
  let ps₂ : ∀ _ : Fin 3, Fin 3 → Fin 2 := fun a i => if i = a then 1 else 0
  have hm₁ : (OneWay.marginMat Lv).mulVec (OneWay.tableOf ps₁) = OneWay.marginVec m := by
    funext ⟨a, ℓ⟩
    rw [OneWay.marginMat_mulVec_tableOf]
    fin_cases a <;> fin_cases ℓ <;> decide
  have hm₂ : (OneWay.marginMat Lv).mulVec (OneWay.tableOf ps₂) = OneWay.marginVec m := by
    funext ⟨a, ℓ⟩
    rw [OneWay.marginMat_mulVec_tableOf]
    fin_cases a <;> fin_cases ℓ <;> decide
  let x₁ : State (OneWay.marginMat Lv) (OneWay.marginVec m) :=
    ⟨OneWay.tableOf ps₁, OneWay.tableOf_nonneg ps₁, hm₁⟩
  let x₂ : State (OneWay.marginMat Lv) (OneWay.marginVec m) :=
    ⟨OneWay.tableOf ps₂, OneWay.tableOf_nonneg ps₂, hm₂⟩
  have h1 : (univ.filter fun ps : ∀ _ : Fin 3, Fin 3 → Fin 2 =>
      OneWay.tableOf ps = x₁.val).card = 3 := by
    let e : Fin 3 ≃ {ps : ∀ _ : Fin 3, Fin 3 → Fin 2 // OneWay.tableOf ps = x₁.val} :=
      Equiv.ofBijective
        (fun i₀ => ⟨fun _ i => if i = i₀ then 1 else 0, by
          have hfun : (fun (_ : Fin 3) (i : Fin 3) => if i = i₀ then (1 : Fin 2) else 0) =
              fun a i => ps₁ a (Equiv.swap (0 : Fin 3) i₀ i) := by
            funext _ i
            simp only [ps₁]
            by_cases hi : i = i₀
            · subst hi; simp
            · have hne : Equiv.swap (0 : Fin 3) i₀ i ≠ 0 := by
                intro h
                exact hi (by simpa using congrArg (Equiv.swap (0 : Fin 3) i₀) h)
              simp [hi, hne]
          rw [hfun]
          exact tableOf_comp_perm ps₁ (Equiv.swap 0 i₀)⟩) <| by
        constructor
        · intro i j hij
          have h := congrFun (congrFun (congrArg Subtype.val hij) 0) i
          simp only [↓reduceIte] at h
          by_contra hne
          rw [ite_eq_right hne] at h
          exact absurd h (by decide)
        · rintro ⟨ps, hps⟩
          have h111 : OneWay.tableOf ps (fun _ => 1) = 1 := by
            rw [hps]; change OneWay.tableOf ps₁ (fun _ => 1) = 1; decide
          have hcard : (univ.filter fun i : Fin 3 => assemble ps i = fun _ => 1).card = 1 := by
            simp only [OneWay.tableOf, count] at h111; omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
          have hi₀_in : i₀ ∈ univ.filter (fun i : Fin 3 => assemble ps i = fun _ => 1) := by
            rw [hi₀]; exact mem_singleton_self i₀
          have hi₀_mem : assemble ps i₀ = fun _ => 1 := (mem_filter.mp hi₀_in).2
          have h000 : OneWay.tableOf ps (fun _ => 0) = 2 := by
            rw [hps]; change OneWay.tableOf ps₁ (fun _ => 0) = 2; decide
          have hcard0 : (univ.filter fun i : Fin 3 => assemble ps i = fun _ => 0).card = 2 := by
            simp only [OneWay.tableOf, count] at h000; omega
          have hdisj : Disjoint (univ.filter fun i : Fin 3 => assemble ps i = fun _ => 1)
              (univ.filter fun i : Fin 3 => assemble ps i = fun _ => 0) := by
            rw [Finset.disjoint_left]
            intro i h1' h0'
            have e1 := congrFun (mem_filter.mp h1').2 0
            have e0 := congrFun (mem_filter.mp h0').2 0
            exact absurd (e1.symm.trans e0) (by decide)
          have hunion : (univ.filter fun i : Fin 3 => assemble ps i = fun _ => 1) ∪
              (univ.filter fun i : Fin 3 => assemble ps i = fun _ => 0) = univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_union_of_disjoint hdisj, hcard, hcard0]
            rfl
          refine ⟨i₀, Subtype.ext ?_⟩
          funext a i
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte]
            exact (congrFun hi₀_mem a).symm
          · simp only [ite_eq_right hi]
            have hmem : i ∈ (univ.filter fun j : Fin 3 => assemble ps j = fun _ => 1) ∪
                (univ.filter fun j : Fin 3 => assemble ps j = fun _ => 0) := by
              rw [hunion]; exact mem_univ i
            rcases mem_union.mp hmem with h1' | h0'
            · rw [hi₀, mem_singleton] at h1'; exact absurd h1' hi
            · exact (congrFun (mem_filter.mp h0').2 a).symm
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_subtype] using hcard.symm
  have h2 : (univ.filter fun ps : ∀ _ : Fin 3, Fin 3 → Fin 2 =>
      OneWay.tableOf ps = x₂.val).card = 6 := by
    let e : Equiv.Perm (Fin 3) ≃ {ps : ∀ _ : Fin 3, Fin 3 → Fin 2 // OneWay.tableOf ps = x₂.val} :=
      Equiv.ofBijective
        (fun σ => ⟨fun a i => if i = σ a then 1 else 0, by
          have hfun : (fun a i => if i = σ a then (1 : Fin 2) else 0) =
              fun a i => ps₂ a (σ.symm i) := by
            funext a i
            simp only [ps₂]
            by_cases hi : i = σ a
            · subst hi; simp
            · have hne : σ.symm i ≠ a := fun h => hi (by rw [← h, σ.apply_symm_apply])
              simp [hi, hne]
          rw [hfun]
          exact tableOf_comp_perm ps₂ σ.symm⟩) <| by
        constructor
        · intro σ τ hστ
          refine Equiv.ext fun a => ?_
          have h := congrFun (congrFun (congrArg Subtype.val hστ) a) (σ a)
          simp only [↓reduceIte] at h
          by_contra hne
          rw [ite_eq_right hne] at h
          exact absurd h (by decide)
        · rintro ⟨ps, hps⟩
          have hunit : ∀ a : Fin 3, ∃! i : Fin 3, assemble ps i = fun b => if b = a then 1 else 0 := by
            intro a
            have hc : OneWay.tableOf ps (fun b => if b = a then 1 else 0) = 1 := by
              rw [hps]
              change OneWay.tableOf ps₂ (fun b => if b = a then 1 else 0) = 1
              fin_cases a <;> decide
            have hcard : (univ.filter fun i : Fin 3 =>
                assemble ps i = fun b => if b = a then 1 else 0).card = 1 := by
              simp only [OneWay.tableOf, count] at hc; omega
            obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
            have hi_in : i ∈ univ.filter (fun j : Fin 3 =>
                assemble ps j = fun b => if b = a then 1 else 0) := by
              rw [hi]; exact mem_singleton_self i
            refine ⟨i, (mem_filter.mp hi_in).2, fun j hj => ?_⟩
            have : j ∈ ({i} : Finset (Fin 3)) := hi ▸ mem_filter.mpr ⟨mem_univ j, hj⟩
            exact mem_singleton.mp this
          choose f hf hfu using hunit
          have hfinj : Function.Injective f := by
            intro a b hab
            have h1 := congrFun (hf a) a
            have h2 := congrFun (hf b) a
            rw [hab] at h1
            simp only [assemble, ↓reduceIte] at h1 h2
            by_contra hne
            rw [ite_eq_right hne] at h2
            exact absurd (h1.symm.trans h2) (by decide)
          let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f
            ((Finite.injective_iff_bijective).mp hfinj)
          refine ⟨σ, Subtype.ext ?_⟩
          funext a i
          obtain ⟨b, rfl⟩ := σ.surjective i
          change (if σ b = σ a then (1 : Fin 2) else 0) = ps a (σ b)
          have hσ : ∀ x, σ x = f x := fun _ => rfl
          have hba : ps a (f b) = if a = b then 1 else 0 := congrFun (hf b) a
          rw [hσ b, hba]
          simp [hσ, hfinj.eq_iff, eq_comm]
    have hcard := Fintype.card_congr e
    have hperm : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    simpa [Fintype.card_subtype, hperm] using hcard.symm
  exact ⟨x₁, x₂, h1, h2, by omega⟩

end LabeledVsUniform

/-! ### Fixed two-way margins (line sums) and exact layer recursion
(families.tex L143–163, benchmarks.tex §§6–7) -/

section TwoWayMargins

/-- Elementary one-way swaps can disturb two-way margins: on `2 × 2 × 2`, there is a nonzero
one-way swap direction that is not in the kernel of `pairMargins`. -/
theorem oneWaySwap_disturbs_twoWayMargins :
    let Lv : Fin 3 → Type := ThreeLv (Fin 2) (Fin 2) (Fin 2)
    ∃ g ∈ OneWay.swapDirs Lv,
      (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ).mulVec
        (fun p : Fin 2 × Fin 2 × Fin 2 => g (threeCell p.1 p.2.1 p.2.2)) ≠ 0 := by
  intro Lv
  let u : ∀ t : Fin 3, Lv t := threeCell 0 0 0
  let v : ∀ t : Fin 3, Lv t := threeCell 1 1 1
  refine ⟨OneWay.dir u v 0, OneWay.dir_mem_swapDirs ?_, ?_⟩
  · intro h0
    have hval : OneWay.dir u v 0 u = -1 := by decide
    have hzero : OneWay.dir u v 0 u = 0 := congrFun h0 u
    omega
  · intro h0
    have h := congrFun h0 (Sum.inl (0, 0))
    rw [pairMargins_mulVec_ab] at h
    have hval : ∑ k : Fin 2, OneWay.dir u v 0 (threeCell 0 0 k) = -1 := by decide
    rw [hval] at h
    exact absurd h (by decide)

/-- The single alternating `±1` lattice generator for `2 × 2 × 2` tables with fixed two-way
margins (benchmarks.tex L145–146). -/
def alt222Vec : Fin 2 × Fin 2 × Fin 2 → ℤ :=
  extend (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (fun _ => (1 : ℤ))

/-- The one-element move list `{alt222Vec}` for `2 × 2 × 2` two-way margins. -/
def alt222Moves : Moves (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) := by
  refine ⟨{alt222Vec}, Finset.singleton_nonempty _, fun g hg => ?_⟩
  rw [mem_singleton] at hg
  subst hg
  have hval0 : alt222Vec (0, 0, 0) = 1 :=
    extend_free (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (fun _ => (1 : ℤ))
      (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  refine ⟨fun h0 => by have := congrFun h0 (0, 0, 0); simp [hval0] at this,
    (mem_lineKer).1 (extend_mem (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (fun _ => (1 : ℤ))), ?_⟩
  intro hneg
  rw [mem_singleton] at hneg
  have := congrFun hneg (0, 0, 0)
  simp [hval0] at this

private theorem alt222_eq_smul {x : Fin 2 × Fin 2 × Fin 2 → ℤ}
    (hx : x ∈ lineKer (Fin 2) (Fin 2) (Fin 2) ℤ) :
    x = x (0, 0, 0) • alt222Vec := by
  have heq := eq_extend_of_mem (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) hx
  have hfun : (fun f : FreeBox (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) => x (f.1.1, f.2.1.1, f.2.2.1)) =
      x (0, 0, 0) • (fun _ => (1 : ℤ)) := by
    funext ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    simp [hi0, hj0, hk0]
  funext c
  have hsmul := congrFun ((extendₗ (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)).map_smul (x (0, 0, 0))
    (fun _ => (1 : ℤ))) c
  calc x c = extend (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)
        (fun f => x (f.1.1, f.2.1.1, f.2.2.1)) c := congrFun heq c
    _ = extend (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (x (0, 0, 0) • fun _ => (1 : ℤ)) c := by
        rw [hfun]
    _ = (x (0, 0, 0) • alt222Vec) c := by simpa [extendₗ, alt222Vec] using hsmul

/-- On `2 × 2 × 2` tables with fixed two-way margins, the single signed alternating direction
`alt222Moves` connects every feasible fiber (benchmarks.tex L145–146). -/
theorem twoByTwoByTwo_connected (b : PairRow (Fin 2) (Fin 2) (Fin 2) → ℤ) :
    (graph (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) alt222Moves b).Preconnected := by
  have hstep : ∀ (x y : State (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) b) (k : ℕ),
      y.val - x.val = (k : ℤ) • alt222Vec →
      (graph (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) alt222Moves b).Reachable x y := by
    intro x y k
    induction k generalizing x with
    | zero =>
      intro h0
      have hxy : x = y := Subtype.ext (sub_eq_zero.mp (by simpa using h0)).symm
      rw [hxy]
    | succ k ih =>
      intro hk
      let zval : Fin 2 × Fin 2 × Fin 2 → ℤ := x.val + alt222Vec
      have hz_nn : ∀ c, 0 ≤ zval c := by
        intro c
        have hx0 := x.property.1 c
        have hy0 := y.property.1 c
        have hkc := congrFun hk c
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one] at hkc
        have hgc : alt222Vec c = 1 ∨ alt222Vec c = -1 := by
          rcases c with ⟨i, j, k'⟩
          fin_cases i <;> fin_cases j <;> fin_cases k' <;> decide
        change 0 ≤ x.val c + alt222Vec c
        rcases hgc with h1 | h1
        · omega
        · rw [h1] at hkc ⊢
          nlinarith
      have hz_m : (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ).mulVec zval = b := by
        have halt0 : (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ).mulVec alt222Vec = 0 :=
          (mem_lineKer).1 (extend_mem (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (fun _ => (1 : ℤ)))
        rw [Matrix.mulVec_add, x.property.2, halt0, add_zero]
      let z : State (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) b := ⟨zval, hz_nn, hz_m⟩
      have hadj : (graph (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) alt222Moves b).Adj x z := by
        rw [graph_adj, Adj, mem_signed]
        left
        have hsub : z.val - x.val = alt222Vec := by
          funext c; simp [z, zval]
        rw [hsub]
        exact mem_singleton_self _
      refine hadj.reachable.trans (ih z ?_)
      funext c
      have hkc := congrFun hk c
      simp only [z, zval, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_one] at hkc ⊢
      linarith
  intro x y
  have hker : y.val - x.val ∈ lineKer (Fin 2) (Fin 2) (Fin 2) ℤ := by
    rw [mem_lineKer, Matrix.mulVec_sub, y.property.2, x.property.2, sub_self]
  have hsmul := alt222_eq_smul hker
  set d : ℤ := (y.val - x.val) (0, 0, 0)
  rcases le_total 0 d with hd | hd
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hd
    rw [hk] at hsmul
    exact hstep x y k hsmul
  · have hneg : x.val - y.val = (-d) • alt222Vec := by
      rw [← neg_sub, hsmul, neg_smul]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -d)
    rw [hk] at hneg
    exact (hstep y x k hneg).symm

/-- `2 × 2 × 2` fixed two-way margins: uniform mixing in `Θ(D^2)` for the single alternating
direction `alt222Moves`, via 41 (`UniformOrder`). -/
theorem twoByTwoByTwo_lineSums :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ (rhs : PairRow (Fin 2) (Fin 2) (Fin 2) → ℤ)
        (hnt : Nontrivial (State (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) rhs)),
        haveI : Nonempty (State (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) rhs) := hnt.to_nonempty
        let hconn : (graph (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) alt222Moves rhs).Connected :=
          ⟨twoByTwoByTwo_connected rhs⟩
        Times (lineSumsSlice alt222Moves rhs hnt hconn).P
          ((lineSumsSlice alt222Moves rhs hnt hconn).D : ℝ) a b d₀ := by
  obtain ⟨a, b, d₀, ha, hb, hd₀, H⟩ := order (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) alt222Moves
  exact ⟨a, b, d₀, ha, hb, hd₀, fun rhs hnt =>
    letI : Nonempty (State (pairMargins (Fin 2) (Fin 2) (Fin 2) ℤ) rhs) := hnt.to_nonempty
    H (lineSumsSlice alt222Moves rhs hnt ⟨twoByTwoByTwo_connected rhs⟩)⟩

/-- Arbitrary three-way tables with fixed two-way margins and any fixed connecting move list `B`:
uniform mixing in `Θ(D^2)` via 41 (`UniformOrder`). -/
theorem lineSumsMix {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (B : Moves (pairMargins α β γ ℤ)) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ (rhs : PairRow α β γ → ℤ)
        (hnt : Nontrivial (State (pairMargins α β γ ℤ) rhs))
        (hconn : (graph (pairMargins α β γ ℤ) B rhs).Connected),
        Times (lineSumsSlice B rhs hnt hconn).P
          ((lineSumsSlice B rhs hnt hconn).D : ℝ) a b d₀ := by
  obtain ⟨a, b, d₀, ha, hb, hd₀, H⟩ := order (pairMargins α β γ ℤ) B
  exact ⟨a, b, d₀, ha, hb, hd₀, fun rhs hnt hconn => H (lineSumsSlice B rhs hnt hconn)⟩

/-- Dilation of fixed two-way margins with a strictly positive real solution:
dimension `r = (I-1)(J-1)(K-1)`, width `Θ(N)`, states `Θ(N^r)`, and mixing time `Θ(N^2)` at `1/4`
(families.tex L155–161). -/
theorem lineSumsDilation {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Nontrivial α] [Nontrivial β] [Nontrivial γ]
    (B : Moves (pairMargins α β γ ℤ))
    {b₀ : PairRow α β γ → ℤ} {q : α × β × γ → ℝ}
    (hq : q ∈ realSlice (pairMargins α β γ ℤ) b₀) (hpos : ∀ c, 0 < q c) :
    let r := (Fintype.card α - 1) * (Fintype.card β - 1) * (Fintype.card γ - 1)
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        Nonempty (State (pairMargins α β γ ℤ) ((N : ℤ) • b₀)) →
        (graph (pairMargins α β γ ℤ) B ((N : ℤ) • b₀)).Connected →
        ∃ (S : Slice (pairMargins α β γ ℤ) B), S.b = (N : ℤ) • b₀ ∧
          Between c C (S.D : ℝ) (N : ℝ) ∧
          Between c C (S.M : ℝ) ((N : ℝ) ^ r) ∧
          Time S.P (1 / 4) c C ((N : ℝ) ^ 2) := by
  intro r
  obtain ⟨c₀, C₀, N₀, hc₀, hC₀, hN₀, hdil⟩ := lineSums_dilate_times B hq hpos
  have hlog4 : 0 < Real.log (1 / (1 / 4 : ℝ)) := log_inv_pos (by norm_num) le_rfl
  let c : ℝ := min c₀ (c₀ * Real.log (1 / (1 / 4 : ℝ)))
  let C : ℝ := max C₀ (C₀ * Real.log (1 / (1 / 4 : ℝ)))
  refine ⟨c, C, N₀, lt_min hc₀ (mul_pos hc₀ hlog4),
    lt_of_lt_of_le hC₀ (le_max_left _ _), hN₀, fun N hN hne hconn => ?_⟩
  obtain ⟨S, hSb, hDB, hMB, hT⟩ := hdil N hN hne hconn
  obtain ⟨hP4, _⟩ := hT (1 / 4) (by norm_num) le_rfl
  obtain ⟨n, hhit, hlo, hhi⟩ := hP4
  refine ⟨S, hSb, hDB.mono (Nat.cast_nonneg _) (min_le_left _ _) (le_max_left _ _),
    hMB.mono (by positivity) (min_le_left _ _) (le_max_left _ _),
    ⟨n, hhit, ?_, ?_⟩⟩
  · have h1 : c * (N : ℝ) ^ 2 ≤ c₀ * Real.log (1 / (1 / 4 : ℝ)) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  · have h2 : C₀ * Real.log (1 / (1 / 4 : ℝ)) * (N : ℝ) ^ 2 ≤ C * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith

/-- Exact layer recursion for line sums (benchmarks.tex §7): feasibility equivalence and
equality of the DP width with the fiber coordinate width `D`. -/
theorem lineSumsLayerDP {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {ab : α × β → ℕ} {ac : α × γ → ℕ} {bc : β × γ → ℕ}
    {ks : List γ} (hnd : ks.Nodup) (hmem : ∀ k : γ, k ∈ ks) :
    (Feasible (layerAdm ac bc) ks ab ↔
      Nonempty (State (pairMargins α β γ ℤ) (pairVec ab ac bc))) ∧
    (∀ h : Feasible (layerAdm ac bc) ks ab,
      haveI : Finite (State (pairMargins α β γ ℤ) (pairVec ab ac bc)) := finite_lineSums _
      dpWidth (adm := layerAdm ac bc) ks ab h =
        D (pairMargins α β γ ℤ) (pairVec ab ac bc)) :=
  ⟨layer_feasible_iff hnd hmem, fun h => dpWidth_eq_D hnd hmem h⟩

end TwoWayMargins

/-! ### Hierarchical specifications (families.tex L165–193) -/

section Hierarchical

/-- Fixed hierarchical specification with any fixed connecting move list `B`:
uniform mixing in `Θ(D^2)` via 41 (`UniformOrder`). -/
theorem hierMix {F : Type} [Fintype F] [DecidableEq F]
    (Lv : F → Type) [∀ f, Fintype (Lv f)] [∀ f, DecidableEq (Lv f)]
    {ℋ : Finset (Finset F)} (hℋ : ℋ.Nonempty)
    (B : Moves (hierMatrixZ Lv ℋ)) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ (rhs : Row Lv ℋ → ℤ)
        (hnt : Nontrivial (State (hierMatrixZ Lv ℋ) rhs))
        (hconn : (graph (hierMatrixZ Lv ℋ) B rhs).Connected),
        Times (hierSlice Lv hℋ B rhs hnt hconn).P
          ((hierSlice Lv hℋ B rhs hnt hconn).D : ℝ) a b d₀ := by
  obtain ⟨a, b, d₀, ha, hb, hd₀, H⟩ := order (hierMatrixZ Lv ℋ) B
  exact ⟨a, b, d₀, ha, hb, hd₀, fun rhs hnt hconn => H (hierSlice Lv hℋ B rhs hnt hconn)⟩

/-- Unlabeled hierarchical corollary (families.tex L177–180): for a fixed hierarchical
specification (`ℋ.Nonempty` ensures boundedness) and fixed levels, every fixed Markov basis on a
feasible dilation of a positive-dimensional slice gives uniform mixing in `Θ(N^2)` proposals at
threshold `1/4` (and `Θ(N^2 log(1/ε))` for `0 < ε ≤ 1/4`). -/
theorem hierDilation {F : Type} [Fintype F] [DecidableEq F]
    (Lv : F → Type) [∀ f, Fintype (Lv f)] [∀ f, DecidableEq (Lv f)]
    {ℋ : Finset (Finset F)} (hℋ : ℋ.Nonempty)
    (B : Moves (hierMatrixZ Lv ℋ)) (b₀ : Row Lv ℋ → ℤ)
    (hP : (realSlice (hierMatrixZ Lv ℋ) b₀).Nonempty)
    (hr : 0 < finrank ℝ (vectorSpan ℝ (realSlice (hierMatrixZ Lv ℋ) b₀)))
    (hconn : ∀ N : ℕ, 0 < N →
      Nonempty (State (hierMatrixZ Lv ℋ) ((N : ℤ) • b₀)) →
      (graph (hierMatrixZ Lv ℋ) B ((N : ℤ) • b₀)).Connected) :
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        Nonempty (State (hierMatrixZ Lv ℋ) ((N : ℤ) • b₀)) →
        ∃ (S : Slice (hierMatrixZ Lv ℋ) B), S.b = (N : ℤ) • b₀ ∧
          Between c C (S.D : ℝ) (N : ℝ) ∧
          Between c C (S.M : ℝ)
            ((N : ℝ) ^ finrank ℝ (vectorSpan ℝ (realSlice (hierMatrixZ Lv ℋ) b₀))) ∧
          Time S.P (1 / 4) c C ((N : ℝ) ^ 2) ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
            Time S.P ε c C ((N : ℝ) ^ 2 * Real.log (1 / ε))) := by
  obtain ⟨c, C, N₀, hc, hC, hN₀, H⟩ := hier Lv hℋ B b₀ hP hr hconn
  refine ⟨c, C, N₀, hc, hC, hN₀, fun N hN hne => ?_⟩
  obtain ⟨S, hSb, hD, hM, hP4, _, hPe⟩ := H N hN hne
  exact ⟨S, hSb, hD, hM, hP4, fun ε hε0 hε => (hPe ε hε0 hε).1⟩

end Hierarchical

end ReflectedFiber.HigherMargins
