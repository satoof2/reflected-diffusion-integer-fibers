import ReflectedFiber.Applications.SquareBridge.Body
import Mathlib.Topology.Sequences
import ReflectedFiber.Applications.Rectangles
import ReflectedFiber.Reuse.FiberHeat

/-! Fixed side length, varying common margin. See meshes.tex, chapters 71–73. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open FiberMix FiberMix.Rect Finset

def margin (k n : ℕ) (_ : Fin k) := n
abbrev Point (k n : ℕ) := Table (margin k n) (margin k n)

private theorem total (k n : ℕ) : ∑ i, margin k n i = k*n := by simp [margin]

variable (k : ℕ) [Nontrivial (Fin k)]

theorem width (n : ℕ) : twoWidth (margin k n) (margin k n) (k*n) = n := by
  have hk : 1 < k := by simpa using Fintype.one_lt_card (α := Fin k)
  have h : 2*n ≤ k*n := Nat.mul_le_mul_right n hk
  have e : univ.sup (margin k n) = n := by
    apply le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    exact le_sup (f := margin k n) (mem_univ (Classical.arbitrary (Fin k)))
  simp [twoWidth, e, min_eq_left (show n ≤ k*n-n by omega)]

abbrev mesh (n : ℕ) (hn : 0 < n) :=
  twoSlice (total k n) (total k n)
    ((two_nontrivial_iff_width_pos (total k n) (total k n)).2 (by rwa [width]))

theorem paths (n : ℕ) (x y : Point k n) :
    ∃ p : (graph _ (rectMoves (Fin k) (Fin k)) (margins (margin k n) (margin k n))).Walk x y,
      2 * p.length ≤ dist1 (y.val - x.val) :=
  exists_walk_two_mul_le x y

omit [Nontrivial (Fin k)] in
theorem segments :
    ∃ C : ℕ, ∀ n (x y : Point k n), ∃ z : Set.Icc (0 : ℝ) 1 → Point k n,
      z 0 = x ∧ z 1 = y ∧ ∀ u i, |((z u).val i : ℝ) - segment x y u i| ≤ C := by
  obtain ⟨C,h⟩ := round_uniform (marginMat (Fin k) (Fin k))
  exact ⟨C, fun _ => h _⟩

theorem doubling :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ n (hn : 0 < n) (x : Point k n) (r : ℝ), 0 < r →
      (mesh k n hn).V x (2*r) ≤ C * (mesh k n hn).V x r := by
  obtain ⟨C,hC,h⟩ := graphDouble _ (rectMoves (Fin k) (Fin k))
  exact ⟨C,hC,fun n hn => h (mesh k n hn)⟩

theorem graphPI :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n (hn : 0 < n) (x : Point k n) (r : ℝ), 0 < r →
      ∀ f : Point k n → ℝ, varSum (Q (rectMoves (Fin k) (Fin k)) x r) f ≤
        C*r^2 * FiberMix.E (mesh k n hn).P (Q (rectMoves (Fin k) (Fin k)) x (2*r)) f := by
  obtain ⟨C,hC,h⟩ := localPI _ (rectMoves (Fin k) (Fin k))
  exact ⟨C,hC,fun n hn => h (mesh k n hn)⟩

theorem gaussian :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n (hn : 0 < n) (x y : Point k n) (t : ℕ),
      let S := mesh k n hn
      max 1 (S.d x y) ≤ t →
        c * Real.exp (-C * (S.d x y : ℝ)^2 / t) ≤ (S.V x (Real.sqrt t) : ℝ) * (S.P ^ t) x y ∧
        (S.V x (Real.sqrt t) : ℝ) * (S.P ^ t) x y ≤ C * Real.exp (-c * (S.d x y : ℝ)^2 / t) := by
  obtain ⟨c,C,hc,hC,h⟩ := heatBound _ (rectMoves (Fin k) (Fin k))
  exact ⟨c,C,hc,hC,fun n hn => h (mesh k n hn)⟩


def bipartite : Network (Fin k ⊕ Fin k) (Fin k × Fin k) where
  tail p := .inl p.1
  head p := .inr p.2
  tail_ne_head _ := by simp

omit [Nontrivial (Fin k)] in
theorem cycles (n : ℕ) (x y : Point k n) :
    ∃ L : List (bipartite k).SimpleCycle,
      (L.map Network.SimpleCycle.vec).sum = y.val - x.val ∧
      (∀ C ∈ L, C.Conformal (y.val - x.val)) ∧
      ((L.map Network.SimpleCycle.len).sum : ℤ) = ∑ e, |(y.val - x.val) e| := by
  apply Network.exists_decomp
  funext v
  rw [Network.div_eq_out_sub_in, sum_filter, sum_filter]
  cases v with
  | inl i =>
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    simpa [bipartite] using row_diff x y i
  | inr j =>
    simp [bipartite, Fintype.sum_prod_type, Pi.sub_apply, sum_sub_distrib,
      Table.col]

theorem finiteSpeed (n : ℕ) (hn : 0 < n) (x y : Point k n) (t : ℕ)
    (h : t < (mesh k n hn).d x y) : ((mesh k n hn).P ^ t) x y = 0 :=
  P_pow_eq_zero_of_lt_dist _ _ _ _ h

theorem edgeWeight (n : ℕ) (hn : 0 < n) (x y : Point k n)
    (h : Adj (rectMoves (Fin k) (Fin k)) x y) :
    (mesh k n hn).P x y = 1 / (4 * (k.choose 2 : ℝ)^2) := by
  refine (P_of_adj h).trans ?_
  change 1 / (4 * ((rectSet (Fin k) (Fin k)).card : ℝ)) = _
  rw [card_rectSet, Fintype.card_fin, Nat.cast_mul, sq]

theorem largePI :
    ∃ A C : ℝ, 2 ≤ A ∧ 1 ≤ C ∧ ∀ n (hn : 0 < n) (x : Point k n) (r : ℝ), 1 ≤ r →
      ∀ f : Point k n → ℝ, varSum (Q (rectMoves (Fin k) (Fin k)) x r) f ≤
        C*r^2 * FiberMix.E (mesh k n hn).P (Q (rectMoves (Fin k) (Fin k)) x (A*r)) f := by
  obtain ⟨C,hC,h⟩ := graphPI k
  exact ⟨2,C,le_rfl,hC,fun n hn x r hr => h n hn x r (by linarith)⟩

omit [Nontrivial (Fin k)] in
theorem card_upper (n : ℕ) :
    Fintype.card (Point (k+1) n) ≤ (n+1)^(k^2) := by
  let block : Point (k+1) n → (Fin k × Fin k → Fin (n+1)) :=
    fun x p => ⟨(x.val (p.1.succ,p.2.succ)).toNat, by
      have h : x.val (p.1.succ,p.2.succ) ≤ (n : ℤ) := cell_le_row x _ _
      omega⟩
  have hi : Function.Injective block := by
    intro x y e
    have b (i j : Fin k) : x.val (i.succ,j.succ) = y.val (i.succ,j.succ) := by
      have h := congrArg Fin.val (congrFun e (i,j))
      change (x.val (i.succ,j.succ)).toNat = (y.val (i.succ,j.succ)).toNat at h
      have := Table.nonneg x (i.succ,j.succ)
      have := Table.nonneg y (i.succ,j.succ)
      omega
    have a (i : Fin k) (j : Fin (k+1)) : x.val (i.succ,j) = y.val (i.succ,j) := by
      cases j using Fin.cases with
      | succ j => exact b i j
      | zero =>
        have h := (Table.row x i.succ).trans (Table.row y i.succ).symm
        simp only [Fin.sum_univ_succ, b] at h
        exact add_right_cancel h
    apply Subtype.ext
    funext ⟨i,j⟩
    cases i using Fin.cases with
    | succ i => exact a i j
    | zero =>
      have h := (Table.col x j).trans (Table.col y j).symm
      simp only [Fin.sum_univ_succ, a] at h
      exact add_right_cancel h
  simpa [Fintype.card_fun, sq] using Fintype.card_le_of_injective block hi


open scoped Classical in
def edges {n : ℕ} (U : Finset (Point k n)) (f : Point k n → ℝ) : ℝ :=
  (∑ x ∈ U, ∑ y ∈ U, if Adj (rectMoves (Fin k) (Fin k)) x y then
    (f x - f y)^2 else 0) / 2

theorem energy_le (n : ℕ) (hn : 0 < n) (U : Finset (Point k n)) (f : Point k n → ℝ) :
    FiberMix.E (mesh k n hn).P U f ≤ edges k U f := by
  classical
  let S := mesh k n hn
  unfold FiberMix.E edges
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · have h : S.P x y ≤ 1 := (single_le_sum (f := fun z => S.P x z)
      (fun z _ => S.P.nonneg x z) (mem_univ y)).trans (S.P.row_sum x).le
    exact mul_le_of_le_one_left (sq_nonneg _) h
  · rename_i h
    by_cases e : x = y
    · simp [e]
    have hz := slice_P_eq_zero_of_not_adj S e (fun ha => h ((graph_adj _ _ _).mp ha))
    change S.P x y * _ ≤ _
    rw [hz, zero_mul]

theorem unweightedPI :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n (_hn : 0 < n) (x : Point k n) (r : ℝ), 0 < r →
      ∀ f : Point k n → ℝ, varSum (Q (rectMoves (Fin k) (Fin k)) x r) f ≤
        C*r^2 * edges k (Q (rectMoves (Fin k) (Fin k)) x (2*r)) f := by
  obtain ⟨C,hC,h⟩ := graphPI k
  refine ⟨C,hC,fun n hn x r hr f => (h n hn x r hr f).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (energy_le k n hn _ f)
    (mul_nonneg (by linarith) (sq_nonneg _))


theorem radius_bound (n : ℕ) (hn : 0 < n) :
    (mesh k n hn).R ≤ k*k*n := by
  have h := two_mul_R_le (r := margin k n) (c := margin k n)
  rw [two_D_eq_width (total k n) (total k n), width, Fintype.card_fin] at h
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h

/-- meshes.tex 210–215. Constants are chosen after the dimension and the lower time cutoff. -/
theorem density_bounds (a : ℝ) (ha : 0 < a) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ (n : ℕ) (hn : 0 < n), (k : ℝ)*k ≤ a*n →
      ∀ t : ℕ, a*(n : ℝ)^2 ≤ t → ∀ x y : Point k n,
        let S := mesh k n hn
        l ≤ (S.M : ℝ) * (S.P ^ t) x y ∧ (S.M : ℝ) * (S.P ^ t) x y ≤ u := by
  obtain ⟨c,C,hc,hC,g⟩ := gaussian k
  obtain ⟨D,hD,h⟩ := doubling k
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((k : ℝ)*k / Real.sqrt a)
    (by norm_num : (1 : ℝ) < 2)
  have hd : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine ⟨c * Real.exp (-C * ((2:ℝ)^j)^2), D^j * C, by positivity, by positivity, ?_⟩
  intro n hn hn' t ht x y
  let S := mesh k n hn
  have ht' : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have hr : (S.R : ℝ) ≤ k*k*(n : ℝ) := by exact_mod_cast radius_bound k n hn
  have hs : (S.R : ℝ) ≤ 2^j * Real.sqrt t := by
    have he := (div_lt_iff₀ (Real.sqrt_pos.mpr ha)).mp hj
    refine hr.trans ((mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg n)).trans ?_)
    rw [mul_assoc, ← Real.sqrt_sq (Nat.cast_nonneg n), ← Real.sqrt_mul ha.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by positivity)
  have hxy : (S.d x y : ℝ) ≤ S.R := Nat.cast_le.mpr (S.d_le_R x y)
  have hdt : S.d x y ≤ t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hxy.trans (hr.trans ((mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n)).trans
      (by rw [mul_assoc, ← sq]; exact ht)))
  obtain ⟨L,U⟩ := g n hn x y t (max_le (Nat.cast_pos.mp ht') hdt)
  have hv : S.M ≤ D^j * S.V x (Real.sqrt t) := by
    refine le_trans ?_ (double_iterate (S.V x) D (h n hn x) j _ (Real.sqrt_pos.mpr ht'))
    rw [← V_at_R S x]
    exact card_ball_mono _ x hs
  have hm : S.V x (Real.sqrt t) ≤ S.M := Finset.card_le_univ _
  have hpos : 0 < (S.P ^ t) x y := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) L) (Nat.cast_nonneg _)
  constructor
  · refine le_trans ?_ (L.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hpos.le))
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ ht', mul_assoc]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC.le)
    have he := pow_le_pow_left₀ (Nat.cast_nonneg _) (hxy.trans hs) 2
    rwa [mul_pow, Real.sq_sqrt ht'.le] at he
  · have hv' : (S.M : ℝ) ≤ (D : ℝ)^j * S.V x (Real.sqrt t) := by exact_mod_cast hv
    refine (mul_le_mul_of_nonneg_right hv' hpos.le).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine U.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr ?_))
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) ht'.le


open Filter Topology

/-- Simultaneous extraction at countably many positive times and moving pairs of states.
No common positive lower cutoff on the countable family is needed. -/
theorem countable_extraction (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop)
    (τ : ℕ → ℝ) (hτ : ∀ i, 0 < τ i) (x y : ∀ m, ℕ → Point k (N m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → ℝ, ∀ i, 0 < g i ∧
      Tendsto (fun j =>
        let S := mesh k (N (φ j)) (hN (φ j))
        (S.M : ℝ) * (S.P ^ ⌊τ i * (N (φ j) : ℝ)^2⌋₊) (x (φ j) i) (y (φ j) i))
        atTop (𝓝 (g i)) := by
  let H (m i : ℕ) : ℝ :=
    let S := mesh k (N m) (hN m)
    (S.M : ℝ) * (S.P ^ ⌊τ i * (N m : ℝ)^2⌋₊) (x m i) (y m i)
  have lim : Tendsto (fun m => (N m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlim
  have hb (i : ℕ) : ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ m in atTop, H m i ∈ Set.Icc l u := by
    have ha := half_pos (hτ i)
    obtain ⟨l,u,hl,_,h⟩ := density_bounds k _ ha
    have he : ∀ᶠ m in atTop, H m i ∈ Set.Icc l u := by
      filter_upwards [lim.eventually_ge_atTop ((k : ℝ)*k / (τ i/2)),
        lim.eventually_ge_atTop (1 / (τ i/2)), lim.eventually_ge_atTop 1] with m hm hm' hm''
      apply h (N m) (hN m) ((div_le_iff₀' ha).mp hm)
      have hh := (div_le_iff₀' ha).mp hm'
      have he := mul_le_mul_of_nonneg_left (show (N m : ℝ) ≤ (N m : ℝ)^2 by nlinarith) ha.le
      linarith [Nat.lt_floor_add_one (τ i * (N m : ℝ)^2)]
    obtain ⟨m,hm⟩ := he.exists
    exact ⟨l,u,hl,hm.1.trans hm.2,he⟩
  choose l u hl hlu he using hb
  let F (m i : ℕ) := max (l i) (min (u i) (H m i))
  have hf : ∀ m, F m ∈ Set.univ.pi fun i => Set.Icc (l i) (u i) :=
    fun _ i _ => ⟨le_max_left _ _, max_le (hlu i) (min_le_left _ _)⟩
  obtain ⟨g,hg,φ,hφ,ht⟩ :=
    (isCompact_univ_pi fun i : ℕ => isCompact_Icc).tendsto_subseq hf
  refine ⟨φ,hφ,g,fun i => ⟨(hl i).trans_le (hg i trivial).1, ?_⟩⟩
  apply (tendsto_pi_nhds.mp ht i).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (he i)] with j hj
  exact (show F (φ j) i = H (φ j) i by simp [F, min_eq_right hj.2, max_eq_right hj.1])


def scaled {n : ℕ} (x : Point k n) : SquareBridge.E k :=
  WithLp.toLp 2 fun p => (x.val p : ℝ) / n

omit [Nontrivial (Fin k)] in
theorem scaled_mem {n : ℕ} (hn : 0 < n) (x : Point k n) :
    scaled k x ∈ SquareBridge.Body k 1 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun p => div_nonneg (show (0 : ℝ) ≤ (x.val p : ℝ) by exact_mod_cast Table.nonneg x p) (Nat.cast_nonneg n),
    fun i => ?_, fun j => ?_⟩
  · change ∑ j, (x.val (i,j) : ℝ) / n = 1
    rw [← Finset.sum_div, ← Int.cast_sum, Table.row]
    simpa [margin] using div_self h
  · change ∑ i, (x.val (i,j) : ℝ) / n = 1
    rw [← Finset.sum_div, ← Int.cast_sum, Table.col]
    simpa [margin] using div_self h

omit [Nontrivial (Fin k)] in
theorem scaled_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (scaled k (n := n)) := by
  intro x y e
  apply Subtype.ext
  funext p
  have h : (x.val p : ℝ) / n = (y.val p : ℝ) / n :=
    congrArg (fun z : SquareBridge.E k => z p) e
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast h

end ReflectedFiber.SquareMesh
namespace ReflectedFiber.SquareMesh
open FiberMix FiberMix.Rect Finset
open SquareBridge

theorem covering (k n : ℕ) [Nontrivial (Fin k)] (hn : 0 < n)
    (x : SquareBridge.E k) (hx : x ∈ Body k 1) :
    ∃ y : Point k n, dist (scaled k y) x ≤ (k : ℝ)^2 / n := by
  have hk : 1 < k := by simpa using Fintype.one_lt_card (α := Fin k)
  let f (p : Fin k × Fin k) := ⌊(n : ℝ) * x p⌋₊
  have aux (g : Fin k → Fin k × Fin k) (h : ∑ i, x (g i) = 1) :
      (∑ i, f (g i)) ≤ n ∧ n ≤ (∑ i, f (g i)) + k := by
    have e : ∑ i, (n : ℝ) * x (g i) = n := by rw [← mul_sum,h,mul_one]
    constructor
    · have a := sum_le_sum (s := univ) fun i _ =>
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hx.1 (g i)))
      rw [e] at a
      unfold f
      exact_mod_cast a
    · have a := sum_le_sum (s := univ) fun i _ =>
        (Nat.lt_floor_add_one ((n : ℝ) * x (g i))).le
      rw [e,sum_add_distrib] at a
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
      unfold f
      exact_mod_cast a
  have A (i : Fin k) := aux (fun j => (i,j)) (hx.2.1 i)
  have B (j : Fin k) := aux (fun i => (i,j)) (hx.2.2 j)
  let r (i : Fin k) := n - ∑ j, f (i,j)
  let c (j : Fin k) := n - ∑ i, f (i,j)
  have eq : ∑ j, c j = ∑ i, r i := by
    have a := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ =>
      Nat.sub_add_cancel (A i).1
    have b := sum_congr (s₁ := univ) (s₂ := univ) rfl fun j _ =>
      Nat.sub_add_cancel (B j).1
    rw [sum_add_distrib, sum_comm (f := fun i j => f (i,j))] at a
    rw [sum_add_distrib] at b
    exact Nat.add_right_cancel (b.trans a.symm)
  let i := Classical.arbitrary (Fin k)
  obtain ⟨z,_⟩ := exists_cell_eq_upper (r := r) rfl eq i i
  let y : Point k n := ⟨fun p => z.val p + f p, (mem_fiber_iff _ _ _).2 (by
    refine ⟨fun p => add_nonneg (Table.nonneg z p) (by positivity), fun u => ?_, fun v => ?_⟩
    · rw [sum_add_distrib,Table.row,← Nat.cast_sum,← Nat.cast_add,Nat.sub_add_cancel (A u).1]
      rfl
    · rw [sum_add_distrib,Table.col,← Nat.cast_sum,← Nat.cast_add,Nat.sub_add_cancel (B v).1]
      rfl)⟩
  have bound (p : Fin k × Fin k) : |(scaled k y - x) p| ≤ (k : ℝ)/n := by
    obtain ⟨u,v⟩ := p
    have hz : (z.val (u,v) : ℝ) ≤ k := by
      have hr : r u ≤ k := Nat.sub_le_iff_le_add'.2 (A u).2
      exact_mod_cast (cell_le_row z u v).trans (Int.ofNat_le.mpr hr)
    have hp : (0 : ℝ) ≤ z.val (u,v) := by exact_mod_cast Table.nonneg z _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk.le
    change |((z.val (u,v) + (f (u,v) : ℤ) : ℤ) : ℝ) / n - x (u,v)| ≤ _
    rw [div_sub' (by positivity : (n : ℝ) ≠ 0), abs_div, abs_of_pos (by positivity : (0:ℝ) < n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Int.cast_add,Int.cast_natCast,f]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hx.1 (u,v))),
      Nat.lt_floor_add_one ((n : ℝ)*x (u,v))]
  refine ⟨y, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [dist_eq_norm,SquareBridge.norm_sq]
  calc
    _ ≤ ∑ _ : Fin k × Fin k, ((k : ℝ)/n)^2 :=
      sum_le_sum fun p _ => sq_le_sq.mpr ((bound p).trans (le_abs_self _))
    _ = _ := by simp [Fintype.card_prod]; ring

theorem card_lower (k n m : ℕ) (h : (k+1)*(k^2*m) ≤ n) :
    (m+1)^(k^2) ≤ Fintype.card (Point (k+1) n) := by
  let q := k^2*m
  let l := n - (k+1)*q
  obtain ⟨z,_⟩ := exists_cell_eq_upper (total (k+1) l) (total (k+1) l) 0 0
  let d (i : Fin k) (a : Fin (k+1)) : ℤ :=
    (if a = i.succ then 1 else 0) - (if a = 0 then 1 else 0)
  have ds (i : Fin k) : ∑ a, d i a = 0 := by simp [d,sum_sub_distrib]
  let W := Fin k × Fin k → Fin (m+1)
  let t (w : W) (p : Fin (k+1) × Fin (k+1)) (e : Fin k × Fin k) : ℤ :=
    (w e).val * d e.1 p.1 * d e.2 p.2
  have ht (w : W) (p) (e) : -(m : ℤ) ≤ t w p e := by
    have := (w e).isLt
    simp only [t,d]
    split_ifs <;> simp <;> omega
  have hl : (l : ℤ) + (↑k + 1)*q = n := by
    exact_mod_cast Nat.sub_add_cancel h
  let Y (w : W) : Point (k+1) n := ⟨fun p => z.val p + q + ∑ e, t w p e,
    (mem_fiber_iff _ _ _).2 (by
      refine ⟨fun p => ?_, fun a => ?_, fun b => ?_⟩
      · have H := sum_le_sum (s := univ) fun e _ => ht w p e
        have E : ∑ _ : Fin k × Fin k, -(m : ℤ) = -(q : ℤ) := by
          simp [q,Fintype.card_prod,sq]
        rw [E] at H
        linarith [Table.nonneg z p]
      · rw [sum_add_distrib,sum_add_distrib,Table.row,sum_comm]
        simp [t,← mul_sum,ds,margin,hl]
      · rw [sum_add_distrib,sum_add_distrib,Table.col,sum_comm]
        simp [t,← sum_mul,← mul_sum,ds,margin,hl])⟩
  have readback (w : W) (i j : Fin k) :
      (Y w).val (i.succ,j.succ) = z.val (i.succ,j.succ) + q + (w (i,j)).val := by
    change _ + ∑ e, t w (i.succ,j.succ) e = _
    simp [Fintype.sum_prod_type,t,d, mul_ite]
  have hi : Function.Injective Y := by
    intro u v huv
    funext ⟨i,j⟩
    have E := readback u i j
    rw [huv,readback] at E
    exact Fin.ext (by exact_mod_cast (add_left_cancel E).symm)
  simpa [W,Fintype.card_fun,sq] using Fintype.card_le_of_injective Y hi

open Filter in
theorem test_oscillation (k : ℕ) (f : SquareBridge.E k → ℝ) (hf : ContinuousOn f (Body k 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Body k 1, ∀ y : Point k n,
      dist (scaled k y) x ≤ (k : ℝ)^2 / n → |f (scaled k y) - f x| < ε := by
  obtain ⟨δ,hd,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_body k 1).uniformContinuousOn_of_continuous hf) ε he
  have lim : Tendsto (fun n : ℕ => (k : ℝ)^2 / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (gt_mem_nhds hd), eventually_gt_atTop 0] with n hn hp
  intro x hx y hy
  rw [← Real.dist_eq]
  exact H _ (scaled_mem k hp y) _ hx (hy.trans_lt hn)

theorem ball_fraction (k : ℕ) [Nontrivial (Fin k)] (a : ℝ) (ha : 0 < a) :
    ∃ C : ℕ, ∀ n (hn : 0 < n) (x : Point k n) (r : ℝ), a*n ≤ r →
      Fintype.card (Point k n) ≤ C * (mesh k n hn).V x r := by
  obtain ⟨D,_,h⟩ := doubling k
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((k : ℝ)*k / a)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨D^j, fun n hn x r hr => ?_⟩
  let S := mesh k n hn
  have hs : (S.R : ℝ) ≤ 2^j * r := by
    have b : (S.R : ℝ) ≤ k*k*(n : ℝ) := by exact_mod_cast radius_bound k n hn
    refine b.trans ((mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hj).le
      (Nat.cast_nonneg n)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  change S.M ≤ D^j * S.V x r
  refine le_trans ?_ (double_iterate (S.V x) D (h n hn x) j _ (lt_of_lt_of_le (by positivity) hr))
  rw [← V_at_R S x]
  exact card_ball_mono _ x hs
end ReflectedFiber.SquareMesh
