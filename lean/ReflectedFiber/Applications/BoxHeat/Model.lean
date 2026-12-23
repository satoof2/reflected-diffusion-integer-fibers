import ReflectedFiber.Columns
import ReflectedFiber.Contracts

/-!
# The walk on a box with independent coordinate directions

`paper/special.tex`, "Independent coordinate directions". The box `0 ≤ j i ≤ n i` is encoded by
pairs with sums `n i`, and one of the `d` coordinate transfers is attempted at each step, with each
sign having probability `1 / (4 d)`. In particular the coordinates are *not* updated simultaneously.

* `Boxes d`: side lengths `n k i` and scales `L k` with `n k i / L k → a i`, at least one `a i` being
  positive. The case `a i = 0` is a collapsed coordinate which keeps its proposals.
* `Boxes.family`, `Boxes.limit`: the family of fibers and its scaling limit `∏ [0, a i]`.
* `mem_V`: the span of the limit body.
-/

namespace ReflectedFiber.Applications.BoxHeat

open Filter Metric Set Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### The fibers -/

/-- The coordinate `j i` of the box. -/
def lo (i : Fin d) : Fin (d + d) := Fin.castAdd d i

/-- The complementary coordinate `n i - j i`. -/
def hi (i : Fin d) : Fin (d + d) := Fin.natAdd d i

/-- The vector with the given values on the two halves. -/
def pair {α : Type*} (x y : Fin d → α) : Fin (d + d) → α := Fin.append x y

@[simp] theorem pair_lo {α : Type*} (x y : Fin d → α) (i : Fin d) : pair x y (lo i) = x i :=
  Fin.append_left x y i

@[simp] theorem pair_hi {α : Type*} (x y : Fin d → α) (i : Fin d) : pair x y (hi i) = y i :=
  Fin.append_right x y i

theorem forall_half {p : Fin (d + d) → Prop} : (∀ j, p j) ↔ (∀ i, p (lo i)) ∧ ∀ i, p (hi i) :=
  Fin.forall_fin_add _

theorem sum_half {α : Type*} [AddCommMonoid α] (f : Fin (d + d) → α) :
    ∑ j, f j = ∑ i, f (lo i) + ∑ i, f (hi i) := Fin.sum_univ_add f

/-- The transfer in the direction `i`. -/
def move (i : Fin d) : Fin (d + d) → ℤ := pair (Pi.single i 1) (-Pi.single i 1)

@[simp] theorem move_lo (i j : Fin d) : move i (lo j) = (Pi.single i 1 : Fin d → ℤ) j := by
  simp [move]

@[simp] theorem move_hi (i j : Fin d) : move i (hi j) = -(Pi.single i 1 : Fin d → ℤ) j := by
  simp [move]

theorem move_injective : Function.Injective (move (d := d)) := fun i j h => by
  by_contra hij
  have := congrFun h (lo i)
  simp [hij] at this

/-- The matrix with the row sums `x i + x' i`. -/
def pairs (d : ℕ) : Matrix (Fin d) (Fin (d + d)) ℤ :=
  fun r => pair (Pi.single r 1) (Pi.single r 1)

theorem pairs_mulVec (z : Fin (d + d) → ℤ) (r : Fin d) :
    (pairs d).mulVec z r = z (lo r) + z (hi r) := by
  simp [pairs, Matrix.mulVec, dotProduct, sum_half, Pi.single_apply]

/-- The paired box with its `d` coordinate transfers. -/
def data (d : ℕ) [NeZero d] : MoveData d (d + d) where
  A := pairs d
  moves := Finset.univ.image move
  moves_nonempty := Finset.univ_nonempty.image _
  ne_zero g hg h := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    simpa using congrFun h (lo i)
  mulVec_eq_zero g hg := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    funext r
    simp [pairs_mulVec]
  neg_notMem g hg h := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 h
    have := congrFun h (lo i)
    simp only [move_lo, Pi.neg_apply, Pi.single_apply] at this
    split_ifs at this

variable [NeZero d]

theorem card_moves : (data d).s = d := by
  simp [MoveData.s, data, Finset.card_image_of_injective _ move_injective]

/-- Each signed transfer is proposed with probability `1 / (4 d)`. -/
theorem prob_eq : (data d).prob = 1 / (4 * d) := by rw [MoveData.prob, card_moves]

theorem sum_moves (f : (Fin (d + d) → ℤ) → ℝ) : ∑ g ∈ (data d).moves, f g = ∑ i, f (move i) :=
  Finset.sum_image fun _ _ _ _ h => move_injective h

abbrev Box (n : Fin d → ℕ) := ∀ i, Fin (n i + 1)

abbrev sums (n : Fin d → ℕ) : Fin d → ℤ := fun i => n i

theorem mem_iff {n : Fin d → ℕ} {z : Fin (d + d) → ℤ} : z ∈ (data d).fiber (sums n) ↔
    ∀ i, 0 ≤ z (lo i) ∧ 0 ≤ z (hi i) ∧
      z (lo i) + z (hi i) = n i := by
  rw [MoveData.mem_fiber, forall_half, funext_iff]
  change _ ∧ (∀ r, (pairs d).mulVec z r = _) ↔ _
  simp only [pairs_mulVec, forall_and, and_assoc]

/-- The box as a fiber. -/
def encode (n : Fin d → ℕ) : Box n ≃ (data d).fiber (sums n) where
  toFun p := ⟨pair (fun i => ((p i).val : ℤ)) (fun i => (n i : ℤ) - (p i).val),
    mem_iff.2 fun i => by have := (p i).isLt; simp; omega⟩
  invFun z i := ⟨(z.1 (lo i)).toNat, by have := mem_iff.1 z.2 i; omega⟩
  left_inv p := by funext i; simp
  right_inv z := by
    apply Subtype.ext
    funext j
    revert j; refine forall_half.2 ⟨fun i => ?_, fun i => ?_⟩ <;>
      · have := mem_iff.1 z.2 i
        simp
        omega

@[simp] theorem encode_lo (n : Fin d → ℕ) (p : Box n) (i : Fin d) :
    (encode n p).1 (lo i) = (p i).val := by simp [encode]

@[simp] theorem encode_hi (n : Fin d → ℕ) (p : Box n) (i : Fin d) :
    (encode n p).1 (hi i) = n i - (p i).val := by simp [encode]

theorem encode_add_move {n : Fin d → ℕ} {p q : Box n} {i : Fin d}
    (hi : (q i).val = (p i).val + 1) (h : ∀ j ≠ i, q j = p j) :
    (encode n q).1 = (encode n p).1 + move i := by
  funext j
  revert j; refine forall_half.2 ⟨fun j => ?_, fun j => ?_⟩ <;>
    · rcases eq_or_ne j i with rfl | hj
      · simp only [encode_lo, encode_hi, Pi.add_apply, move_lo, move_hi, Pi.single_eq_same, hi]
        push_cast
        ring
      · simp [h j hj, hj]

theorem preconnected (n : Fin d → ℕ) : ((data d).fiberGraph (sums n)).Preconnected := by
  have reach (N : ℕ) : ∀ p : Box n, ∑ i, (p i).val = N →
      ((data d).fiberGraph (sums n)).Reachable (encode n 0) (encode n p) := by
    induction N with
    | zero =>
      intro p hp
      have : p = 0 := funext fun i => Fin.ext (Finset.sum_eq_zero_iff.1 hp i (Finset.mem_univ i))
      rw [this]
    | succ N ih =>
      intro p hp
      obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, (p i).val ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega)
      have hlt := (p i).isLt
      let q : Box n := Function.update p i ⟨(p i).val - 1, by omega⟩
      have hq : ∑ j, (q j).val = N := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j => (p j).val) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (fun j => (q j).val) (Finset.mem_univ i)
        have h3 : ∑ j ∈ Finset.univ.erase i, (q j).val = ∑ j ∈ Finset.univ.erase i, (p j).val :=
          Finset.sum_congr rfl fun j hj => by simp [q, Finset.ne_of_mem_erase hj]
        have h4 : (q i).val = (p i).val - 1 := by simp [q]
        omega
      refine (ih q hq).trans (SimpleGraph.Adj.reachable (Or.inl ?_))
      rw [encode_add_move (p := q) (q := p) (i := i) (by simp [q]; omega)
        fun j hj => by simp [q, hj], add_sub_cancel_left]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  intro x y
  obtain ⟨p, rfl⟩ := (encode n).surjective x
  obtain ⟨q, rfl⟩ := (encode n).surjective y
  exact (reach _ p rfl).symm.trans (reach _ q rfl)

/-! ### Families of boxes -/

/-- Boxes with side lengths `width k i` on the scale `scale k`, where `width k i / scale k → a i`
and `a ≠ 0`. -/
structure Boxes (d : ℕ) where
  scale : ℕ → ℕ
  scale_pos : ∀ k, 0 < scale k
  tendsto_scale : Tendsto scale atTop atTop
  width : ℕ → Fin d → ℕ
  a : Fin d → ℝ
  tendsto_width : ∀ i, Tendsto (fun k => (width k i : ℝ) / scale k) atTop (𝓝 (a i))
  exists_pos : ∃ i, 0 < a i

namespace Boxes

variable (B : Boxes d)

omit [NeZero d] in
theorem a_nonneg (i : Fin d) : 0 ≤ B.a i :=
  ge_of_tendsto' (B.tendsto_width i) fun _ => by positivity

def subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) : Boxes d where
  scale := B.scale ∘ φ
  scale_pos k := B.scale_pos _
  tendsto_scale := B.tendsto_scale.comp hφ.tendsto_atTop
  width := B.width ∘ φ
  a := B.a
  tendsto_width i := (B.tendsto_width i).comp hφ.tendsto_atTop
  exists_pos := B.exists_pos

/-- The fibers. -/
def family : FiberFamily (data d) where
  scale := B.scale
  scale_pos := B.scale_pos
  tendsto_scale := B.tendsto_scale
  rhs k := sums (B.width k)
  finite k := Set.finite_coe_iff.1 (Finite.of_equiv _ (encode (B.width k)))
  nonempty k := ⟨_, (encode (B.width k) 0).2⟩
  preconnected k := preconnected _

theorem family_subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (B.subseq φ hφ).family = B.family.subseq φ hφ := rfl

end Boxes

/-! ### The limit body -/

/-- The point `(x, -x)` of the paired coordinates, as a linear function of `x`. -/
noncomputable def pt : (Fin d → ℝ) →L[ℝ] E (d + d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (pair x (-x))
      map_add' := fun x y => by
        ext j
        revert j; refine forall_half.2 ⟨fun i => ?_, fun i => ?_⟩ <;> simp <;> ring
      map_smul' := fun c x => by
        ext j
        revert j; refine forall_half.2 ⟨fun i => ?_, fun i => ?_⟩ <;> simp }

omit [NeZero d] in
@[simp] theorem pt_lo (x : Fin d → ℝ) (i : Fin d) : pt x (lo i) = x i := by
  change (pair x (-x)) _ = _
  simp

omit [NeZero d] in
@[simp] theorem pt_hi (x : Fin d → ℝ) (i : Fin d) : pt x (hi i) = -x i := by
  change (pair x (-x)) _ = _
  simp

omit [NeZero d] in
theorem inner_pt (x y : Fin d → ℝ) : ⟪pt x, pt y⟫ = 2 * ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, sum_half, pt_lo, pt_hi, RCLike.inner_apply, conj_trivial]
  rw [two_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

omit [NeZero d] in
theorem toE_move (i : Fin d) : toE (move i) = pt (Pi.single i 1) := by
  ext j
  revert j; refine forall_half.2 ⟨fun j => ?_, fun j => ?_⟩ <;> simp [Pi.single_apply] <;>
    split_ifs <;> simp

omit [NeZero d] in
/-- A paired tangent vector has squared length two. -/
theorem inner_move (x : Fin d → ℝ) (i : Fin d) : ⟪pt x, toE (move i)⟫ = 2 * x i := by
  rw [toE_move, inner_pt]
  simp [Pi.single_apply]

namespace Boxes

variable (B : Boxes d)

theorem scaled_encode (k : ℕ) (p : Box (B.width k)) :
    (B.scale k : ℝ)⁻¹ • (toE (encode _ p).1 - toE (encode (B.width k) 0).1) =
      pt fun i => ((p i).val : ℝ) / B.scale k := by
  ext j
  revert j; refine forall_half.2 ⟨fun j => ?_, fun j => ?_⟩ <;> simp <;> ring

/-- The scaling limit of the boxes, with the corner `0` as base point. -/
noncomputable def limit : ScalingLimit B.family where
  base k := encode (B.width k) 0
  K := pt '' Icc 0 B.a
  isCompact := isCompact_Icc.image pt.continuous
  nontrivial := by
    obtain ⟨i, hi⟩ := B.exists_pos
    refine ⟨_, mem_image_of_mem _ (left_mem_Icc.2 fun i => B.a_nonneg i), _,
      mem_image_of_mem _ (right_mem_Icc.2 fun i => B.a_nonneg i), fun h => ?_⟩
    have := congrArg (fun x : E (d + d) => x (lo i)) h
    simp only [pt_lo, Pi.zero_apply] at this
    exact hi.ne this
  tendsto_hausdorffEDist := by
    let r (k : ℕ) := dist (fun i => (B.width k i : ℝ) / B.scale k) B.a + 1 / (B.scale k : ℝ)
    have hr : Tendsto r atTop (𝓝 0) := by
      have h1 := tendsto_iff_dist_tendsto_zero.1 (tendsto_pi_nhds.2 B.tendsto_width)
      have h2 : Tendsto (fun k => 1 / (B.scale k : ℝ)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp B.tendsto_scale).const_div_atTop 1
      simpa [r] using h1.add h2
    have hl : Tendsto (fun k => ENNReal.ofReal (‖pt (d := d)‖ * r k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hr.const_mul ‖pt (d := d)‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) fun k => ?_
    have hL : (0 : ℝ) < B.scale k := Nat.cast_pos.2 (B.scale_pos k)
    have hr0 : 0 ≤ r k := by positivity
    have hw (i) : |(B.width k i : ℝ) / B.scale k - B.a i| ≤
        dist (fun i => (B.width k i : ℝ) / B.scale k) B.a :=
      dist_le_pi_dist (fun i => (B.width k i : ℝ) / B.scale k) B.a i
    have close {x y : Fin d → ℝ} (h : ∀ i, |x i - y i| ≤ r k) :
        edist (pt x) (pt y) ≤ ENNReal.ofReal (‖pt (d := d)‖ * r k) := by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((pt.dist_le_opNorm x y).trans ?_)
      exact mul_le_mul_of_nonneg_left ((dist_pi_le_iff hr0).2 h) (norm_nonneg _)
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨p, rfl⟩ := (encode (B.width k)).surjective z
      refine ⟨pt fun i => min (((p i).val : ℝ) / B.scale k) (B.a i), mem_image_of_mem _
        ⟨fun i => le_min (by positivity) (B.a_nonneg i), fun i => min_le_right _ _⟩, ?_⟩
      refine (congrArg (edist · _) (B.scaled_encode k p)).trans_le (close fun i => ?_)
      have h1 : ((p i).val : ℝ) / B.scale k ≤ (B.width k i : ℝ) / B.scale k :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (p i).isLt) hL.le
      have h2 := (abs_le.1 (hw i)).2
      have h3 : (0 : ℝ) ≤ 1 / B.scale k := by positivity
      have h4 : 0 ≤ dist (fun i => (B.width k i : ℝ) / B.scale k) B.a := dist_nonneg
      simp only [r]
      rcases min_cases (((p i).val : ℝ) / B.scale k) (B.a i) with ⟨h, -⟩ | ⟨h, h'⟩ <;>
        rw [h, abs_le] <;> constructor <;> linarith
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      let p : Box (B.width k) := fun i =>
        ⟨min ⌊x i * B.scale k⌋₊ (B.width k i), Nat.lt_succ_of_le (min_le_right _ _)⟩
      refine ⟨_, ⟨encode _ p, rfl⟩, ?_⟩
      refine (congrArg (edist _ ·) (B.scaled_encode k p)).trans_le (close fun i => ?_)
      have h2 := abs_le.1 (hw i)
      have h3 : (0 : ℝ) < 1 / B.scale k := by positivity
      have h5 := Nat.floor_le (mul_nonneg (hx i) hL.le)
      have h6 := Nat.lt_floor_add_one (x i * B.scale k)
      have h7 : (⌊x i * B.scale k⌋₊ : ℝ) / B.scale k ≤ x i := (div_le_iff₀ hL).2 h5
      have h8 : x i < (⌊x i * B.scale k⌋₊ : ℝ) / B.scale k + 1 / B.scale k := by
        rw [← add_div, lt_div_iff₀ hL]; exact h6
      have h9 : x i ≤ B.a i := hx' i
      simp only [p, r, Nat.cast_min, ← min_div_div_right hL.le]
      rcases min_cases ((⌊x i * B.scale k⌋₊ : ℝ) / B.scale k) ((B.width k i : ℝ) / B.scale k)
        with ⟨h, -⟩ | ⟨h, h'⟩ <;> rw [h, abs_le] <;> constructor <;> linarith

theorem limit_subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (B.subseq φ hφ).limit = B.limit.subseq φ hφ := rfl

/-- The span of the body: collapsed coordinates vanish. -/
theorem mem_V {v : E (d + d)} : v ∈ B.limit.V ↔ ∃ x, (∀ i, B.a i = 0 → x i = 0) ∧ v = pt x := by
  constructor
  · intro h
    change v ∈ Submodule.span ℝ (pt '' Icc 0 B.a) at h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨x, fun i hi => le_antisymm ((hx.2 i).trans hi.le) (hx.1 i), rfl⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨y, hy, rfl⟩ := hw
      exact ⟨x + y, fun i hi => by simp [hx i hi, hy i hi], by simp⟩
    | smul c v _ hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨c • x, fun i hi => by simp [hx i hi], by simp⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← Finset.univ_sum_single x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : B.a i = 0
    · simp [hx i hi]
    · have h : pt (Pi.single i (x i)) = (x i / B.a i) • pt (Pi.single i (B.a i)) := by
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ hi]
      rw [h]
      refine Submodule.smul_mem _ _ (B.limit.K_subset_V (mem_image_of_mem _ ⟨?_, ?_⟩))
      · exact Pi.single_nonneg.2 (B.a_nonneg i)
      · intro j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simpa [hj] using B.a_nonneg j

end Boxes

end ReflectedFiber.Applications.BoxHeat
