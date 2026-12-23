import ReflectedFiber.Applications.UniformOrder
import FiberMix.Dilation
import Mathlib.Data.Sym.Card

/-!
# Dilations of a fixed right hand side

`paper/scale.tex`, "A scale for dilations", and `paper/benchmarks.tex`, "Feasible residue classes"
and "Counting a simplex of states". Let `P = {x ≥ 0 : A x = b}` be the real slice (`slopeBody`) and
`r = sliceDim D b` its dimension.

* `Feasible`: the positive integers `N` for which the fiber at `N b` is nonempty. Connectivity is not
  part of it.
* `exists_seeds`: integral points `w i ∈ F_{h b}`, `0 ≤ i ≤ r`, that are affinely independent.
  The vertices of `P` need not be integral.
* `feasible_residues`: a residue class modulo `h` without feasible members contributes nothing; in
  each other class the feasible members are exactly those from the smallest one on.
* `supAbs_le_diameter`: `D_N ≤ N Δ` with `Δ` the sup-norm diameter of `P`.
* `choose_le_card`: `M_N ≥ (j + r).choose r` for `N = n + j h`.
* `dilation_order`: `M_N ≍ N ^ r` and `D_N ≍ N` for all large feasible `N`, connected or not.
* `dilation_time`: the mixing times of both kernels have order `N² log (1 / ε)`, for connected fibers.
* `time_card`: `mix (1 / 4) ≍ M ^ (2 / r)`.
* `card_eq_one`, `feasible_eq_empty`: the cases `r = 0` and `P = ∅`.

The orders come from `FiberMix.dilate` and `FiberMix.dilate_times` (commit `570a7f57`).
-/

noncomputable section

open Filter Module Set Topology
open FiberMix (Between)
open ReflectedFiber.Contract (slopeBody)
open ReflectedFiber.Gaussian (fmMoves)

namespace ReflectedFiber.Dilation

variable {m n : ℕ} (D : MoveData m n) (b : Fin m → ℤ)

/-- The dimension of the real slice. -/
def sliceDim : ℕ := finrank ℝ (vectorSpan ℝ (slopeBody D b))

/-- The positive dilations with a nonempty fiber. -/
def Feasible : Set ℕ := {N | 0 < N ∧ (D.fiber ((N : ℤ) • b)).Nonempty}

variable {D b}

/-! ### Comparison with the upstream slice -/

theorem toLp_mem {x : Fin n → ℝ} :
    WithLp.toLp 2 x ∈ slopeBody D b ↔ x ∈ FiberMix.realSlice D.A b := Iff.rfl

theorem slopeBody_eq : slopeBody D b =
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm '' FiberMix.realSlice D.A b := by
  ext x
  exact ⟨fun h => ⟨WithLp.ofLp x, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

theorem sliceDim_eq : sliceDim D b = finrank ℝ (vectorSpan ℝ (FiberMix.realSlice D.A b)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have h : vectorSpan ℝ (slopeBody D b) =
      (vectorSpan ℝ (FiberMix.realSlice D.A b)).map (e : (Fin n → ℝ) →ₗ[ℝ] E n) := by
    rw [slopeBody_eq, vectorSpan, vectorSpan, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub e x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (map_sub e x y).symm⟩
  rw [sliceDim, h]
  exact LinearEquiv.finrank_map_eq e _

theorem bounded_realSlice (h : Bornology.IsBounded (slopeBody D b)) :
    FiberMix.BoundedRealSlice D.A b := by
  obtain ⟨R, hR⟩ := h.exists_norm_le
  refine ⟨R, fun x hx i => ?_⟩
  have h1 := PiLp.norm_apply_le (WithLp.toLp 2 x) i
  exact (le_abs_self _).trans (h1.trans (hR _ (toLp_mem.2 hx)))

theorem sliceDim_pos_iff : 0 < sliceDim D b ↔ (slopeBody D b).Nontrivial := by
  rw [sliceDim, Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero,
    vectorSpan_eq_bot_iff_subsingleton, Set.not_subsingleton_iff]

/-- A state of size `N` gives the point `z / N` of the real slice. -/
theorem inv_smul_mem {N : ℕ} (hN : 0 < N) {z : Fin n → ℤ} (hz : z ∈ D.fiber ((N : ℤ) • b)) :
    (N : ℝ)⁻¹ • toE z ∈ slopeBody D b := by
  have h := FiberMix.div_mem_realSlice hN (⟨z, hz⟩ : FiberMix.State D.A ((N : ℤ) • b))
  have e : (N : ℝ)⁻¹ • toE z = WithLp.toLp 2 fun i => (z i : ℝ) / N := by
    ext i; simp [div_eq_inv_mul]
  rw [e]
  exact h

/-- **The upper bound for the width**: `D_N ≤ N s` if `s` bounds the sup-norm diameter of the real
slice. There is no threshold for `N`. -/
theorem supAbs_le_diameter {s : ℝ}
    (hs : ∀ x ∈ slopeBody D b, ∀ y ∈ slopeBody D b, ∀ i, |x i - y i| ≤ s) {N : ℕ} (hN : 0 < N)
    {z w : Fin n → ℤ} (hz : z ∈ D.fiber ((N : ℤ) • b)) (hw : w ∈ D.fiber ((N : ℤ) • b))
    (i : Fin n) : (|z i - w i| : ℝ) ≤ N * s := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h := hs _ (inv_smul_mem hN hz) _ (inv_smul_mem hN hw) i
  simp only [PiLp.smul_apply, toE_apply, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hN')] at h
  rwa [inv_mul_le_iff₀ hN'] at h

/-! ### Feasible residue classes -/

variable (D b) in
/-- **Integral seeds.** `h` clears the denominators of `r + 1` affinely independent points. -/
theorem exists_seeds (hP : (slopeBody D b).Nonempty) :
    ∃ (h : ℕ) (w : Fin (sliceDim D b + 1) → Fin n → ℤ), 0 < h ∧
      (∀ i, w i ∈ D.fiber ((h : ℤ) • b)) ∧
      LinearIndependent ℝ fun i : Fin (sliceDim D b) => fun l => (w i.succ l : ℝ) - w 0 l := by
  obtain ⟨x, hx⟩ := hP
  obtain ⟨h, w, h0, h1, h2, h3⟩ := FiberMix.exists_rat_affine_points D.A b ⟨WithLp.ofLp x, hx⟩
  revert w
  rw [← sliceDim_eq]
  exact fun w h1 h2 h3 => ⟨h, w, h0, fun i => ⟨h1 i, h2 i⟩, h3⟩

theorem add_mem_fiber {b b' : Fin m → ℤ} {z w : Fin n → ℤ} (hz : z ∈ D.fiber b)
    (hw : w ∈ D.fiber b') : z + w ∈ D.fiber (b + b') :=
  ⟨add_nonneg hz.1 hw.1, by rw [Matrix.mulVec_add, hz.2, hw.2]⟩

theorem Feasible.add {N N' : ℕ} (h : N ∈ Feasible D b) (h' : N' ∈ Feasible D b) :
    N + N' ∈ Feasible D b := by
  obtain ⟨h0, z, hz⟩ := h
  obtain ⟨-, w, hw⟩ := h'
  refine ⟨by omega, z + w, ?_⟩
  have := add_mem_fiber hz hw
  rwa [← add_smul, ← Nat.cast_add] at this

/-- **Feasible residue classes.** The index set is nonempty, and in each residue class modulo `h`
that meets it, it consists of all members from the smallest one on. -/
theorem feasible_residues (hP : (slopeBody D b).Nonempty) : ∃ h ∈ Feasible D b,
    ∀ N₀ ∈ Feasible D b, ∃ a ∈ Feasible D b, a ≡ N₀ [MOD h] ∧
      ∀ N, N ≡ N₀ [MOD h] → (N ∈ Feasible D b ↔ a ≤ N) := by
  classical
  obtain ⟨h, w, h0, hw, -⟩ := exists_seeds D b hP
  have hh : h ∈ Feasible D b := ⟨h0, w 0, hw 0⟩
  refine ⟨h, hh, fun N₀ hN₀ => ?_⟩
  have hex : ∃ a, a ∈ Feasible D b ∧ a ≡ N₀ [MOD h] := ⟨N₀, hN₀, rfl⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, fun N hN => ⟨fun h => Nat.find_min' hex ⟨h, hN⟩, fun hle => ?_⟩⟩
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 (h2.trans hN.symm)
  have key (j : ℕ) : Nat.find hex + h * j ∈ Feasible D b := by
    induction j with
    | zero => simpa using h1
    | succ j ih => rw [Nat.mul_succ, ← add_assoc]; exact Feasible.add ih hh
  rw [show N = Nat.find hex + h * j by omega]
  exact key j

/-- An empty real slice has no positive feasible dilation. -/
theorem feasible_eq_empty (hP : slopeBody D b = ∅) : Feasible D b = ∅ :=
  eq_empty_of_forall_notMem fun N ⟨h0, z, hz⟩ => by
    have := inv_smul_mem h0 hz
    rwa [hP] at this

/-- If the slice is a point, every feasible dilation has exactly one state. -/
theorem card_eq_one (hP : (slopeBody D b).Subsingleton) {N : ℕ} (hN : N ∈ Feasible D b) :
    (D.fiber ((N : ℤ) • b)).ncard = 1 := by
  obtain ⟨h0, z, hz⟩ := hN
  refine ncard_eq_one.2 ⟨z, Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 hz)⟩
  have h1 := hP (inv_smul_mem h0 hw) (inv_smul_mem h0 hz)
  have h2 : toE w = toE z :=
    smul_right_injective _ (inv_ne_zero (Nat.cast_ne_zero.2 h0.ne')) h1
  refine mem_singleton_iff.2 (funext fun i => ?_)
  have := congrArg (fun x : E n => x i) h2
  simpa using this

/-! ### Counting a simplex of states -/

/-- **The simplex count.** All combinations of `j` seeds, added to one state of size `N₀`, are
different states of size `N₀ + j h`. -/
theorem choose_le_card {h : ℕ} {r : ℕ} {w : Fin (r + 1) → Fin n → ℤ}
    (hw : ∀ i, w i ∈ D.fiber ((h : ℤ) • b))
    (hli : LinearIndependent ℝ fun i : Fin r => fun l => (w i.succ l : ℝ) - w 0 l) {N₀ : ℕ}
    (hN₀ : (D.fiber ((N₀ : ℤ) • b)).Nonempty) (j : ℕ)
    (hfin : (D.fiber (((N₀ + j * h : ℕ) : ℤ) • b)).Finite) :
    (j + r).choose r ≤ (D.fiber (((N₀ + j * h : ℕ) : ℤ) • b)).ncard := by
  classical
  obtain ⟨z, hz⟩ := hN₀
  let f (s : Sym (Fin (r + 1)) j) : Fin n → ℤ := z + ∑ i, (s : Multiset (Fin (r + 1))).count i • w i
  have hsum (s : Sym (Fin (r + 1)) j) :
      ∑ i, (s : Multiset (Fin (r + 1))).count i = j := by
    rw [Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _]
    exact s.2
  have hf (s) : f s ∈ D.fiber (((N₀ + j * h : ℕ) : ℤ) • b) := by
    refine ⟨add_nonneg hz.1 (Finset.sum_nonneg fun i _ => nsmul_nonneg (hw i).1 _), ?_⟩
    have h1 (i) : D.A.mulVec ((s : Multiset (Fin (r + 1))).count i • w i) =
        ((s : Multiset (Fin (r + 1))).count i : ℤ) • (h : ℤ) • b := by
      rw [Matrix.mulVec_smul, (hw i).2, natCast_zsmul, natCast_zsmul]
    rw [Matrix.mulVec_add, hz.2, Matrix.mulVec_sum, Finset.sum_congr rfl fun i _ => h1 i,
      ← Finset.sum_smul, ← Nat.cast_sum, hsum, smul_smul, ← add_smul]
    push_cast
    rfl
  have hinj : Function.Injective f := by
    intro s t hst
    set c : Fin (r + 1) → ℤ := fun i =>
      ((s : Multiset (Fin (r + 1))).count i : ℤ) - (t : Multiset (Fin (r + 1))).count i with hc
    have c0 : ∑ i, c i = 0 := by
      simp only [hc, Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, sub_self]
    have c1 (l : Fin n) : ∑ i, c i * w i l = 0 := by
      have := congrFun (add_left_cancel hst) l
      simp only [Finset.sum_apply, nsmul_eq_mul] at this
      simp only [hc, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact this
    rw [Fin.sum_univ_succ] at c0
    have c2 : ∑ i : Fin r, (c i.succ : ℝ) • (fun l => (w i.succ l : ℝ) - w 0 l) = 0 := by
      funext l
      have h1 := c1 l
      rw [Fin.sum_univ_succ] at h1
      have h2 : ∑ i : Fin r, c i.succ * (w i.succ l - w 0 l) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        linear_combination h1 - w 0 l * c0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact_mod_cast h2
    have c3 (i : Fin r) : c i.succ = 0 := by
      exact_mod_cast Fintype.linearIndependent_iff.1 hli _ c2 i
    have c4 : c 0 = 0 := by simpa [c3] using c0
    refine Sym.ext (Multiset.ext.2 fun i => ?_)
    have : c i = 0 := Fin.cases c4 c3 i
    simp only [hc] at this
    omega
  have h1 := Set.ncard_le_ncard (s := range f) (by rintro _ ⟨s, rfl⟩; exact hf s) hfin
  rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin] at h1
  have h2 : (r + 1 + j - 1).choose j = (j + r).choose r := by
    rw [show r + 1 + j - 1 = j + r by omega, ← Nat.choose_symm_add]
  exact h2 ▸ h1

/-! ### Orders -/

/-- **Width and number of states of the dilations**, without assuming connectivity. -/
theorem dilation_order (hb : Bornology.IsBounded (slopeBody D b)) (hP : (slopeBody D b).Nontrivial) :
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ N ∈ Feasible D b, N₀ ≤ N →
      (D.fiber ((N : ℤ) • b)).Finite ∧ (D.fiber ((N : ℤ) • b)).Nontrivial ∧
      Between c C ((D.fiber ((N : ℤ) • b)).ncard : ℝ) ((N : ℝ) ^ sliceDim D b) ∧
      (∀ z ∈ D.fiber ((N : ℤ) • b), ∀ w ∈ D.fiber ((N : ℤ) • b),
        (Geometry.supAbs (z - w) : ℝ) ≤ C * N) ∧
      ∃ z ∈ D.fiber ((N : ℤ) • b), ∃ w ∈ D.fiber ((N : ℤ) • b),
        c * N ≤ (Geometry.supAbs (z - w) : ℝ) := by
  obtain ⟨x, hx⟩ := hP.nonempty
  obtain ⟨c, C, N₀, hc, hC, -, H⟩ := FiberMix.dilate D.A b ⟨WithLp.ofLp x, hx⟩
    (bounded_realSlice hb) (sliceDim_eq (D := D) (b := b) ▸ sliceDim_pos_iff.2 hP)
  refine ⟨c, C, N₀, hc, hC, fun N hN hle => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := H N hle hN.2.to_subtype
  rw [← sliceDim_eq] at h4
  have hfin : (D.fiber ((N : ℤ) • b)).Finite := Set.finite_coe_iff.1 h1
  have hcard : Fintype.card (FiberMix.State D.A ((N : ℤ) • b)) =
      (D.fiber ((N : ℤ) • b)).ncard := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]; rfl
  rw [hcard] at h4
  have hsup (z w : FiberMix.State D.A ((N : ℤ) • b)) :
      Geometry.supAbs (z.1 - w.1) ≤ FiberMix.D D.A ((N : ℤ) • b) :=
    Finset.sup_le fun i _ => FiberMix.natAbs_le_D z w i
  refine ⟨hfin, nontrivial_coe_sort.1 h2, h4, fun z hz w hw => ?_, ?_⟩
  · exact (Nat.cast_le.2 (hsup ⟨z, hz⟩ ⟨w, hw⟩)).trans h3.2
  · obtain ⟨i, z, w, hzw⟩ := FiberMix.exists_D_eq (FiberMix.D_pos_iff.2 h2)
    refine ⟨z.1, z.2, w.1, w.2, h3.1.trans (Nat.cast_le.2 ?_)⟩
    have := Geometry.abs_le_supAbs (z.1 - w.1) i
    rw [Pi.sub_apply, ← hzw] at this
    exact_mod_cast (le_abs_self _).trans this

/-- **The scale for dilations.** The constants depend on the matrix, the moves and `b` only. -/
theorem dilation_time (hb : Bornology.IsBounded (slopeBody D b)) (hP : (slopeBody D b).Nontrivial) :
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < N₀ ∧ ∀ N ≥ N₀, ∀ S : SingleFiber D,
      S.rhs = (N : ℤ) • b → 1 < S.card ∧ Between c C (S.width : ℝ) N ∧
        Between c C (S.card : ℝ) ((N : ℝ) ^ sliceDim D b) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
          Between c C (S.mixTime S.P ε : ℝ) ((N : ℝ) ^ 2 * Real.log (1 / ε)) ∧
          Between c C (S.mixTime S.K ε : ℝ) ((N : ℝ) ^ 2 * Real.log (1 / ε)) := by
  obtain ⟨x, hx⟩ := hP.nonempty
  obtain ⟨c, C, N₀, hc, hC, h0, H⟩ := FiberMix.dilate_times D.A (fmMoves D) b ⟨WithLp.ofLp x, hx⟩
    (bounded_realSlice hb) (sliceDim_eq (D := D) (b := b) ▸ sliceDim_pos_iff.2 hP)
  refine ⟨c, C, N₀, hc, hC, h0, fun N hN S hS => ?_⟩
  obtain ⟨b', hfin, hne, hpre⟩ := S
  obtain rfl : b' = (N : ℤ) • b := hS
  obtain ⟨T, hT, h1, h2, h3⟩ := H N hN hne.to_subtype
    ((Gaussian.fm_graph_eq (D := D) _).symm ▸ SingleFiber.connected ⟨_, hfin, hne, hpre⟩)
  obtain ⟨b'', hgood⟩ := T
  obtain rfl : b'' = (N : ℤ) • b := hT
  set S : SingleFiber D := ⟨(N : ℤ) • b, hfin, hne, hpre⟩
  have hcard : 1 < S.card := S.one_lt_card_iff.2 hgood.2.1
  rw [← sliceDim_eq] at h2
  refine ⟨hcard, h1, h2, fun ε e0 e1 => ?_⟩
  obtain ⟨⟨t, a, a'⟩, ⟨t', c', c''⟩⟩ := h3 ε e0 e1
  rw [← (S.hit_slice_P hcard e0).1 a] at a'
  rw [← (S.hit_slice_K hcard e0).1 c'] at c''
  exact ⟨a', c''⟩

/-- **The smallest exponent** `2 / r` of co:size, with `r` the dimension of the slice, is attained
along the dilations at the precision `1 / 4`. -/
theorem time_card (hb : Bornology.IsBounded (slopeBody D b)) (hP : (slopeBody D b).Nontrivial) :
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < N₀ ∧ ∀ N ≥ N₀, ∀ S : SingleFiber D,
      S.rhs = (N : ℤ) • b →
        Between c C (S.mixTime S.P (1 / 4) : ℝ) ((S.card : ℝ) ^ (2 / (sliceDim D b : ℝ))) ∧
        Between c C (S.mixTime S.K (1 / 4) : ℝ) ((S.card : ℝ) ^ (2 / (sliceDim D b : ℝ))) := by
  obtain ⟨c, C, N₀, hc, hC, h0, H⟩ := dilation_time hb hP
  have hr : (0 : ℝ) < sliceDim D b := Nat.cast_pos.2 (sliceDim_pos_iff.2 hP)
  set p : ℝ := 2 / (sliceDim D b : ℝ) with hp
  have hp0 : 0 < p := by positivity
  have hl : 0 < Real.log (1 / (1 / 4)) := Real.log_pos (by norm_num)
  set l := Real.log (1 / (1 / 4))
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc _
  have hCp : 0 < C ^ p := Real.rpow_pos_of_pos hC _
  refine ⟨c * l / C ^ p, C * l / c ^ p, N₀, by positivity, by positivity, h0, fun N hN S hS => ?_⟩
  obtain ⟨-, -, ⟨m1, m2⟩, ht⟩ := H N hN S hS
  obtain ⟨tP, tK⟩ := ht (1 / 4) (by norm_num) le_rfl
  have hNr : (((N : ℝ) ^ sliceDim D b) ^ p) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), hp, mul_div_cancel₀ _ hr.ne']
    exact Real.rpow_two _
  have u1 : c ^ p * (N : ℝ) ^ 2 ≤ (S.card : ℝ) ^ p := by
    rw [← hNr, ← Real.mul_rpow hc.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) m1 hp0.le
  have u2 : (S.card : ℝ) ^ p ≤ C ^ p * (N : ℝ) ^ 2 := by
    rw [← hNr, ← Real.mul_rpow hC.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) m2 hp0.le
  have key {T : ℝ} (hT : Between c C T ((N : ℝ) ^ 2 * l)) :
      Between (c * l / C ^ p) (C * l / c ^ p) T ((S.card : ℝ) ^ p) := by
    constructor
    · refine le_trans ?_ hT.1
      rw [div_mul_eq_mul_div, div_le_iff₀ hCp]
      calc c * l * (S.card : ℝ) ^ p ≤ c * l * (C ^ p * (N : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    · refine hT.2.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
      calc C * ((N : ℝ) ^ 2 * l) * c ^ p = C * l * (c ^ p * (N : ℝ) ^ 2) := by ring
        _ ≤ _ := by gcongr
  exact ⟨key tP, key tK⟩

end ReflectedFiber.Dilation
