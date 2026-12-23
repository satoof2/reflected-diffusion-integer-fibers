module

public import ReflectedFiber.Applications.FiniteCells.Effective
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact certificates for the minimum in Theorem A

The labels are coded by the lists of their entries. Given a test covector `a`, a potential `F / q`
and integers `j`, `s`, the Boolean `certifies` recomputes all currents from scratch, as
`paper/check_cells.py` does. It checks that the divergence is zero at every label, including the
anchor, that the total displacement is a multiple of `a`, and the value. `isLeast_of_certifies`
turns this into the minimum in Theorem A for every `V` containing `a`. The simplification `λ = A`
of the code is therefore checked, not assumed.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.FiniteCells

variable {m n : ℕ}

/-- Translation of a coded label. -/
def shift (c h : List ℤ) : List ℤ := List.zipWith (· + ·) c h

/-- The code of a label: its entries in the order `hs`. -/
def enc (hs : List (Fin n)) {H : Finset (Fin n)} (y : H → ℤ) : List ℤ :=
  hs.map fun i => if h : i ∈ H then y ⟨i, h⟩ else 0

/-- `codes` lists the codes of the labels `Y` without repetition. -/
structure Encodes (hs : List (Fin n)) (codes : List (List ℤ)) {H : Finset (Fin n)}
    (Y : Finset (H → ℤ)) : Prop where
  mem_hs : ∀ i, i ∈ hs ↔ i ∈ H
  nodup : codes.Nodup
  surj : ∀ c ∈ codes, ∃ y : H → ℤ, enc hs y = c
  mem : ∀ y, y ∈ Y ↔ enc hs y ∈ codes

theorem enc_add {hs : List (Fin n)} {H : Finset (Fin n)} (h : ∀ i, i ∈ hs ↔ i ∈ H) (y : H → ℤ)
    (g : Fin n → ℤ) : enc hs (y + restr H g) = shift (enc hs y) (hs.map g) := by
  rw [shift, enc, enc, List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun i hi => ?_
  have := (h i).1 hi
  simp [this, restr]

theorem enc_injective {hs : List (Fin n)} {H : Finset (Fin n)} (h : ∀ i, i ∈ hs ↔ i ∈ H) :
    Function.Injective (enc hs : (H → ℤ) → List ℤ) := by
  intro y y' e
  funext ⟨i, hi⟩
  have := List.map_inj_left.1 e i ((h i).2 hi)
  simpa [hi] using this

theorem enc_restr {hs : List (Fin n)} {H : Finset (Fin n)} (h : ∀ i, i ∈ hs ↔ i ∈ H)
    (z : Fin n → ℤ) : enc hs (restr H z) = hs.map z :=
  List.map_congr_left fun i hi => by simp [(h i).1 hi, restr]

/-- The labels with codes in a list of vectors restricted to `hs`. -/
theorem encodes_image {hs : List (Fin n)} {codes : List (List ℤ)} (h1 : hs.Nodup)
    (h2 : codes.Nodup) (h3 : ∀ c ∈ codes, c.length = hs.length) :
    Encodes hs codes (codes.map fun c (i : hs.toFinset) => c.getD (hs.idxOf i.1) 0).toFinset := by
  have hmem : ∀ i, i ∈ hs ↔ i ∈ hs.toFinset := fun i => List.mem_toFinset.symm
  have key (c) (hc : c ∈ codes) :
      enc hs (fun i : hs.toFinset => c.getD (hs.idxOf i.1) 0) = c := by
    refine List.ext_getElem (by simp [enc, h3 c hc]) fun k hk hk' => ?_
    have hk1 : k < hs.length := by simpa [enc] using hk
    simp only [enc, List.getElem_map, List.mem_toFinset, List.getElem_mem, dite_true,
      h1.idxOf_getElem]
    exact List.getD_eq_getElem _ _ hk'
  refine ⟨hmem, h2, fun c hc => ⟨_, key c hc⟩, fun y => ?_⟩
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [key c hc]
  · exact fun h => ⟨_, h, enc_injective hmem (key _ h)⟩

section Sums

variable {hs : List (Fin n)} {codes : List (List ℤ)} {H : Finset (Fin n)} {Y : Finset (H → ℤ)}

theorem Encodes.sum_eq (h : Encodes hs codes Y) (Φ : List ℤ → ℝ) :
    ∑ y ∈ Y, Φ (enc hs y) = (codes.map Φ).sum := by
  rw [← List.sum_toFinset Φ h.nodup]
  refine sum_nbij (enc hs) (fun y hy => List.mem_toFinset.2 ((h.mem y).1 hy))
    ((enc_injective h.mem_hs).injOn) (fun c hc => ?_) fun _ _ => rfl
  have hc := List.mem_toFinset.1 hc
  obtain ⟨y, rfl⟩ := h.surj c hc
  exact ⟨y, (h.mem y).2 hc, rfl⟩

theorem Encodes.card_eq (h : Encodes hs codes Y) : #Y = codes.length := by
  have := h.sum_eq fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
  exact_mod_cast this

theorem sum_map_ite {β : Type*} (p : β → Prop) [DecidablePred p] (Ψ : β → ℝ) (cs : List β) :
    (cs.map fun c => if p c then Ψ c else 0).sum = ((cs.filter fun c => p c).map Ψ).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : p c
    · simp [h, ih]
    · simp [h, ih]

theorem sum_flatMap_real {β γ : Type*} (E : List β) (G : β → List γ) (Ψ : γ → ℝ) :
    ((E.flatMap G).map Ψ).sum = (E.map fun e => ((G e).map Ψ).sum).sum := by
  induction E with
  | nil => rfl
  | cons e E ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

theorem sum_map_sub_real {β : Type*} (E : List β) (Φ Ψ : β → ℝ) :
    (E.map fun e => Φ e - Ψ e).sum = (E.map Φ).sum - (E.map Ψ).sum := by
  induction E with
  | nil => simp
  | cons e E ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The coded edges: the move, the initial label and the final label. -/
def edges (hs : List (Fin n)) (ms : List (Fin n → ℤ)) (codes : List (List ℤ)) :
    List ((Fin n → ℤ) × List ℤ × List ℤ) :=
  ms.flatMap fun g => (codes.filter fun c => shift c (hs.map g) ∈ codes).map fun c =>
    (g, c, shift c (hs.map g))

/-- The sums over edge types in Theorem A are sums over the coded edges. -/
theorem Encodes.sum_edges (h : Encodes hs codes Y) {D : MoveData m n} {ms : List (Fin n → ℤ)}
    (hms : ms.Nodup) (hD : D.moves = ms.toFinset)
    (Φ : (Fin n → ℤ) × List ℤ × List ℤ → ℝ) :
    ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, Φ (g, enc hs y, enc hs (y + restr H g)) =
      ((edges hs ms codes).map Φ).sum := by
  rw [hD, List.sum_toFinset _ hms, edges, sum_flatMap_real]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [sum_filter, List.map_map]
  have h1 := h.sum_eq fun c => if shift c (hs.map g) ∈ codes then
    Φ (g, c, shift c (hs.map g)) else 0
  have h2 : ∀ y : H → ℤ, (if y + restr H g ∈ Y then Φ (g, enc hs y, enc hs (y + restr H g))
      else 0) = if shift (enc hs y) (hs.map g) ∈ codes then
        Φ (g, enc hs y, shift (enc hs y) (hs.map g)) else 0 := fun y => by
    simp only [h.mem, enc_add h.mem_hs]
  simp only [h2]
  rw [h1, sum_map_ite]
  rfl

end Sums

/-- The current on an edge, multiplied by the common denominator `q`. -/
def flow (a : Fin n → ℤ) (F : List ℤ → ℤ) (q : ℤ) (e : (Fin n → ℤ) × List ℤ × List ℤ) : ℤ :=
  q * ∑ i, a i * e.1 i + F e.2.2 - F e.2.1

/-- All currents are recomputed. The three conditions are zero divergence at every label, total
displacement `j a`, and total square `s`. -/
def certifies (hs : List (Fin n)) (ms : List (Fin n → ℤ)) (codes : List (List ℤ))
    (a : Fin n → ℤ) (F : List ℤ → ℤ) (q j s : ℤ) : Bool :=
  let L := (edges hs ms codes).map fun e => (e, flow a F q e)
  (codes.all fun w => decide ((L.map fun e => if e.1.2.1 = w then e.2 else 0).sum =
      (L.map fun e => if e.1.2.2 = w then e.2 else 0).sum)) &&
    (decide (∀ i, (L.map fun e => e.2 * e.1.1 i).sum = j * a i) &&
      decide ((L.map fun e => e.2 ^ 2).sum = s))

section Lists

variable {β : Type*}

theorem cast_sum_map (E : List β) (Ψ : β → ℤ) :
    ((E.map Ψ).sum : ℝ) = (E.map fun e => (Ψ e : ℝ)).sum := by
  rw [Int.cast_list_sum, List.map_map]
  rfl

/-- Grouping a sum over edges by one endpoint. -/
theorem sum_fiberwise_list {γ : Type*} [DecidableEq γ] (W : Finset γ) (E : List β) (u : β → γ)
    (hu : ∀ e ∈ E, u e ∈ W) (r φ : _ → ℝ) (φ' : γ → ℝ) (hφ : φ = fun e => φ' (u e)) :
    (E.map fun e => r e * φ e).sum =
      ∑ w ∈ W, φ' w * (E.map fun e => if u e = w then r e else 0).sum := by
  subst hφ
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun e he => hu e (List.mem_cons_of_mem _ he)]
    congr 1
    simp only [mul_ite, mul_zero, sum_ite_eq, hu e List.mem_cons_self, ite_true]
    ring

end Lists

theorem mem_edges {hs : List (Fin n)} {ms : List (Fin n → ℤ)} {codes : List (List ℤ)}
    {e : (Fin n → ℤ) × List ℤ × List ℤ} (h : e ∈ edges hs ms codes) :
    e.2.1 ∈ codes ∧ e.2.2 ∈ codes := by
  obtain ⟨g, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  simpa using hc

/-- **Soundness.** A verified certificate gives the minimum in Theorem A, including the factor
`p / |Y|`, for every multiple of the test covector and every span containing it. -/
theorem isLeast_of_certifies {D : MoveData m n} {hs : List (Fin n)} {ms : List (Fin n → ℤ)}
    {codes : List (List ℤ)} {H : Finset (Fin n)} {Y : Finset (H → ℤ)} (h : Encodes hs codes Y)
    (hms : ms.Nodup) (hD : D.moves = ms.toFinset) (h0 : codes ≠ []) {a : Fin n → ℤ}
    {F : List ℤ → ℤ} {q j s : ℤ} (hq : q ≠ 0) (hc : certifies hs ms codes a F q j s = true)
    {V : Submodule ℝ (E n)} (ha : toE a ∈ V) (t : ℝ) :
    IsLeast (D.cellValues V H Y ⟨t • toE a, V.smul_mem t ha⟩)
      (D.prob / codes.length * (t ^ 2 * (s / q ^ 2))) := by
  simp only [certifies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.map_map,
    Function.comp_def] at hc
  obtain ⟨hdiv, hdrift, hsq⟩ := hc
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  set L := edges hs ms codes with hL
  set κ : ℝ := t / q with hκ
  let r (e : (Fin n → ℤ) × List ℤ × List ℤ) : ℝ := flow a F q e
  let f (y : H → ℤ) : ℝ := κ * F (enc hs y)
  have hincr (g : Fin n → ℤ) (y : H → ℤ) :
      incr H (t • toE a) f g y = κ * r (g, enc hs y, enc hs (y + restr H g)) := by
    have h1 : ⟪toE a, toE g⟫ = ∑ i, (a i : ℝ) * g i := by
      simp [PiLp.inner_apply, mul_comm]
    simp only [incr, f, r, flow, real_inner_smul_left, h1, hκ]
    push_cast
    field_simp
  have hY : Y.Nonempty := by
    rw [← card_pos, h.card_eq]
    exact List.length_pos_iff.2 h0
  have hcost : D.cellCost H Y (t • toE a) f = t ^ 2 * (s / q ^ 2) := by
    have h1 := h.sum_edges hms hD fun e => (κ * r e) ^ 2
    rw [cellCost_eq_cross]
    simp only [cross, hincr, ← sq]
    rw [h1]
    simp only [mul_pow, List.sum_map_mul_left]
    have h2 := cast_sum_map L fun e => flow a F q e ^ 2
    rw [hsq] at h2
    push_cast at h2
    rw [← h2, hκ]
    ring
  have h1 : ∀ φ, gradPair D H Y (t • toE a) f φ = 0 := by
    intro φ
    let φ' : List ℤ → ℝ := Function.extend (enc hs) φ 0
    have hφ (y : H → ℤ) : φ y = φ' (enc hs y) := ((enc_injective h.mem_hs).extend_apply _ _ _).symm
    have h2 := h.sum_edges hms hD fun e => κ * r e * (φ' e.2.2 - φ' e.2.1)
    simp only [gradPair, hincr, hφ]
    rw [h2]
    have h3 : (fun e : (Fin n → ℤ) × List ℤ × List ℤ => κ * r e * (φ' e.2.2 - φ' e.2.1)) =
        fun e => κ * (r e * φ' e.2.2 - r e * φ' e.2.1) := by funext e; ring
    rw [h3, List.sum_map_mul_left, sum_map_sub_real]
    rw [sum_fiberwise_list codes.toFinset L (fun e => e.2.2)
        (fun e he => List.mem_toFinset.2 (mem_edges he).2) r _ φ' rfl,
      sum_fiberwise_list codes.toFinset L (fun e => e.2.1)
        (fun e he => List.mem_toFinset.2 (mem_edges he).1) r _ φ' rfl, ← sum_sub_distrib]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun w hw => ?_)
    have h4 := congrArg (Int.cast : ℤ → ℝ) (hdiv w (List.mem_toFinset.1 hw))
    rw [cast_sum_map, cast_sum_map] at h4
    push_cast at h4
    rw [← h4, sub_self]
  have h2 : drift D H Y (t • toE a) f = (κ * j) • toE a := by
    ext i
    have h3 := h.sum_edges hms hD fun e => κ * r e * e.1 i
    have h4 : (drift D H Y (t • toE a) f) i = ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y,
        κ * r (g, enc hs y, enc hs (y + restr H g)) * g i := by
      change EuclideanSpace.proj (𝕜 := ℝ) i (drift D H Y (t • toE a) f) = _
      simp only [drift, map_sum, map_smul, hincr, smul_eq_mul]
      rfl
    rw [h4, h3]
    simp only [mul_assoc, List.sum_map_mul_left]
    have h5 := cast_sum_map L fun e => flow a F q e * e.1 i
    rw [hdrift i] at h5
    push_cast at h5
    rw [← h5, PiLp.smul_apply, toE_apply, smul_eq_mul, mul_assoc]
  have h3 := (isLeast_cellValues_iff (D := D) hY V).2 ⟨h1, h2 ▸ V.smul_mem _ ha⟩
  rw [hcost, h.card_eq] at h3
  convert h3 using 2
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨t • toE a, V.smul_mem t ha⟩ : V)).symm

end ReflectedFiber.FiniteCells
