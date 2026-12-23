import ReflectedFiber.Applications.StripSpeed.Limit

namespace ReflectedFiber.Applications.StripSpeed
open Filter
noncomputable section
variable {w φ : ℕ → ℕ} (hφ : StrictMono φ)

theorem maximum (w : ℕ → ℕ) (k : ℕ) (i : Fin 4) :
    (family w).coordMax k i = if i.val < 2 then (w k : ℤ) else ((k+1 : ℕ) : ℤ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro z _
    have h := mem.mp (show z.val ∈ X (w k) (k+1) from z.property)
    fin_cases i <;> simp <;> omega
  · have aux (p : Box (w k) (k+1)) :
        (encode _ _ p).val i ≤ (family w).coordMax k i :=
      Finset.le_sup' (fun z : (family w).State k => z.val i) (Finset.mem_univ (α := (family w).State k) (encode _ _ p))
    have a := aux (0,0)
    have b := aux (Fin.last _, Fin.last _)
    fin_cases i <;> simp [encode] at a b ⊢ <;> omega

def wideLabels (hw : Tendsto (w ∘ φ) atTop atTop) :
    BoundedLabels ((family w).subseq φ hφ) where
  H := ∅
  bounded := by simp
  diverging i _ := by
    change Tendsto (fun k => (family w).coordMax (φ k) i) _ _
    simp only [maximum]
    split
    · exact tendsto_natCast_atTop_atTop.comp hw
    · exact tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  Y := {0}
  shift := 0
  image_eq k := by
    classical
    ext f
    simp [Subsingleton.elim f 0, show ∀ z : ((family w).subseq φ hφ).State k,
      restr ∅ z.val = 0 from fun _ => Subsingleton.elim _ _]

def short : Finset (Fin 4) := {0,1}
def layer (m a : ℕ) : short → ℤ := fun i => if i.val = 0 then a else (m : ℤ)-a

def fixedLabels {m : ℕ} (hw : ∀ k, w (φ k) = m) :
    BoundedLabels ((family w).subseq φ hφ) where
  H := short
  bounded i hi := by
    refine ⟨m, fun k => ?_⟩
    change (family w).coordMax (φ k) i ≤ _
    rw [maximum, hw]
    fin_cases i <;> simp [short] at hi ⊢
  diverging i hi := by
    have h : ¬ i.val < 2 := by fin_cases i <;> simp [short] at hi ⊢
    change Tendsto (fun k => (family w).coordMax (φ k) i) _ _
    simp only [maximum, ite_eq_right h]
    exact tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  Y := (Finset.range (m+1)).image (layer m)
  shift := 0
  image_eq k := by
    classical
    ext f
    simp only [Pi.zero_apply, add_zero, Finset.image_id', Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_range]
    have e := hw k
    constructor
    · rintro ⟨z,rfl⟩
      have hz := mem.mp (show z.val ∈ X (w (φ k)) (φ k+1) from z.property)
      refine ⟨(z.val 0).toNat, by omega, ?_⟩
      funext ⟨i,hi⟩
      simp [short] at hi
      rcases hi with rfl|rfl <;> simp [layer,restr] <;> omega
    · rintro ⟨a,ha,rfl⟩
      refine ⟨encode (w (φ k)) (φ k+1) (⟨a,by omega⟩,0), ?_⟩
      funext ⟨i,hi⟩
      simp [short] at hi
      rcases hi with rfl|rfl <;> simp [layer,restr,encode,e]
end
end ReflectedFiber.Applications.StripSpeed
