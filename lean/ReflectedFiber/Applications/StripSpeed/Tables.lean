import ReflectedFiber.Applications.StripSpeed.Model

namespace ReflectedFiber.Applications.StripSpeed
abbrev Row := Fin 3 → ℕ
abbrev Table (m n : ℕ) := {p : Row × Row //
  p.1 0 + p.1 1 + p.1 2 = n+m ∧ p.2 0 + p.2 1 + p.2 2 = 2*n ∧
  p.1 0 + p.2 0 = m ∧ p.1 1 + p.2 1 = n ∧ p.1 2 + p.2 2 = 2*n}

variable {m n : ℕ}
def rectangle (h : m ≤ n) : Table m n ≃ Box m n where
  toFun p := (⟨p.val.1 0, by have := p.property; omega⟩,
    ⟨p.val.1 1, by have := p.property; omega⟩)
  invFun p := ⟨(![p.1.val,p.2.val,n+m-p.1.val-p.2.val],
    ![m-p.1.val,n-p.2.val,n-m+p.1.val+p.2.val]), by simp; omega⟩
  left_inv p := by
    have := p.property
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp <;> omega
  right_inv p := rfl

def iso (h : m ≤ n) := (rectangle h).trans (encode m n)

theorem width (h : m ≤ n) :
    (∀ p q : Table m n, ∀ i, p.val.1 i ≤ q.val.1 i + (n+m) ∧
      p.val.2 i ≤ q.val.2 i + (n+m)) ∧
    ∃ p q : Table m n, p.val.1 2 = q.val.1 2 + (n+m) := by
  constructor
  · intro p q i
    have := p.property
    have hq := q.property
    fin_cases i <;> simp <;> omega
  · refine ⟨(rectangle h).symm (0,0), (rectangle h).symm (Fin.last _,Fin.last _), ?_⟩
    change n+m-0-0 = n+m-m-n+(n+m)
    omega

def transfer (p q : Table m n) :=
  step ((q.val.1 0 : ℤ)-p.val.1 0) ((q.val.1 1 : ℤ)-p.val.1 1)

open Classical in
theorem probability (h : m ≤ n) (p q : Table m n) :
    Walk.transition D ![m,n] (iso h p) (iso h q) =
    if p = q then 1 / 2 + ((6 - Walk.degree (iso h p) : ℕ) : ℝ) * (1 / 12)
    else if transfer p q ∨ transfer q p then 1 / 12 else 0 := by
  have hs : D.s = 3 := by decide
  split
  · subst q
    rw [Walk.transition_self_eq_rejected, hs]
    norm_num
  next hp =>
    have ha : (D.fiberGraph ![m,n]).Adj (iso h p) (iso h q) ↔ transfer p q ∨ transfer q p :=
      or_congr (forward (rectangle h p) (rectangle h q)) (forward (rectangle h q) (rectangle h p))
    rw [Walk.transition_of_ne ((iso h).injective.ne hp), hs]
    simp [ha]
    norm_num

end ReflectedFiber.Applications.StripSpeed
