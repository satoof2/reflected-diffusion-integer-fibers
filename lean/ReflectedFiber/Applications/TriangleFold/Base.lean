module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace ReflectedFiber.TriangleFold
open Real MeasureTheory

abbrev Row := Fin 3 → ℕ
def tables (n : ℕ) := {p : Row × Row // p.1 0 + p.1 1 + p.1 2 = n ∧
  p.2 0 + p.2 1 + p.2 2 = 2*n ∧ ∀ i, p.1 i + p.2 i = n}

def firstRow (n : ℕ) : tables n ≃ {r : Row // r 0 + r 1 + r 2 = n} where
  toFun p := ⟨p.val.1, p.property.1⟩
  invFun r := ⟨(r.val, fun i => n - r.val i), by
    have h := r.property
    refine ⟨h, by dsimp; omega, ?_⟩
    intro i
    fin_cases i <;> simp <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext i
    have h := p.property.2.2 i
    dsimp
    omega
  right_inv _ := rfl

-- Quadratic symbol of the six ordered transfers on the tangent plane.
theorem clock (x y z : ℝ) (h : x+y+z = 0) :
    3^2 * (1/2) * ((1/2)/3/2) *
      ((x-y)^2+(y-x)^2+(x-z)^2+(z-x)^2+(y-z)^2+(z-y)^2) =
    9/4 * (x^2+y^2+z^2) := by
  rw [show z = -x-y by linarith]
  ring

abbrev P := ℝ × ℝ
def dot (p q : P) := 2*p.1*q.1+p.1*q.2+p.2*q.1+2*p.2*q.2
def S (p : P) : P := (p.1+p.2,-p.2)
def T (p : P) : P := (-p.1,p.1+p.2)
def U (p : P) : P := (1-p.2,1-p.1)
def period (p : P) : P := (p.1-2*p.2,p.1+p.2)

theorem geometry (p q : P) :
    dot (S p) (S q) = dot p q ∧ dot (T p) (T q) = dot p q ∧
    U (S (T (S p))) = p + period (1,0) ∧
    T (S (period (1,0))) = period (0,1) ∧
    dot (period p) (period q) =
      6*p.1*q.1-3*p.1*q.2-3*p.2*q.1+6*p.2*q.2 := by
  simp [S,T,U,period,dot,Prod.ext_iff]
  ring_nf
  simp

def dual (h l : ℤ) := period ((2*h+l)/9,(h+2*l)/9)
def Q (h l : ℤ) : ℝ := (h:ℝ)^2+h*l+(l:ℝ)^2

theorem dualFormula (h l : ℤ) (p : P) (t : ℝ) :
    dot (dual h l) (period p) = h*p.1+l*p.2 ∧
    dot (dual h l) (dual h l) = 2*Q h l/9 ∧
    exp (-4*π^2*(9/4)*t*dot (dual h l) (dual h l)) =
      exp (-2*π^2*t*Q h l) := by
  unfold dual period dot Q
  dsimp
  refine ⟨by ring, by ring, ?_⟩
  congr 1
  ring

abbrev Index := ℤ × ℤ

def mode (t : ℝ) (p : P) (k : Index) :=
  exp (-2*π^2*t*Q k.1 k.2) * cos (2*π*dot (dual k.1 k.2) p)

def kernel (t : ℝ) (p : P) := ∑' k, mode t p k

private def sIdx : Index ≃ Index where
  toFun k := (-k.2,-k.1)
  invFun k := (-k.2,-k.1)
  left_inv _ := by simp
  right_inv _ := by simp

private def tIdx : Index ≃ Index where
  toFun k := (k.1+k.2,-k.2)
  invFun k := (k.1+k.2,-k.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem invariantS (t : ℝ) (p : P) : kernel t (S p) = kernel t p := by
  refine Eq.trans ?_ (sIdx.tsum_eq (mode t p))
  apply tsum_congr
  intro k
  simp [mode,sIdx,S,dot,dual,period,Q]
  ring_nf

theorem invariantT (t : ℝ) (p : P) : kernel t (T p) = kernel t p := by
  refine Eq.trans ?_ (tIdx.tsum_eq (mode t p))
  apply tsum_congr
  intro k
  simp [mode,tIdx,T,dot,dual,period,Q]
  ring_nf

def avg (f : P → ℝ) (p : P) :=
  (f p + f (S p) + f (T p) + f (S (T p)) + f (T (S p)) + f (S (T (S p)))) / 6

theorem vertex (t : ℝ) (p : P) :
    |avg (fun x => kernel t x - 1) p| =
    avg (fun x => |kernel t x - 1|) p ∧
    avg (kernel t) p = kernel t p := by
  simp only [avg,invariantS,invariantT]
  constructor <;> ring_nf

def tv (f : P → ℝ) :=
  ∫ p in Set.Icc (0 : P) (1,1), |f (period p) - 1| / 2

theorem vertexIntegral (t : ℝ) :
    tv (avg (kernel t)) = tv (kernel t) ∧
    tv (kernel t) = ∫ p in Set.Icc (0 : P) (1,1),
      |(∑' k : Index, exp (-2*π^2*t*Q k.1 k.2) *
        cos (2*π*(k.1*p.1+k.2*p.2))) - 1| / 2 := by
  constructor
  · rw [show avg (kernel t) = kernel t from funext fun p => (vertex t p).2]
  · simp only [tv,kernel,mode,fun h l p => (dualFormula h l p t).1]

theorem periodic (t : ℝ) (p : P) (m n : ℤ) :
    kernel t (p + period (m,n)) = kernel t p := by
  apply tsum_congr
  intro k
  unfold mode
  congr 1
  rw [← Real.cos_add_int_mul_two_pi (2*π*dot (dual k.1 k.2) p) (k.1*m+k.2*n)]
  congr 1
  simp [dot,dual,period]
  ring

theorem invariantU (t : ℝ) (p : P) : kernel t (U p) = kernel t p := by
  have e : U p = S (T (S p)) + period ((1:ℤ),(0:ℤ)) := by
    simp [U,S,T,period,Prod.ext_iff]
    constructor <;> ring
  rw [e, periodic,invariantS,invariantT,invariantS]

theorem walls (x : ℝ) :
    S (x,0) = (x,0) ∧ T (0,x) = (0,x) ∧ U (x,1-x) = (x,1-x) := by
  simp [S,T,U]

theorem energy (g : P) :
    avg (fun v => dot v v) g = dot g g := by
  simp only [avg,fun p q => (geometry p q).1,fun p q => (geometry p q).2.1]
  ring

theorem contraction (f : P → ℝ) (p : P) :
    |avg f p| ≤ avg (fun x => |f x|) p := by
  unfold avg
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  repeat' first | exact le_rfl | refine (abs_add_le _ _).trans (add_le_add_left ?_ _)

theorem groupRelations (p : P) :
    S (S p) = p ∧ T (T p) = p ∧ T (S (T p)) = S (T (S p)) := by
  simp [S,T]

theorem avgInvariant (f : P → ℝ) (p : P) :
    avg f (S p) = avg f p ∧ avg f (T p) = avg f p := by
  have h := groupRelations p
  simp only [avg,(groupRelations (T (S p))).1,h.1,h.2.1,h.2.2]
  constructor <;> ring

theorem squareArea : volume (Set.Icc (0 : P) (1,1)) = 1 := by
  rw [← Set.Icc_prod_Icc, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

end ReflectedFiber.TriangleFold
