import ReflectedFiber.Applications.StripSpeed.Model
import ReflectedFiber.Contracts

namespace ReflectedFiber.Applications.StripSpeed
open Filter Metric Set Topology
noncomputable section

def pt (a t : ℝ) : E 4 := WithLp.toLp 2 ![a,-a,t,-t]

private theorem close (a t u r : ℝ) (ha : 0 ≤ a) (har : a ≤ r) (hu : |t-u| ≤ r) :
    dist (pt a t) (pt 0 u) ≤ 2*r := by
  have hr := ha.trans har
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [pt, Fin.sum_univ_four, Real.dist_eq]
  nlinarith [sq_le_sq' (by linarith : -r ≤ a) har, sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2]

def Thin (w : ℕ → ℕ) := Tendsto (fun k => (w k : ℝ) / ((k+1 : ℕ) : ℝ)) atTop (𝓝 0)

def limit (w : ℕ → ℕ) (hw : Thin w) : ScalingLimit (family w) where
  base k := encode (w k) (k+1) (0,0)
  K := pt 0 '' Icc 0 1
  isCompact := by
    apply isCompact_Icc.image
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  nontrivial := by
    refine ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), _,
      mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), fun h => ?_⟩
    simpa [pt] using congrArg (fun x : E 4 => x 2) h
  tendsto_hausdorffEDist := by
    let r (k : ℕ) := (w k : ℝ) / ((k+1 : ℕ) : ℝ) + 1 / ((k+1 : ℕ) : ℝ)
    have hr : Tendsto r atTop (𝓝 0) := by
      unfold Thin at hw
      simpa [r] using hw.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hl : Tendsto (fun k => ENNReal.ofReal (2*r k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hr.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) fun k => ?_
    have hk : (0 : ℝ) < (k+1 : ℕ) := by positivity
    have key (p : Box (w k) (k+1)) :
        ((family w).scale k : ℝ)⁻¹ • (toE (encode (w k) (k+1) p).val -
          toE (encode (w k) (k+1) (0,0)).val) =
          pt (p.1.val / ((k+1 : ℕ) : ℝ)) (p.2.val / ((k+1 : ℕ) : ℝ)) := by
      ext i
      fin_cases i <;> simp [family, encode, pt, div_eq_mul_inv, mul_comm]
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨p,rfl⟩ := (encode (w k) (k+1)).surjective z
      refine ⟨_, mem_image_of_mem (pt 0) (x := p.2.val / ((k+1 : ℕ) : ℝ))
        ⟨by positivity, (div_le_one hk).mpr (by exact_mod_cast Nat.le_of_lt_succ p.2.isLt)⟩, ?_⟩
      refine (congrArg (fun x => edist x (pt 0 (p.2.val / ((k+1 : ℕ) : ℝ)))) (key p)).trans_le ?_
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      apply close _ _ _ _ (by positivity)
      · exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_of_lt_succ p.1.isLt) hk.le) (by positivity)
      · rw [sub_self, abs_zero]; unfold r; positivity
    · rintro _ ⟨t, ⟨ht,ht'⟩, rfl⟩
      have hj : ⌊t * (k+1 : ℕ)⌋₊ ≤ k+1 :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hk.le ht')
      let p : Box (w k) (k+1) := (0,⟨_,Nat.lt_succ_of_le hj⟩)
      refine ⟨_, ⟨encode (w k) (k+1) p, rfl⟩, ?_⟩
      refine (congrArg (edist (pt 0 t)) (key p)).trans_le ?_
      rw [edist_comm, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      apply close _ _ _ _ (by positivity)
      · simp only [p, Fin.val_zero, Nat.cast_zero, zero_div]; unfold r; positivity
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [abs_sub_comm, show t - (p.2.val : ℝ) / (k+1 : ℕ) = (t * (k+1 : ℕ) - p.2.val) / (k+1 : ℕ) by field_simp, abs_div, abs_of_pos hk]
        apply div_le_div_of_nonneg_right _ hk.le
        have h1 := Nat.floor_le (mul_nonneg ht hk.le)
        have h2 := Nat.lt_floor_add_one (t * (k+1 : ℕ))
        dsimp [p]
        rw [abs_le]
        constructor <;> linarith
end
end ReflectedFiber.Applications.StripSpeed
