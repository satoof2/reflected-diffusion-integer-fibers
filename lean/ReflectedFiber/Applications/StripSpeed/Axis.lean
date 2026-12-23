import ReflectedFiber.Applications.StripSpeed.Cost

namespace ReflectedFiber.Applications.StripSpeed
open scoped RealInnerProductSpace
noncomputable section
def axis := Submodule.span ℝ (pt 0 '' Set.Icc 0 1)

theorem onAxis (v : axis) : ∃ t : ℝ, (v : E 4) = pt 0 t := by
  have h : axis ≤ Submodule.span ℝ ({pt 0 1} : Set (E 4)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,_,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp [pt]
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (h v.property)
  refine ⟨t,ht.symm.trans ?_⟩
  ext i
  fin_cases i <;> simp [pt]

theorem Bmem : toE B ∈ axis := by
  have e : toE B = pt 0 1 := by ext i; fin_cases i <;> simp [B,pt]
  rw [e]
  exact Submodule.subset_span ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩

theorem projected {v : axis} {l : E 4} (h : axis.orthogonalProjectionOnto l = v) :
    ⟪l,toE B⟫ = ⟪(v : E 4),toE B⟫ := by
  rw [← h]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := axis) ⟨_,Bmem⟩ l).symm

theorem optimal (v : axis) : ∃ l : E 4, axis.orthogonalProjectionOnto l = v ∧
    ⟪l,toE A⟫ = ⟪l,toE B⟫ / 2 := by
  obtain ⟨t,ht⟩ := onAxis v
  refine ⟨pt (t/2) t, ext_inner_right ℝ fun w => ?_, ?_⟩
  · obtain ⟨s,hs⟩ := onAxis w
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change _ = ⟪(v : E 4),(w : E 4)⟫
    rw [ht,hs]
    simp [PiLp.inner_apply,Fin.sum_univ_four,pt]
  · simp [PiLp.inner_apply,Fin.sum_univ_four,pt,A,B]

def unitOp : axis →L[ℝ] axis := (2 : ℝ) • ContinuousLinearMap.id ℝ axis

theorem unitPos : Body.IsPosDef unitOp where
  symm v w := by simp [unitOp,real_inner_smul_left, real_inner_smul_right]
  pos v hv := by
    change 0 < ⟪(2 : ℝ) • v,v⟫
    exact lt_of_lt_of_eq (mul_pos (by norm_num : (0 : ℝ) < 2) (real_inner_self_pos.mpr hv))
      (real_inner_smul_left v v 2).symm

theorem unitForm (v : axis) : ⟪unitOp v,v⟫ = ⟪(v : E 4),toE B⟫^2 := by
  obtain ⟨t,ht⟩ := onAxis v
  change ⟪(2 : ℝ) • (v : E 4),(v : E 4)⟫ = _
  rw [ht,real_inner_smul_left,PiLp.inner_apply]
  simp [PiLp.inner_apply,Fin.sum_univ_four,pt,B]
  <;> ring
end
end ReflectedFiber.Applications.StripSpeed
