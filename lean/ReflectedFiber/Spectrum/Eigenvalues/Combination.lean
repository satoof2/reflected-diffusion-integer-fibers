module

public import ReflectedFiber.CompactContract
public import ReflectedFiber.Energy

/-!
# Finite linear combinations of strongly convergent sequences

* `inner_sum`, `energy_sum`: the discrete norm and energy of a combination as quadratic forms in
  the coefficients.
* `strong_sum`: strong convergence passes to combinations, with the coefficients fixed.
* `exists_subseq_strong`: one subsequence for finitely many sequences of bounded energy.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

section Discrete

variable {ι : Type*} [Fintype ι] (k : ℕ)

theorem inner_sum_right (f : F.State k → ℝ) (g : ι → F.State k → ℝ) (c : ι → ℝ) :
    F.inner k f (fun z => ∑ j, c j * g j z) = ∑ j, c j * F.inner k f (g j) := by
  simp only [FiberFamily.inner, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring

theorem inner_sum (f : ι → F.State k → ℝ) (c : ι → ℝ) :
    F.inner k (fun z => ∑ j, c j * f j z) (fun z => ∑ j, c j * f j z) =
      ∑ i, ∑ j, F.inner k (f i) (f j) * (c i * c j) := by
  rw [inner_sum_right, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Compact.inner_comm, inner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Compact.inner_comm]
  ring

theorem energy_sum (f : ι → F.State k → ℝ) (c : ι → ℝ) :
    F.energy k (fun z => ∑ j, c j * f j z) =
      ∑ i, ∑ j, Energy.energyForm F k (f i) (f j) * (c i * c j) := by
  have h : (fun z => ∑ j, c j * f j z) - (F.P k).mulVec (fun z => ∑ j, c j * f j z) =
      fun z => ∑ j, c j * (f j - (F.P k).mulVec (f j)) z := by
    funext z
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
  rw [FiberFamily.energy, h, inner_sum_right, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Compact.inner_comm, inner_sum_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Compact.inner_comm, Energy.energyForm]
  ring

end Discrete

variable {S : ScalingLimit F}

/-- Strong convergence passes to linear combinations with fixed coefficients. -/
theorem strong_sum {ι : Type*} [Fintype ι] {f : ι → ∀ k, F.State k → ℝ} {u : ι → S.V → ℝ}
    (hf : ∀ j, S.Strong (f j) (u j)) (c : ι → ℝ) :
    S.Strong (fun k z => ∑ j, c j * f j k z) (fun x => ∑ j, c j * u j x) := by
  have hμ := Compact.measureLimit S
  have hu (j : ι) : MemLp (u j) 2 (Body.vol S.body) := (hf j).1
  have hn : Tendsto (fun k => F.inner k (fun z => ∑ j, c j * f j k z) fun z => ∑ j, c j * f j k z)
      atTop (𝓝 (∫ x, (∑ j, c j * u j x) ^ 2 ∂Body.vol S.body)) := by
    have h1 : ∫ x, (∑ j, c j * u j x) ^ 2 ∂Body.vol S.body =
        ∑ i, ∑ j, (∫ x, u i x * u j x ∂Body.vol S.body) * (c i * c j) := by
      simp only [← integral_mul_const]
      have hi (i j : ι) : Integrable (fun x => u i x * u j x * (c i * c j)) (Body.vol S.body) :=
        ((hu i).integrable_mul (hu j)).mul_const _
      simp only [← integral_finsetSum _ fun j _ => hi _ j]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp only [inner_sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (Compact.Strong.tendsto_inner hμ (hf i) (hf j)).mul_const _
  refine Compact.Weak.strong hμ ⟨?_, ?_, fun g hg => ?_⟩ hn
  · exact memLp_finsetSum _ fun j _ => (hu j).const_mul (c j)
  · exact Compact.exists_bound_of_eventually (hn.eventually_le_const (lt_add_one _))
  · have h1 : ∫ x, (∑ j, c j * u j x) * g x ∂Body.vol S.body =
        ∑ j, c j * ∫ x, u j x * g x ∂Body.vol S.body := by
      simp only [← integral_const_mul]
      have hi (j : ι) : Integrable (fun x => c j * (u j x * g x)) (Body.vol S.body) :=
        ((hu j).integrable_mul (Compact.memLp_of_continuous hμ hg)).const_mul _
      rw [← integral_finsetSum _ fun j _ => hi j]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp only [Compact.inner_comm F _ (fun z => g (S.pos _ z)), inner_sum_right]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    simp only [Compact.inner_comm F (fun z => g (S.pos _ z))]
    exact (Compact.Strong.weak hμ (hf j)).2.2 g hg

/-- One subsequence along which finitely many sequences of bounded norm and energy converge
strongly. -/
theorem exists_subseq_strong (S : ScalingLimit F) (r : ℕ) (f : Fin r → ∀ k, F.State k → ℝ)
    (hB : ∀ j, ∃ B, ∀ k, F.inner k (f j k) (f j k) + F.energy k (f j k) ≤ B) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (u : Fin r → S.V → ℝ),
      ∀ j, (S.subseq φ hφ).Strong (fun k => f j (φ k)) (u j) := by
  induction r with
  | zero => exact ⟨id, strictMono_id, fun _ => 0, fun j => j.elim0⟩
  | succ r ih =>
    obtain ⟨φ, hφ, u, hu⟩ := ih (fun j => f j.castSucc) fun j => hB _
    obtain ⟨ψ, hψ, v, hv⟩ := Compact.energyCompact (S.subseq φ hφ)
      (fun k => f (Fin.last r) (φ k)) ((hB _).imp fun _ h k => h _)
    obtain ⟨u', h1, h2⟩ : ∃ u' : Fin (r + 1) → S.V → ℝ,
        u' (Fin.last r) = v ∧ ∀ j : Fin r, u' j.castSucc = u j :=
      ⟨Fin.snoc (α := fun _ => S.V → ℝ) u v, Fin.snoc_last _ _, fun j => Fin.snoc_castSucc _ _ j⟩
    refine ⟨φ ∘ ψ, hφ.comp hψ, u', fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact Compact.Strong.congr hv (.of_eq h1.symm)
    · exact Compact.Strong.congr (Compact.Strong.subseq (hu j) hψ) (.of_eq (h2 j).symm)

end ReflectedFiber.Spectrum
