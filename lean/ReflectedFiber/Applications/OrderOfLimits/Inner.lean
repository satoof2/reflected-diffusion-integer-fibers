import ReflectedFiber.Applications.OrderOfLimits.KernelBridge
import ReflectedFiber.Applications.OrderOfLimits.Times
import ReflectedFiber.Applications.UnitMargins

/-!
# The inner limits at fixed `k`

For `k ≥ 2` fixed and margins tending to infinity, in terms of the flow of `Δ` on the Birkhoff
polytope (`Fσ K σ k`, SquareMixing):

* `inner_time`: `T^σ_{k,n}(α) / n² → (k-1)² τ_k^σ(α)`.
* `inner_tv`: the distance after `⌊t n²⌋` proposals tends to that of the flow at `t / (k-1)²`.
* `inner_added`: with the additional margins `T(ε) / L² → (2k-1)² τ_k^*(ε)`.
-/

noncomputable section
namespace ReflectedFiber.OrderOfLimits

open Filter Set Topology
open SquareBridge (relativeBody identityTable)
open SquareReflection (HeatKernel NeumannSpec identityTV hit)
open SquareMixing (MixStart Fσ)
open SquareMesh (side single family toPoint permTable scaled limit)
open SquareProfile (heat limitHeat limitHeat_spec effective unshift unshift_preimage tv_limitHeat
  d_pos d_cast)
open ThinMargins (ThinMarginData)

section Square

variable (k : ℕ) [Nontrivial (Fin k)]

private theorem hN₁ (m : ℕ) : 0 < m + 1 := m.succ_pos
private theorem hlim₁ : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1

/-- The worst distance does not see the coordinates of the scaling limit. -/
theorem worstTV_limit (t : ℝ) :
    Body.worstTV (limit k hN₁ hlim₁).body (limitHeat k hN₁ hlim₁) t =
      Body.worstTV (relativeBody k 1) (heat k) (t / SquareBridge.d k) := by
  have e (v : (limit k hN₁ hlim₁).V) :
      v ∈ (limit k hN₁ hlim₁).body ↔ unshift k hN₁ hlim₁ v ∈ relativeBody k 1 := by
    rw [← unshift_preimage k hN₁ hlim₁, mem_preimage]
  exact ((unshift k hN₁ hlim₁).toEquiv.subtypeEquiv e).iSup_congr fun x =>
    (tv_limitHeat k hN₁ hlim₁ t x).symm

open scoped Pointwise in
theorem mixTime_limit (α : ℝ) :
    Body.mixTime (limit k hN₁ hlim₁).body (limitHeat k hN₁ hlim₁) α =
      SquareBridge.d k * Body.mixTime (relativeBody k 1) (heat k) α := by
  have hd := d_pos k
  have h : {t | 0 < t ∧ Body.worstTV (limit k hN₁ hlim₁).body (limitHeat k hN₁ hlim₁) t ≤ α} =
      (SquareBridge.d k : ℝ) •
        {t | 0 < t ∧ Body.worstTV (relativeBody k 1) (heat k) t ≤ α} := by
    ext t
    rw [mem_smul_set_iff_inv_smul_mem₀ hd.ne']
    simp only [mem_ofPred_eq, smul_eq_mul, inv_mul_eq_div, div_pos_iff_of_pos_right hd,
      worstTV_limit]
  rw [Body.mixTime, h, Real.sInf_smul_of_nonneg hd.le, smul_eq_mul, Body.mixTime]

/-- The state `n I` of the family with margins `m + 1`. -/
private def startAt (m : ℕ) : (family k (· + 1) (· + 1) hN₁ hlim₁).State m :=
  (toPoint k m).symm (permTable k (m + 1) 1)

omit [Nontrivial (Fin k)] in
private theorem scaled_identity (m : ℕ) : scaled k (permTable k (m + 1) 1) = identityTable k := by
  have h : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  ext p
  change ((if p.1 = p.2 then ((m + 1 : ℕ) : ℤ) else 0 : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
    if p.1 = p.2 then 1 else 0
  split_ifs
  · rw [Int.cast_natCast, div_self h]
  · simp

private theorem worst_succ (m : ℕ) (α : ℝ) : squareTime .worst k (m + 1) α =
    (family k (· + 1) (· + 1) hN₁ hlim₁).mixTime m α := by
  rw [squareTime_worst]
  exact mixTime_congr rfl rfl α

private theorem vertex_succ (m : ℕ) (α : ℝ) : squareTime .vertex k (m + 1) α =
    SquareProfile.T k (hN₁ m) (permTable k (m + 1) 1) α := by
  rw [squareTime_vertex, mixTimeFrom_congr (F := single k (m + 1)) (i := 0)
    (F' := family k (· + 1) (· + 1) hN₁ hlim₁) (i' := m)
    (z := identityState k (m + 1)) (z' := startAt k m)
      rfl rfl rfl, SquareProfile.mixTime_family, startAt,
    Equiv.apply_symm_apply]

variable {K : (k : ℕ) → HeatKernel k}

private theorem d_eq : (SquareBridge.d k : ℝ) = ((k : ℝ) - 1) ^ 2 := by rw [d_cast, sq]

/-- **The inner limit of the times.** -/
theorem inner_time (hK : NeumannSpec k 1 (K k)) (σ : MixStart) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (fun n : ℕ => (squareTime σ k n α : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (((k : ℝ) - 1) ^ 2 * hit (Fσ K σ k) α)) := by
  rw [← d_eq]
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  cases σ with
  | vertex =>
    rw [SquareMixing.Fσ_vertex, ← tau_identity hK]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hlim₁.eventually (SquareProfile.threshold k h0 h1 ε hε)] with m hm
    have h := hm m.succ_pos (permTable k (m + 1) 1)
    rwa [scaled_identity, ← vertex_succ] at h
  | worst =>
    rw [SquareMixing.Fσ_worst, ← worst_mixTime hK h1, ← mixTime_limit]
    have hC := effective k hN₁ hlim₁
    have hh := limitHeat_spec k hN₁ hlim₁
    refine (NoCutoff.tendsto_mixTime hh (NoCutoff.kernelProperties hC hh)
      (Kernel.kernelLimit _ _ hC hh) h0 h1).congr fun m => ?_
    rw [worst_succ]
    rfl

/-- **The inner limit of the distances.** -/
theorem inner_tv (hK : NeumannSpec k 1 (K k)) (σ : MixStart) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => squareTV σ k n ⌊t * (n : ℝ) ^ 2⌋₊) atTop
      (𝓝 (Fσ K σ k (t / ((k : ℝ) - 1) ^ 2))) := by
  rw [← d_eq]
  have ht' : 0 < t / SquareBridge.d k := div_pos ht (d_pos k)
  refine (tendsto_add_atTop_iff_nat 1).1 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  cases σ with
  | vertex =>
    filter_upwards [hlim₁.eventually (SquareProfile.profile k ε hε)] with m hm
    have h := hm m.succ_pos (permTable k (m + 1) 1) t ht.le
    rw [scaled_identity, F_identity hK ht'.le, mul_comm _ t] at h
    rw [squareTV_vertex, tv_congr (F := single k (m + 1)) (i := 0)
      (F' := family k (· + 1) (· + 1) hN₁ hlim₁) (i' := m)
    (z := identityState k (m + 1)) (z' := startAt k m)
      rfl rfl _ rfl,
      SquareProfile.tv_family, startAt, Equiv.apply_symm_apply]
    exact h
  | worst =>
    filter_upwards [UniformTV.uniformWorstTV _ _ (effective k hN₁ hlim₁)
      (limitHeat_spec k hN₁ hlim₁) ε hε] with m hm
    have h := hm t ht.le
    rw [UniformTV.limitWorstTV, ite_eq_left ht, worstTV_limit, worstTV_eq hK ht'] at h
    rw [squareTV_worst, worstTV_congr (F := single k (m + 1)) (i := 0)
      (F' := family k (· + 1) (· + 1) hN₁ hlim₁) (i' := m) rfl rfl]
    exact h

end Square

/-! ### Additional margins -/

/-- The tables with `k` margins `L` and `k` margins `⌊√L⌋` on each side, `L = 1, 2, …`. All margins
diverge and `k` of them survive in the limit body. -/
def addedData (k : ℕ) (hk : 2 ≤ k) : ThinMarginData k (k + k) (k + k) k (k + k) (k + k) :=
  have hlim (i : Fin (k + k)) : Tendsto (fun m : ℕ => (addedMargins k (m + 1) i : ℝ) / (m + 1 : ℕ))
      atTop (𝓝 (if _h : i.1 < k then ((1 : ℕ) : ℝ) else 0)) := by
    by_cases h : i.1 < k
    · simp only [addedMargins, h, ite_true, dite_true]
      refine tendsto_const_nhds.congr fun m => ?_
      rw [div_self (Nat.cast_ne_zero.2 m.succ_ne_zero), Nat.cast_one]
    · simp only [addedMargins, h, ite_false, dite_false]
      exact UnitMargins.sqrt_sublinear (tendsto_add_atTop_nat 1)
  have hdiv (i : Fin (k + k)) : Tendsto (fun m : ℕ => addedMargins k (m + 1) i) atTop atTop := by
    by_cases h : i.1 < k
    · simpa only [addedMargins, h, ite_true] using tendsto_add_atTop_nat 1
    · simpa only [addedMargins, h, ite_false] using
        UnitMargins.tendsto_sqrt (tendsto_add_atTop_nat 1)
  { hr := hk
    hrM := Nat.le_add_right k k
    hMR := le_rfl
    hs := hk
    hsN := Nat.le_add_right k k
    hNS := le_rfl
    scale := fun m => m + 1
    scale_pos := fun m => m.succ_pos
    tendsto_scale := tendsto_add_atTop_nat 1
    rowSum := fun m => addedMargins k (m + 1)
    colSum := fun m => addedMargins k (m + 1)
    total_eq := fun _ => rfl
    α := fun _ => ((1 : ℕ) : ℝ)
    β := fun _ => ((1 : ℕ) : ℝ)
    α_pos := fun _ => by norm_num
    β_pos := fun _ => by norm_num
    row_lim := hlim
    col_lim := hlim
    row_div := fun i _ => hdiv i
    col_div := fun i _ => hdiv i
    rowBound := fun _ => 0
    colBound := fun _ => 0
    row_fixed := fun i hi => absurd i.2 (Nat.not_lt.2 hi)
    col_fixed := fun i hi => absurd i.2 (Nat.not_lt.2 hi) }

private theorem added_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (ε : ℝ) :
    addedTime k (m + 1) ε = (addedData k hk).family.mixTime m ε := by
  rw [addedTime_eq hk]
  exact mixTime_congr rfl rfl ε

private theorem square_succ (k : ℕ) [Nontrivial (Fin k)] (m : ℕ) (ε : ℝ) :
    squareTime .worst k (m + 1) ε = (UnitMargins.square k (side k)).family.mixTime m ε := by
  rw [squareTime_worst]
  refine mixTime_congr rfl ?_ ε
  have e : (fun _ : Fin k => 1 * (m + 1)) = SquareMesh.margin k (m + 1) :=
    funext fun _ => one_mul _
  exact (congrArg (fun a => ThinMargins.tableRhs a a) e).symm

/-- **The inner limit with additional margins.** The limit body is unchanged and the speed is
`1 / (2k-1)²` instead of `1 / (k-1)²`. -/
theorem inner_added {k : ℕ} (hk : 2 ≤ k) {K : (k : ℕ) → HeatKernel k} (hK : NeumannSpec k 1 (K k))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun L : ℕ => (addedTime k L ε : ℝ) / (L : ℝ) ^ 2) atTop
      (𝓝 ((2 * (k : ℝ) - 1) ^ 2 * hit (Fσ K .worst k) ε)) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs := (tendsto_add_atTop_iff_nat 1).2 (inner_time k hK .worst h0 h1)
  have hpos : 0 < ((k : ℝ) - 1) ^ 2 * hit (Fσ K .worst k) ε :=
    mul_pos (by positivity) (SquareMixing.Fσ_hit_pos hk hK .worst ⟨h0, h1⟩)
  have hr := UnitMargins.mixTime_ratio (UnitMargins.effective_free (UnitMargins.square k hk))
    (UnitMargins.effective_free (addedData k hk)) rfl rfl rfl h0 h1
  have h := hr.mul hs
  have e : UnitMargins.divSpeed k k / UnitMargins.divSpeed (k + k) (k + k) *
      (((k : ℝ) - 1) ^ 2 * hit (Fσ K .worst k) ε) =
        (2 * (k : ℝ) - 1) ^ 2 * hit (Fσ K .worst k) ε := by
    have h2 : (k : ℝ) + k - 1 ≠ 0 := by linarith
    have h3 := hk1.ne'
    simp only [UnitMargins.divSpeed, Nat.cast_add]
    field_simp
    ring
  rw [e] at h
  refine (tendsto_add_atTop_iff_nat 1).1 (h.congr' ?_)
  filter_upwards [hs.eventually_ne hpos.ne'] with m hm
  have h4 : ((UnitMargins.square k hk).family.mixTime m ε : ℝ) ≠ 0 := by
    rw [← square_succ]
    exact fun h => hm (by rw [h, zero_div])
  rw [square_succ, added_succ hk, div_mul_div_cancel₀ h4]

end ReflectedFiber.OrderOfLimits
