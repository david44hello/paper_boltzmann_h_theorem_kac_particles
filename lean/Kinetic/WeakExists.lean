module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakClosed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff CompactlySupported
namespace Kinetic

namespace Weak

variable {M : ℝ} {κ : ℕ → ℝ} {g : ℕ → Density}

/-- Convergence for smooth tests gives convergence for continuous functions of compact support. -/
theorem cc_converges (hg : ∀ n, Tame M κ (g n))
    (ht : ∀ φ, IsTest φ → ∃ l, Tendsto (fun n => ∫ v, φ v * g n v) atTop (𝓝 l))
    (f : C_c(Vel, ℝ)) : ∃ l, Tendsto (fun n => ∫ v, f v * g n v) atTop (𝓝 l) := by
  have hM : 0 ≤ M := (hg 0).nn
  have hfi (n) : Integrable (fun v => f v * g n v) := by
    obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact bounded_int (hg n).adm.2.2.1 f.continuous.measurable (C := C) hC
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hη : 0 < ε / (4*(M+1)) := by positivity
  obtain ⟨φ,hφ,hφd,hφs⟩ := f.continuous.exists_contDiff_approx ⊤ (ε := fun _ => ε/(4*(M+1)))
    (by fun_prop) (fun _ => hη)
  have hφt : IsTest φ := ⟨hφ,f.hasCompactSupport.mono hφs⟩
  obtain ⟨l,hl⟩ := ht φ hφt
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hl.cauchySeq (ε/2) (by positivity)
  have hφi (n) : Integrable (fun v => φ v * g n v) := by
    obtain ⟨C,hC⟩ := hφt.2.exists_bound_of_continuous hφt.1.continuous
    exact bounded_int (hg n).adm.2.2.1 hφt.1.continuous.measurable (C := C) hC
  have hd (n) : |(∫ v, f v * g n v) - ∫ v, φ v * g n v| ≤ ε/4 := by
    rw [← integral_sub (hfi n) (hφi n)]
    refine abs_integral_le_integral_abs.trans ?_
    have hle : ∫ v, |f v * g n v - φ v * g n v| ≤ ∫ v, ε/(4*(M+1)) * g n v := by
      refine integral_mono ((hfi n).sub (hφi n)).abs ((hg n).adm.2.2.1.const_mul _) fun v => ?_
      have h0 := (hg n).adm.2.1 v
      have h1 := (hφd v).le
      rw [Real.dist_eq,abs_sub_comm] at h1
      simp only
      rw [← sub_mul,abs_mul,abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h1 h0
    refine hle.trans ?_
    rw [integral_const_mul]
    have hm : (∫ v, g n v) ≤ M := (hg n).mass_le
    calc ε/(4*(M+1)) * ∫ v, g n v ≤ ε/(4*(M+1)) * (M+1) :=
          mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε/4 := by field_simp
  refine ⟨N,fun n hn => ?_⟩
  have h₁ := abs_le.mp (hd n)
  have h₂ := abs_le.mp (hd N)
  have h₃ := hN n hn
  rw [Real.dist_eq,abs_lt] at h₃ ⊢
  constructor <;> linarith

/-- The limit functional on continuous functions of compact support. -/
theorem exists_functional (hg : ∀ n, Tame M κ (g n))
    (ht : ∀ φ, IsTest φ → ∃ l, Tendsto (fun n => ∫ v, φ v * g n v) atTop (𝓝 l)) :
    ∃ Λ : C_c(Vel, ℝ) →ₚ[ℝ] ℝ, ∀ f : C_c(Vel, ℝ),
      Tendsto (fun n => ∫ v, f v * g n v) atTop (𝓝 (Λ f)) := by
  choose L hL using cc_converges hg ht
  have hfi (f : C_c(Vel, ℝ)) (n) : Integrable (fun v => f v * g n v) := by
    obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact bounded_int (hg n).adm.2.2.1 f.continuous.measurable (C := C) hC
  let Λ₀ : C_c(Vel, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f u
        refine tendsto_nhds_unique (hL (f+u)) (((hL f).add (hL u)).congr fun n => ?_)
        rw [← integral_add (hfi f n) (hfi u n)]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [CompactlySupportedContinuousMap.add_apply,add_mul]
      map_smul' := by
        intro c f
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr fun n => ?_)
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,mul_assoc] }
  refine ⟨PositiveLinearMap.mk₀ Λ₀ fun f hf => ?_,hL⟩
  refine ge_of_tendsto' (hL f) fun n => integral_nonneg fun v => ?_
  exact mul_nonneg (hf v) ((hg n).adm.2.1 v)

/-- A cutoff that is one on a ball. -/
theorem ball_cutoff (r : ℕ) : ∃ f : C_c(Vel, ℝ), (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
    ∀ v ∈ Metric.closedBall (0:Vel) r, f v = 1 := by
  obtain ⟨f,h₁,_,h₂,h₃⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0:Vel) r) isClosed_empty (disjoint_empty _)
  exact ⟨⟨f,h₂⟩,fun v => h₃ v,fun v hv => h₁ hv⟩

/-- A controlled sequence whose smooth averages converge has a weak limit density. -/
theorem weak_exists (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (ht : ∀ φ, IsTest φ → ∃ l, Tendsto (fun n => ∫ v, φ v * g n v) atTop (𝓝 l)) :
    ∃ h, Tame M κ h ∧ WeakL1 g h := by
  have hM : 0 ≤ M := (hg 0).nn
  obtain ⟨Λ,hΛ⟩ := exists_functional hg ht
  let μ := RealRMK.rieszMeasure Λ
  have hμ (f : C_c(Vel, ℝ)) : ∫ v, f v ∂μ = Λ f := RealRMK.integral_rieszMeasure Λ f
  have hball (r : ℕ) : μ (Metric.closedBall 0 r) ≤ ENNReal.ofReal M := by
    obtain ⟨f,h₁,h₂⟩ := ball_cutoff r
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (fun v => (h₁ v).1)
      (isCompact_closedBall _ _) h₂).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_of_tendsto' (hΛ f) fun n => le_trans ?_ (hg n).mass_le
    refine integral_mono (bounded_int (hg n).adm.2.2.1 f.continuous.measurable (C := 1)
      fun v => abs_le.mpr ⟨by linarith [(h₁ v).1],(h₁ v).2⟩) (hg n).adm.2.2.1 fun v => ?_
    exact mul_le_of_le_one_left ((hg n).adm.2.1 v) (h₁ v).2
  have hfin : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))⟩
    have hu : (univ : Set Vel) = ⋃ r : ℕ, Metric.closedBall 0 r :=
      (Metric.iUnion_closedBall_nat 0).symm
    rw [hu,(monotone_nat_of_le_succ fun r => Metric.closedBall_subset_closedBall
      (by push_cast; linarith)).measure_iUnion]
    exact iSup_le hball
  have hac : μ ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A)]
    refine le_antisymm (iSup₂_le fun K hK => iSup_le fun hc => ?_) zero_le
    have hK0 : volume K = 0 := measure_mono_null hK h0
    have hsm (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
    have hcut (n : ℕ) : ∃ f : C_c(Vel, ℝ), (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ (∀ v ∈ K, f v = 1) ∧
        ∀ v ∉ Metric.thickening (1/((n:ℝ)+1)) K, f v = 0 := by
      obtain ⟨f,h₁,h₂,h₃,h₄⟩ := exists_continuous_one_zero_of_isCompact hc
        (Metric.isOpen_thickening (δ := 1/((n:ℝ)+1)) (E := K)).isClosed_compl
        (disjoint_compl_right_iff_subset.mpr (Metric.self_subset_thickening (hsm n) K))
      exact ⟨⟨f,h₃⟩,fun v => h₄ v,fun v hv => h₁ hv,fun v hv => h₂ hv⟩
    choose f hf₁ hf₂ hf₃ using hcut
    have hl : ∀ᵐ v : Vel, Tendsto (fun n => f n v) atTop (𝓝 0) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK0] with v hv
      refine tendsto_const_nhds.congr' ?_
      have hv' : 0 < Metric.infDist v K ∨ K = ∅ := by
        rcases K.eq_empty_or_nonempty with he|he
        · exact Or.inr he
        · exact Or.inl ((hc.isClosed.notMem_iff_infDist_pos he).mp hv)
      rcases hv' with hv'|rfl
      · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds hv')] with n hn
        refine (hf₃ n v fun hm => ?_).symm
        obtain ⟨w,hw,hd⟩ := Metric.mem_thickening_iff.mp hm
        linarith [Metric.infDist_le_dist_of_mem (x := v) hw]
      · exact Eventually.of_forall fun n => (hf₃ n v (by simp)).symm
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : 0 < (ε:ℝ) := hε
    have hab (n) (v : Vel) : |f n v| ≤ 1 := by
      rw [abs_of_nonneg (hf₁ n v).1]
      exact (hf₁ n v).2
    obtain ⟨n,hn⟩ := (tame_uniform hκ M (ψ := fun n v => f n v)
      (fun n => (f n).continuous.measurable) (C := 1) hab hl hε').exists
    rw [zero_add]
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (fun v => (hf₁ n v).1) hc (hf₂ n)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto' (hΛ (f n)) fun m => ?_)
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun v => ?_)) (hn _ (hg m)).le
    change f n v * g m v = |f n v| * g m v
    rw [abs_of_nonneg (hf₁ n v).1]
  let h : Density := fun v => (μ.rnDeriv volume v).toReal
  have hm : Measurable h := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hi : Integrable h := Measure.integrable_toReal_rnDeriv
  have hw : WeakL1 g h := by
    refine weak_of_tests hκ hg hi fun φ hφ => ?_
    have he := hΛ ⟨⟨φ,hφ.1.continuous⟩,hφ.2⟩
    rw [← hμ,← integral_rnDeriv_smul hac] at he
    refine (he.congr fun n => rfl).trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    exact mul_comm _ _
  exact ⟨h,tame_limit hg hm (fun _ => ENNReal.toReal_nonneg) hi hw,hw⟩

end Weak

end Kinetic
end
