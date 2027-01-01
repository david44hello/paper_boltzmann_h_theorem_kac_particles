module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowField

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

/-! ### The error of the first order -/

/-- The error of the first order, divided by the step, is small for small steps. -/
theorem rest_small {m : ℕ} {X : Type*} [MeasurableSpace X] {κ : ProbabilityTheory.Kernel ℝ X} {π : X → Fin m → ℝ}
    {u : ℝ × X → Fin m → ℝ} (F : Field κ π u) {A M : ℝ} (hA : 0 ≤ A) (_hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ Δ₀ > (0:ℝ), ∀ Δ, 0 < Δ → Δ ≤ Δ₀ → (∫⁻ σ, rest κ u A M Δ σ) ≤ ENNReal.ofReal η := by
  have hle (Δ σ : ℝ) (x : X) : ENNReal.ofReal (min (2*A*‖u (σ,x)‖) (M*Δ*‖u (σ,x)‖^2)) ≤
      ENNReal.ofReal (2*A) * ENNReal.ofReal ‖u (σ,x)‖ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hmaj (σ : ℝ) : (∫⁻ x, ENNReal.ofReal (2*A) * ENNReal.ofReal ‖u (σ,x)‖ ∂κ σ) = ENNReal.ofReal (2*A) * rush κ u σ :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hpt (σ : ℝ) (x : X) : Tendsto (fun Δ : ℝ => ENNReal.ofReal (min (2*A*‖u (σ,x)‖) (M*Δ*‖u (σ,x)‖^2))) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun Δ : ℝ => ENNReal.ofReal (min (2*A*‖u (σ,x)‖) (M*Δ*‖u (σ,x)‖^2)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h₁ := h.tendsto 0
    have h₂ : min (2*A*‖u (σ,x)‖) (M*0*‖u (σ,x)‖^2) = 0 := by
      rw [mul_zero,zero_mul]
      exact min_eq_right (by positivity)
    simp only [h₂,ENNReal.ofReal_zero] at h₁
    exact h₁
  have hone : ∀ᵐ σ : ℝ, Tendsto (fun Δ : ℝ => rest κ u A M Δ σ) (𝓝 0) (𝓝 0) := by
    filter_upwards [ae_lt_top (rush_meas F) F.fin.ne] with σ hσ
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := κ σ) (l := 𝓝 (0:ℝ))
      (F := fun Δ x => ENNReal.ofReal (min (2*A*‖u (σ,x)‖) (M*Δ*‖u (σ,x)‖^2))) (f := fun _ => 0)
      (fun x => ENNReal.ofReal (2*A) * ENNReal.ofReal ‖u (σ,x)‖) (Eventually.of_forall fun Δ => by
        have hu : Measurable fun x => ‖u (σ,x)‖ := (F.umeas.comp measurable_prodMk_left).norm
        exact ((hu.const_mul (2*A)).min ((hu.pow_const 2).const_mul (M*Δ))).ennreal_ofReal)
      (Eventually.of_forall fun Δ => ae_of_all _ (hle Δ σ))
      (by rw [hmaj]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ).ne) (ae_of_all _ (hpt σ))
    rw [lintegral_zero] at h
    exact h
  have hall := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure ℝ)) (l := 𝓝 (0:ℝ))
    (F := fun Δ σ => rest κ u A M Δ σ) (f := fun _ => 0) (fun σ => ENNReal.ofReal (2*A) * rush κ u σ)
    (Eventually.of_forall fun Δ => rest_meas F)
    (Eventually.of_forall fun Δ => ae_of_all _ fun σ => (lintegral_mono (hle Δ σ)).trans (hmaj σ).le)
    (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top F.fin).ne) hone
  rw [lintegral_zero] at hall
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hall.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))
  refine ⟨ε/2,by positivity,fun Δ h0 h1 => (h ?_).le⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos h0]
  linarith

/-! ### Sums over windows -/

/-- Neighbouring cells. -/
theorem cells (F : ℝ → ℝ≥0∞) {Δ : ℝ} (hΔ : 0 ≤ Δ) {p q : ℕ} (hpq : p ≤ q) :
    (∑ i ∈ Finset.Ico p q, ∫⁻ σ in Ioc ((i:ℝ)*Δ) (((i+1 : ℕ):ℝ)*Δ), F σ) = ∫⁻ σ in Ioc ((p:ℝ)*Δ) ((q:ℝ)*Δ), F σ := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have h₁ : (p:ℝ)*Δ ≤ (q:ℝ)*Δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hΔ
    have h₂ : (q:ℝ)*Δ ≤ ((q+1 : ℕ):ℝ)*Δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.le_succ) hΔ
    rw [Finset.sum_Ico_succ_top hq,ih,← Ioc_union_Ioc_eq_Ioc h₁ h₂,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Each time lies in at most `K` of the windows. -/
theorem windows (F : ℝ → ℝ≥0∞) {Δ : ℝ} (hΔ : 0 ≤ Δ) (K p q : ℕ) (hpq : p ≤ q) :
    (∑ i ∈ Finset.Ico p q, ∫⁻ σ in Ioc ((i:ℝ)*Δ) ((i:ℝ)*Δ + K*Δ), F σ) ≤
      K * ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), F σ := by
  let c (i : ℕ) : ℝ≥0∞ := ∫⁻ σ in Ioc ((i:ℝ)*Δ) (((i+1 : ℕ):ℝ)*Δ), F σ
  have h₁ (i : ℕ) : (∫⁻ σ in Ioc ((i:ℝ)*Δ) ((i:ℝ)*Δ + K*Δ), F σ) = ∑ j ∈ Finset.range K, c (i+j) := by
    have e : (i:ℝ)*Δ + K*Δ = ((i+K : ℕ):ℝ)*Δ := by push_cast; ring
    rw [e,← cells F hΔ (Nat.le_add_right i K),Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  have h₂ (j : ℕ) (hj : j ∈ Finset.range K) : (∑ i ∈ Finset.Ico p q, c (i+j)) ≤ ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), F σ := by
    rw [Finset.sum_Ico_add' c p q j,← cells F hΔ (hpq.trans (Nat.le_add_right q K))]
    refine Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.le_add_right p j) ?_)
    have := Finset.mem_range.mp hj
    omega
  refine (Finset.sum_le_sum h₂).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- The integral over a short time is small. -/
theorem short_small {F : ℝ → ℝ≥0∞} (hF : (∫⁻ σ, F σ) < ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s t, t - s ≤ δ → (∫⁻ σ in Ioc s t, F σ) ≤ ENNReal.ofReal η := by
  obtain ⟨δ,hδ,h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hF.ne (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨d,hd,hdδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have hd0 : (0:ℝ) < d := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hd)
  refine ⟨d,hd0,fun s t hst => (h _ ?_).le⟩
  rw [Real.volume_Ioc]
  refine (ENNReal.ofReal_le_ofReal hst).trans_lt ?_
  rwa [ENNReal.ofReal_coe_nnreal]

end Kinetic.Super.Flow
end
