module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueMollify
public import Kinetic.UniqueTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mollification of a bounded function with values in a normed space. -/
def soften (n : ℕ) (g : Vel → E) (x : Vel) : E := ∫ t, peak n t • g (x-t)

theorem peak_cont (n : ℕ) : Continuous (peak n) := (peak_smooth n).continuous

theorem soften_mol (n : ℕ) (u : Density) : mol n u = soften n u := by
  funext x
  rw [mol_apply]
  have := integral_sub_left_eq_self (fun t => peak n t * u (x-t)) (volume : Measure Vel) x
  simp only [sub_sub_cancel] at this
  exact this

theorem soften_int (n : ℕ) {g : Vel → E} (hg : Continuous g) {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C) (x : Vel) :
    Integrable fun t => peak n t • g (x-t) := by
  refine ((peak_int n).norm.mul_const C).mono' ((peak_cont n).smul (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem soften_bound (n : ℕ) {g : Vel → E} {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C) (x : Vel) : ‖soften n g x‖ ≤ C := by
  have := norm_integral_le_of_norm_le (f := fun t => peak n t • g (x-t)) ((peak_int n).mul_const C)
    (ae_of_all _ fun t => by
      rw [norm_smul,Real.norm_of_nonneg (peak_nn n t)]
      exact mul_le_mul_of_nonneg_left (hC _) (peak_nn n t))
  rwa [integral_mul_const,peak_total,one_mul] at this

theorem soften_sub (n : ℕ) {g : Vel → E} (hg : Continuous g) {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C) {L : ℝ}
    (hL : ∀ v w, ‖g v - g w‖ ≤ L * ‖v-w‖) (x y : Vel) : ‖soften n g x - soften n g y‖ ≤ L * ‖x-y‖ := by
  have e : soften n g x - soften n g y = ∫ t, peak n t • (g (x-t) - g (y-t)) := by
    unfold soften
    rw [← integral_sub (soften_int n hg hC x) (soften_int n hg hC y)]
    simp only [smul_sub]
  rw [e]
  have := norm_integral_le_of_norm_le (f := fun t => peak n t • (g (x-t) - g (y-t))) ((peak_int n).mul_const (L*‖x-y‖))
    (ae_of_all _ fun t => by
      rw [norm_smul,Real.norm_of_nonneg (peak_nn n t)]
      refine mul_le_mul_of_nonneg_left ((hL _ _).trans (le_of_eq ?_)) (peak_nn n t)
      rw [sub_sub_sub_cancel_right])
  rwa [integral_mul_const,peak_total,one_mul] at this

theorem peak_small {n : ℕ} {x : Vel} (h : peak n x ≠ 0) : ‖x‖ < 1/((n:ℝ)+1) := by
  have h₁ : x ∈ Metric.ball (0:Vel) (bump n).rOut := by rw [← (bump n).support_normed_eq (μ := volume)]; exact h
  rwa [Metric.mem_ball,dist_zero_right] at h₁

theorem soften_limit [CompleteSpace E] {g : Vel → E} (hg : Continuous g) {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C) (x : Vel) :
    Tendsto (fun n => soften n g x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε/2) (by positivity)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)] with n hn
  have e : soften n g x - g x = ∫ t, peak n t • (g (x-t) - g x) := by
    have h₁ : (∫ t, peak n t • g x) = g x := by rw [integral_smul_const,peak_total,one_smul]
    unfold soften
    conv_lhs => rw [← h₁]
    rw [← integral_sub (soften_int n hg hC x) ((peak_int n).smul_const _)]
    simp only [smul_sub]
  rw [dist_eq_norm,e]
  have := norm_integral_le_of_norm_le (f := fun t => peak n t • (g (x-t) - g x)) ((peak_int n).mul_const (ε/2))
    (ae_of_all _ fun t => by
      rw [norm_smul,Real.norm_of_nonneg (peak_nn n t)]
      by_cases hp : peak n t = 0
      · rw [hp,zero_mul,zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (peak_nn n t)
        rw [← dist_eq_norm]
        refine (h ?_).le
        rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
        exact (peak_small hp).trans hn)
  rw [integral_mul_const,peak_total,one_mul] at this
  linarith

/-- The derivative of a mollified function is the mollified derivative. -/
theorem soften_deriv (n : ℕ) {g : Vel → E} (hg : ContDiff ℝ 1 g) {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C)
    (hD : ∀ v, ‖fderiv ℝ g v‖ ≤ C) (x : Vel) : HasFDerivAt (soften n g) (soften n (fderiv ℝ g) x) x := by
  have hc := hg.continuous
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := fun x t => peak n t • g (x-t))
    (F' := fun x t => peak n t • fderiv ℝ g (x-t)) (bound := fun t => ‖peak n t‖*C) univ_mem
    (Eventually.of_forall fun y => (soften_int n hc hC y).aestronglyMeasurable) (soften_int n hc hC x)
    (soften_int n hd hD x).aestronglyMeasurable (ae_of_all _ fun t y _ => ?_) ((peak_int n).norm.mul_const C)
    (ae_of_all _ fun t y _ => ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  · have h₁ : HasFDerivAt (fun y : Vel => y - t) (ContinuousLinearMap.id ℝ Vel) y := (hasFDerivAt_id y).sub_const t
    have h₂ := ((hg.differentiable (by simp)) (y-t)).hasFDerivAt.comp y h₁
    rw [ContinuousLinearMap.comp_id] at h₂
    exact h₂.const_smul (peak n t)

/-- A bounded Lipschitz function after mollification is a test function without decay. -/
theorem soften_mild (n : ℕ) {φ : Density} {C L : ℝ} (hC : ∀ v, |φ v| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ v w, |φ v - φ w| ≤ L * ‖v-w‖) : ∃ B, Mild (mol n φ) B := by
  have hlip : LipschitzWith ⟨L,hL0⟩ φ := LipschitzWith.of_dist_le_mul fun v w => by
    rw [Real.dist_eq,dist_eq_norm]
    exact hL v w
  have hc : Continuous φ := hlip.continuous
  have hsm := mol_smooth n hc.locallyIntegrable
  have hdif := hsm.differentiable (by simp)
  have hlm (v w : Vel) : ‖mol n φ v - mol n φ w‖ ≤ L * ‖v-w‖ := by
    rw [soften_mol]
    exact soften_sub n hc hC hL v w
  have hder (v : Vel) : ‖fderiv ℝ (mol n φ) v‖ ≤ L := by
    have h₁ : LipschitzWith ⟨L,hL0⟩ (mol n φ) := LipschitzWith.of_dist_le_mul fun v w => by
      rw [dist_eq_norm,dist_eq_norm]
      exact hlm v w
    exact norm_fderiv_le_of_lipschitz ℝ h₁
  -- the derivative falls on the kernel
  have hpc := (peak_compact n).fderiv ℝ
  have hpd : Continuous (fderiv ℝ (peak n)) := (peak_smooth n).continuous_fderiv (by simp)
  have hpi : Integrable (fderiv ℝ (peak n)) := hpd.integrable_of_hasCompactSupport hpc
  let I := ∫ t, ‖fderiv ℝ (peak n) t‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hform (v : Vel) : fderiv ℝ (mol n φ) v = ∫ t, φ (v-t) • fderiv ℝ (peak n) t := by
    have h₁ := ((peak_compact n).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
      ((peak_smooth n).of_le (by simp)) hc.locallyIntegrable v (μ := volume)).fderiv
    change fderiv ℝ (mol n φ) v = _ at h₁
    rw [h₁]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ext x
    simp [ContinuousLinearMap.precompL_apply,mul_comm]
  have hint (v : Vel) : Integrable fun t => φ (v-t) • fderiv ℝ (peak n) t := by
    refine (hpi.norm.const_mul C).mono' ((hc.comp (continuous_const.sub continuous_id)).smul hpd).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  refine ⟨L + L*I,hsm,by positivity,fun v => (hder v).trans (by linarith [mul_nonneg hL0 hI]),fun v w => ?_⟩
  rw [hform,hform,← integral_sub (hint v) (hint w)]
  have h₂ := norm_integral_le_of_norm_le (f := fun t => φ (v-t) • fderiv ℝ (peak n) t - φ (w-t) • fderiv ℝ (peak n) t)
    (hpi.norm.const_mul (L*‖v-w‖)) (ae_of_all _ fun t => by
      rw [← sub_smul,norm_smul]
      refine mul_le_mul_of_nonneg_right ((hL _ _).trans (le_of_eq ?_)) (norm_nonneg _)
      rw [sub_sub_sub_cancel_right])
  refine h₂.trans ?_
  rw [integral_const_mul]
  have := mul_nonneg hL0 (norm_nonneg (v-w))
  change L*‖v-w‖*I ≤ (L+L*I)*‖v-w‖
  nlinarith

end Kinetic.Outside
end
