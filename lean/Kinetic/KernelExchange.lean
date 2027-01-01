module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GaussianAdjoint
public import Kinetic.SymmetryKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def rotatedKernel (δ : ℝ) (H : Density) (R : Vel ≃ₗᵢ[ℝ] Vel) (z y : Pair) :=
  smoothWeight δ y.1 y.2 z * pairProfile H (turn R y)

theorem rotated_kernel_eq (δ : ℝ) (H : Density) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) :
    rotatedKernel δ H R z = testKernel δ H (turn R z) ∘ turn R := by
  funext y
  simp only [rotatedKernel, testKernel, Function.comp_apply, smoothWeight, turn, gRel,
    ← map_sub, LinearIsometryEquiv.norm_map]

theorem rotated_kernel_budget {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    {H : Density} (hm : Measurable H) (h : ∀ v, |H v| ≤ C * velocityLog v)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) :
    Integrable (rotatedKernel δ H R z) ∧
    (∫ y, ‖rotatedKernel δ H R z y‖) ≤ (2 * C * scaleMoment δ) * arcLog z := by
  obtain ⟨hi,_,_⟩ := gaussian_adjoint hd hm h (turn R z)
  obtain ⟨hj,hb⟩ := gaussian_adjoint_budget hd (turn R z)
  rw [rotated_kernel_eq]
  refine ⟨(turn_preserves R).integrable_comp_of_integrable hi, ?_⟩
  change (∫ y, (fun p => ‖testKernel δ H (turn R z) p‖) (turn R y)) ≤ _
  rw [rotate_integral R (fun p => ‖testKernel δ H (turn R z) p‖)]
  refine (integral_mono hi.norm (hj.const_mul C) ?_).trans ?_
  · intro y
    have hw := (smoothWeight_pos hd y.1 y.2 (turn R z)).le
    simp only [testKernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
    rw [mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ?_ hw
    unfold pairProfile pairTest
    rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h _) (h _))
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb hC).trans_eq ?_
    simp only [arcLog,arcScale,turn,LinearIsometryEquiv.norm_map]
    ring

def jointKernel (δ : ℝ) (H : Density) (R : Vel ≃ₗᵢ[ℝ] Vel) (U : Pair → ℝ)
    (p : Pair × Pair) := U p.1 * rotatedKernel δ H R p.1 p.2

theorem joint_kernel_integrable {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    {H : Density} (hm : Measurable H) (h : ∀ v, |H v| ≤ C * velocityLog v)
    (R : Vel ≃ₗᵢ[ℝ] Vel) {U : Pair → ℝ} (hu : Measurable U)
    (hi : Integrable (fun z => U z * arcLog z)) :
    Integrable (jointKernel δ H R U) ((volume : Measure Pair).prod volume) := by
  have hL := ((pairProfile_meas hm).comp (turn_preserves R).measurable).comp
    (measurable_snd : Measurable (Prod.snd : Pair × Pair → Pair))
  have hW : Measurable (fun p : Pair × Pair => smoothWeight δ p.2.1 p.2.2 p.1) := by
    unfold smoothWeight gCenter gRel
    fun_prop
  have hj : Measurable (jointKernel δ H R U) := (hu.comp measurable_fst).mul (hW.mul hL)
  rw [integrable_prod_iff hj.aestronglyMeasurable]
  have he := rotated_kernel_budget hd hC hm h R
  refine ⟨ae_of_all _ (fun z => (he z).1.const_mul (U z)), ?_⟩
  refine (hi.norm.const_mul (2*C*scaleMoment δ)).mono'
    hj.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [jointKernel,norm_mul,integral_const_mul]
  rw [Real.norm_of_nonneg (zero_le_one.trans (arcLog_one z)),mul_left_comm _ ‖U z‖]
  exact mul_le_mul_of_nonneg_left (he z).2 (norm_nonneg _)

theorem kernel_exchange {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    {H : Density} (hm : Measurable H) (h : ∀ v, |H v| ≤ C * velocityLog v)
    (R : Vel ≃ₗᵢ[ℝ] Vel) {U : Pair → ℝ} (hu : Measurable U)
    (hi : Integrable (fun z => U z * arcLog z)) :
    Integrable (fun z => U z * ∫ v, singleKernel δ H (turn R z) v) ∧
    Integrable (fun y => pairSmoothed δ U y * pairProfile H (turn R y)) ∧
    (∫ z, U z * ∫ v, singleKernel δ H (turn R z) v) =
      ∫ y, pairSmoothed δ U y * pairProfile H (turn R y) := by
  have hj := joint_kernel_integrable hd hC hm h R hu hi
  have he (z : Pair) : U z * (∫ v, singleKernel δ H (turn R z) v) =
      ∫ y, jointKernel δ H R U (z,y) := by
    simp only [jointKernel,integral_const_mul,rotated_kernel_eq,Function.comp_apply]
    rw [rotate_integral,(gaussian_adjoint hd hm h _).2.2]
  have hf (y : Pair) : pairSmoothed δ U y * pairProfile H (turn R y) =
      ∫ z, jointKernel δ H R U (z,y) := by
    rw [pairSmoothed,smoothPair,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    unfold jointKernel rotatedKernel smoothWeight
    ring
  simp_rw [he,hf]
  exact ⟨hj.integral_prod_left,hj.integral_prod_right,
    (integral_prod _ hj).symm.trans (integral_prod_symm _ hj)⟩

def testAgainst (δ : ℝ) (H : Density) (R : Vel ≃ₗᵢ[ℝ] Vel) (U : Pair → ℝ) (z : Pair) :=
  ∫ v, H v * (U z * testDifference R (gaussianTest δ v) z)

theorem against_eq (δ : ℝ) (H : Density) (R : Vel ≃ₗᵢ[ℝ] Vel) (U : Pair → ℝ) (z : Pair) :
    testAgainst δ H R U z = U z * ∫ v, H v * testDifference R (gaussianTest δ v) z := by
  rw [testAgainst, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem difference_exchange {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    {H : Density} (hm : Measurable H) (h : ∀ v, |H v| ≤ C * velocityLog v)
    (R : Vel ≃ₗᵢ[ℝ] Vel) {U : Pair → ℝ} (hu : Measurable U)
    (hi : Integrable (fun z => U z * arcLog z)) :
    Integrable (fun y => pairSmoothed δ U y * (pairProfile H (turn R y) - pairProfile H y)) ∧
    (∫ z, testAgainst δ H R U z) =
      ∫ y, pairSmoothed δ U y * (pairProfile H (turn R y) - pairProfile H y) := by
  obtain ⟨hi₁,hj₁,he₁⟩ := kernel_exchange hd hC hm h R hu hi
  have h₀ (z : Pair) : turn (LinearIsometryEquiv.refl ℝ Vel) z = z := rfl
  have hh := kernel_exchange hd hC hm h (LinearIsometryEquiv.refl ℝ Vel) hu hi
  simp only [h₀] at hh
  obtain ⟨hi₂,hj₂,he₂⟩ := hh
  have htest (z) : testAgainst δ H R U z = (U z * ∫ v, singleKernel δ H (turn R z) v) -
      (U z * ∫ v, singleKernel δ H z v) := by
    rw [against_eq, ← mul_sub, ← integral_sub (gaussian_adjoint hd hm h _).2.1
      (gaussian_adjoint hd hm h _).2.1]
    simp only [testDifference,mul_sub,singleKernel,pairProfile,turn]
  simp only [htest, mul_sub]
  exact ⟨hj₁.sub hj₂, by rw [integral_sub hi₁ hi₂, integral_sub hj₁ hj₂, he₁, he₂]⟩

end Kinetic
end
