module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem weighted_measure_exchange {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {e : A → B} (he : Measurable e)
    {d : B → ℝ} (hd : Measurable d) (hn : ∀ z, 0 ≤ d z)
    (h : ∀ F : B → ℝ≥0∞, Measurable F →
      (∫⁻ x, F (e x) ∂μ) = ∫⁻ y, ENNReal.ofReal (d y) * F y ∂ν)
    {g : B → ℝ} (hg : Measurable g) (hi : Integrable g ν)
    (hs : ∀ᵐ z ∂ν, d z = 0 → g z = 0) :
    Integrable (fun x => g (e x) / d (e x)) μ ∧
      (∫ x, g (e x) / d (e x) ∂μ) = ∫ y, g y ∂ν := by
  have hq : Measurable (fun y => g y / d y) := hg.div hd
  have hnorm :
      (∫⁻ x, ENNReal.ofReal ‖g (e x) / d (e x)‖ ∂μ) = ∫⁻ y, ENNReal.ofReal ‖g y‖ ∂ν := by
    calc
      (∫⁻ x, ENNReal.ofReal ‖g (e x) / d (e x)‖ ∂μ)
        = ∫⁻ y, ENNReal.ofReal (d y) * ENNReal.ofReal ‖g y / d y‖ ∂ν :=
          h (fun y => ENNReal.ofReal ‖g y / d y‖)
            (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hq))
      _ = ∫⁻ y, ENNReal.ofReal ‖g y‖ ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hs] with y hy
          by_cases hdz : d y = 0
          · simp [hdz, hy hdz]
          · rw [← ENNReal.ofReal_mul (hn y), norm_div, Real.norm_of_nonneg (hn y),
              mul_div_cancel₀ ‖g y‖ hdz]
  have hfi : HasFiniteIntegral (fun x => g (e x) / d (e x)) μ := by
    rw [hasFiniteIntegral_iff_norm,hnorm]
    exact (hasFiniteIntegral_iff_norm g).mp hi.hasFiniteIntegral
  have hint : Integrable (fun x => g (e x) / d (e x)) μ :=
    ⟨(hq.comp he).aestronglyMeasurable, hfi⟩
  have hpos :
      (∫⁻ x, ENNReal.ofReal (g (e x) / d (e x)) ∂μ) = ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
    calc
      (∫⁻ x, ENNReal.ofReal (g (e x) / d (e x)) ∂μ)
        = ∫⁻ y, ENNReal.ofReal (d y) * ENNReal.ofReal (g y / d y) ∂ν :=
          h (fun y => ENNReal.ofReal (g y / d y)) (ENNReal.measurable_ofReal.comp hq)
      _ = ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hs] with y hy
          by_cases hdz : d y = 0
          · simp [hdz, hy hdz]
          · rw [← ENNReal.ofReal_mul (hn y), mul_div_cancel₀ (g y) hdz]
  have hneg :
      (∫⁻ x, ENNReal.ofReal (-(g (e x) / d (e x))) ∂μ) = ∫⁻ y, ENNReal.ofReal (-g y) ∂ν := by
    calc
      (∫⁻ x, ENNReal.ofReal (-(g (e x) / d (e x))) ∂μ)
        = ∫⁻ y, ENNReal.ofReal (d y) * ENNReal.ofReal (-(g y / d y)) ∂ν :=
          h (fun y => ENNReal.ofReal (-(g y / d y))) (ENNReal.measurable_ofReal.comp hq.neg)
      _ = ∫⁻ y, ENNReal.ofReal (-g y) ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hs] with y hy
          by_cases hdz : d y = 0
          · simp [hdz, hy hdz]
          · rw [← ENNReal.ofReal_mul (hn y), mul_neg, mul_div_cancel₀ (g y) hdz]
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hpos, hneg]

end Kinetic
end
