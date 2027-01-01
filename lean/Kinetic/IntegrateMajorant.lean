module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem integrate_majorant {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α → ℝ≥0∞} {Q : β → ℝ≥0∞} {K : α → β → ℝ≥0∞} {C : ℝ≥0∞}
    (hq : Measurable Q) (hk : Measurable (Function.uncurry K))
    (hu : ∀ y, (∫⁻ x, K x y ∂μ) = 1)
    (h : ∀ᵐ x ∂μ, P x ≤ ∫⁻ y, K x y * (C * Q y) ∂ν) :
    (∫⁻ x, P x ∂μ) ≤ C * ∫⁻ y, Q y ∂ν := by
  have hc : Measurable (fun _ : α × β => C) := measurable_const
  have hf : Measurable (Function.uncurry (fun x y => K x y * (C * Q y))) :=
    hk.mul (hc.mul (hq.comp measurable_snd))
  have hky (y : β) : Measurable (fun x => K x y) := by
    have hp : Measurable (fun x : α => (x, y)) := by fun_prop
    exact hk.comp hp
  calc
    (∫⁻ x, P x ∂μ) ≤ ∫⁻ x, ∫⁻ y, K x y * (C * Q y) ∂ν ∂μ :=
      lintegral_mono_ae h
    _ = ∫⁻ y, ∫⁻ x, K x y * (C * Q y) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      first
      | exact hf.aemeasurable
      | exact hf
    _ = ∫⁻ y, C * Q y ∂ν := by
      apply lintegral_congr_ae
      filter_upwards with y
      rw [lintegral_mul_const _ (hky y), hu y, one_mul]
    _ = C * ∫⁻ y, Q y ∂ν := lintegral_const_mul C hq

end Kinetic
end
