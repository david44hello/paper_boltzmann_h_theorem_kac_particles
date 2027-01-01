module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem split_cost {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P f g : α → ℝ≥0∞} {A B : ℝ≥0∞} (hf : Measurable f)
    (hf' : (∫⁻ x, f x ∂μ) ≤ A) (hg' : (∫⁻ x, g x ∂μ) ≤ B)
    (h : ∀ᵐ x ∂μ, P x ≤ f x ∨ P x ≤ g x) :
    (∫⁻ x, P x ∂μ) ≤ A + B := by
  calc
    (∫⁻ x, P x ∂μ) ≤ ∫⁻ x, f x + g x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      rcases hx with hx | hx
      · exact hx.trans (le_add_of_nonneg_right bot_le)
      · exact hx.trans (le_add_of_nonneg_left bot_le)
    _ = (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) := by
      rw [lintegral_add_left hf]
    _ ≤ A + B := add_le_add hf' hg'

theorem cost_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν]
    {Q : β → ℝ≥0∞} {K : α → β → ℝ≥0∞} {C : ℝ≥0∞}
    (hq : Measurable Q) (hk : Measurable (Function.uncurry K)) :
    Measurable (fun x => ∫⁻ y, K x y * (C * Q y) ∂ν) := by
  apply Measurable.lintegral_prod_right
  change Measurable (fun p : α × β => K p.1 p.2 * (C * Q p.2))
  have hc : Measurable (fun _ : α × β => C) := measurable_const
  exact hk.mul (hc.mul (hq.comp measurable_snd))

end Kinetic
end
