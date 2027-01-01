module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem bounded_transfer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} {Q : β → ℝ≥0∞} {C : ℝ≥0∞}
    (hq : Measurable Q) (hk : Measurable (Function.uncurry K))
    (hu : ∀ y, (∫⁻ x, K x y ∂μ) ≤ C * Q y) :
    (∫⁻ x, ∫⁻ y, K x y ∂ν ∂μ) ≤ C * ∫⁻ y, Q y ∂ν := by
  rw [lintegral_lintegral_swap hk.aemeasurable]
  calc
    _ ≤ ∫⁻ y, C * Q y ∂ν := lintegral_mono (fun y => hu y)
    _ = _ := lintegral_const_mul C hq

theorem integrate_marginals {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α → ℝ≥0∞} {q : β → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (h : (∫⁻ x, p x ∂μ) = 1) (C : ℝ≥0∞) :
    (∫⁻ z : α × β, p z.1 * q z.2 * C ∂μ.prod ν) = (∫⁻ y, q y ∂ν) * C := by
  have hpq : Measurable (fun z : α × β => p z.1 * q z.2) :=
    (hp.comp measurable_fst).mul (hq.comp measurable_snd)
  rw [lintegral_mul_const C hpq, lintegral_prod _ hpq.aemeasurable]
  change (∫⁻ x, ∫⁻ y, p x * q y ∂ν ∂μ) * C = _
  have inner (x : α) : (∫⁻ y, p x * q y ∂ν) = p x * ∫⁻ y, q y ∂ν :=
    lintegral_const_mul (p x) hq
  simp only [inner, lintegral_mul_const _ hp, h, one_mul]

end Kinetic
end
