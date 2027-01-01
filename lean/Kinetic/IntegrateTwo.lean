module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem lintegral_prod_unit {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    (h : (∫⁻ x, p x ∂μ) = 1) (k : (∫⁻ y, q y ∂ν) = 1) :
    (∫⁻ z : α × β, p z.1 * q z.2 ∂μ.prod ν) = 1 := by
  have hm : Measurable (fun z : α × β => p z.1 * q z.2) :=
    (hp.comp measurable_fst).mul (hq.comp measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const_mul _ hq, k, mul_one, h]

end Kinetic
end
