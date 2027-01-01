module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem weighted_ofReal_transfer {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ≥0∞} {p : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable (fun x => p x * (A x).toReal) μ) :
    ENNReal.ofReal (r * ∫ x, p x * (A x).toReal ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (p x) * (ENNReal.ofReal r * A x) ∂μ := by
  rw [← integral_const_mul]
  rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul r)
    (ae_of_all μ fun x => mul_nonneg hr (mul_nonneg (hp x) ENNReal.toReal_nonneg))]
  refine lintegral_mono fun x => ?_
  rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (hp x), mul_left_comm]
  gcongr <;> apply ENNReal.ofReal_toReal_le

end Kinetic
end
