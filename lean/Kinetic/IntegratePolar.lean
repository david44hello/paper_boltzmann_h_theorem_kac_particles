module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem integrated_polar {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p n a d r : α → ℝ≥0∞}
    (hp : Measurable p) (hn : Measurable n) (ha : Measurable a) (hd : Measurable d)
    (hr : Measurable r)
    (e : ∀ᵐ x ∂μ, 2 * p x + r x = a x + d x + 2 * n x) :
    2 * ((∫⁻ x, p x ∂μ) / 4) + (∫⁻ x, r x ∂μ) / 4 =
     (∫⁻ x, a x ∂μ) / 4 + (∫⁻ x, d x ∂μ) / 4 + 2 * ((∫⁻ x, n x ∂μ) / 4) := by
  have h : (∫⁻ x, 2 * p x + r x ∂μ) =
      (∫⁻ x, a x + d x + 2 * n x ∂μ) :=
    lintegral_congr_ae e
  have h2p : Measurable (fun x => 2 * p x) :=
    measurable_const.mul hp
  have had : Measurable (fun x => a x + d x) :=
    ha.add hd
  rw [lintegral_add_left h2p, lintegral_add_left had,
    lintegral_add_left ha, lintegral_const_mul 2 hp,
    lintegral_const_mul 2 hn] at h
  simpa only [ENNReal.div_eq_inv_mul, mul_add, mul_left_comm] using
    congrArg (fun z : ℝ≥0∞ => z / 4) h

end Kinetic
end
