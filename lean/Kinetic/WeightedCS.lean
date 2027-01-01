module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound
public import Kinetic.MeanUpper
public import Kinetic.QuadSplit
public import Kinetic.MomentControl

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem weighted_cs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m d u : α → ℝ} {M : ℝ}
    (hm : Integrable m μ) (hd : Integrable d μ)
    (hm0 : ∀ᵐ x ∂μ, 0 ≤ m x) (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hu : AEStronglyMeasurable u μ) (h : ∀ᵐ x ∂μ, (u x)^2 ≤ m x * d x)
    (hM : (∫ x, m x ∂μ) ≤ M) :
    Integrable u μ ∧ (∫ x, u x ∂μ)^2 ≤ M * ∫ x, d x ∂μ := by
  obtain ⟨hi, hcs⟩ := weak_change_integrable hm hd hm0 hd0 hu h
  refine ⟨hi, ?_⟩
  have habs : |∫ x, u x ∂μ| ≤ ∫ x, |u x| ∂μ := by
    apply abs_integral_le_integral_abs
  calc
    (∫ x, u x ∂μ)^2 = |∫ x, u x ∂μ|^2 := (sq_abs _).symm
    _ ≤ (∫ x, |u x| ∂μ)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (∫ x, m x ∂μ) * ∫ x, d x ∂μ := hcs
    _ ≤ M * ∫ x, d x ∂μ :=
      mul_le_mul_of_nonneg_right hM (integral_nonneg_of_ae hd0)

end Kinetic
end
