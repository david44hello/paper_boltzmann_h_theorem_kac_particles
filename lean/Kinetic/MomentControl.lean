module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma quadratic_control {M D U : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ r s : ℝ, 2 * r * s * U ≤ r ^ 2 * M + s ^ 2 * D) :
    U ^ 2 ≤ M * D := by
  rcases hM.eq_or_lt with hM | hM
  · subst M
    nlinarith only [h (D + 1) U, mul_nonneg hD (sq_nonneg U)]
  · by_contra! hbad
    nlinarith only [h U M, mul_pos hM (sub_pos.mpr hbad)]

theorem weak_change_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m u d : α → ℝ}
    (hm : Integrable m μ) (hd : Integrable d μ)
    (hm0 : ∀ᵐ x ∂μ, 0 ≤ m x) (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hu : AEStronglyMeasurable u μ) (bound : ∀ᵐ x ∂μ, (u x)^2 ≤ m x * d x) :
    Integrable u μ ∧ (∫ x, |u x| ∂μ)^2 ≤ (∫ x, m x ∂μ) * ∫ x, d x ∂μ := by
  have hpoint (r s : ℝ) :
      ∀ᵐ x ∂μ, 2 * r * s * |u x| ≤ r ^ 2 * m x + s ^ 2 * d x := by
    filter_upwards [hm0, hd0, bound] with x hmx hdx hx
    have hu2 : |u x| ^ 2 ≤ m x * d x := by
      rwa [sq_abs]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [sq_nonneg (r ^ 2 * m x - s ^ 2 * d x),
      mul_le_mul_of_nonneg_left hu2 (sq_nonneg (r * s))]
  have hi : Integrable u μ := by
    refine (hm.add hd).mono' hu ?_
    filter_upwards [hpoint 1 1] with x hx
    rw [Real.norm_eq_abs]
    change |u x| ≤ m x + d x
    linarith only [hx, abs_nonneg (u x)]
  refine ⟨hi, quadratic_control (integral_nonneg_of_ae hm0)
    (integral_nonneg_of_ae hd0) ?_⟩
  intro r s
  calc
    _ = ∫ x, (2 * r * s) * |u x| ∂μ := by
      rw [integral_const_mul]
    _ ≤ ∫ x, (r ^ 2 * m x + s ^ 2 * d x) ∂μ :=
      integral_mono_ae (hi.abs.const_mul (2 * r * s))
        ((hm.const_mul (r ^ 2)).add (hd.const_mul (s ^ 2)))
        (hpoint r s)
    _ = _ := by
      rw [integral_add (hm.const_mul (r ^ 2)) (hd.const_mul (s ^ 2)),
        integral_const_mul, integral_const_mul]

end Kinetic
end
