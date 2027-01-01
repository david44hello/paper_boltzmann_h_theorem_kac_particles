module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma quadratic_eq_zero_iff {u w : ℝ} (hw : 0 ≤ w) :
    quadratic u w = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    rw [quadratic, if_neg hu] at h
    by_cases hz : w = 0
    · rw [if_pos hz] at h
      exact ENNReal.top_ne_zero h
    · rw [if_neg hz] at h
      have hw' : 0 < w := lt_of_le_of_ne hw (Ne.symm hz)
      have hp : 0 < u ^ 2 / w := div_pos (sq_pos_of_ne_zero hu) hw'
      exact (ENNReal.ofReal_pos.mpr hp).ne' h
  · intro hu
    simp [quadratic, hu]

private lemma measurable_quadratic {α : Type*} [MeasurableSpace α]
    {u w : α → ℝ} (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun x => quadratic (u x) (w x)) := by
  have su : MeasurableSet {x | u x = 0} :=
    measurableSet_eq_fun hu measurable_const
  have sw : MeasurableSet {x | w x = 0} :=
    measurableSet_eq_fun hw measurable_const
  simp only [quadratic, pow_two]
  exact Measurable.ite su measurable_const
    (Measurable.ite sw measurable_const ((hu.mul hu).div hw).ennreal_ofReal)

theorem integrated_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u w : α → ℝ} (hu : Measurable u) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    (∫⁻ x, quadratic (u x) (w x) ∂μ) = 0 ↔ ∀ᵐ x ∂μ, u x = 0 := by
  rw [lintegral_eq_zero_iff (measurable_quadratic hu hw)]
  change (∀ᵐ x ∂μ, quadratic (u x) (w x) = 0) ↔ ∀ᵐ x ∂μ, u x = 0
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact (quadratic_eq_zero_iff (hw0 x)).mp hx
  · intro h
    filter_upwards [h] with x hx
    exact (quadratic_eq_zero_iff (hw0 x)).mpr hx

end Kinetic
end
