module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma normalized_sphere_integral (μ : Measure Direction)
    [IsFiniteMeasure μ] (g : Direction → ℝ≥0∞) :
    (∫⁻ _ : Direction, (∫⁻ σ, g σ ∂((μ univ)⁻¹ • μ)) ∂μ) =
      ∫⁻ σ, g σ ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have hmass : μ univ ≠ 0 := by
    intro h
    apply hμ
    apply Measure.ext
    intro s _
    change μ s = 0
    exact le_antisymm ((measure_mono (subset_univ s)).trans h.le) bot_le
  rw [lintegral_const, lintegral_smul_measure]
  change ((μ univ)⁻¹ * (∫⁻ σ, g σ ∂μ)) * μ univ = _
  rw [mul_comm _ (μ univ), ← mul_assoc,
    ENNReal.mul_inv_cancel hmass (measure_ne_top μ univ), one_mul]

private lemma spherical_average_measurable (f : Vel → ℝ≥0∞)
    (hf : Measurable f) :
    Measurable (fun v : Vel =>
      ∫⁻ σ : Direction, f (‖v‖ • σ.val) ∂sphereLaw) := by
  have hm : Measurable (fun p : Vel × Direction =>
      ‖p.1‖ • p.2.val) := by
    fun_prop
  have h : Measurable (fun p : Vel × Direction =>
      f (‖p.1‖ • p.2.val)) := hf.comp hm
  simp only [sphereLaw, lintegral_smul_measure]
  exact measurable_const.mul h.lintegral_prod_right'

private lemma polar_sphere_swap (g : Vel → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : Direction × Ioi (0:ℝ), g (z.2.val • z.1.val)
      ∂(volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) =
    ∫⁻ r : Ioi (0:ℝ), (∫⁻ σ : Direction, g (r.val • σ.val)
      ∂(volume : Measure Vel).toSphere) ∂(Measure.volumeIoiPow 2) := by
  have hm : Measurable (fun z : Direction × Ioi (0:ℝ) =>
      z.2.val • z.1.val) := by
    fun_prop
  apply lintegral_prod_symm
  exact (hg.comp hm).aemeasurable

theorem spherical_bound (f : Vel → ℝ≥0∞) (hf : Measurable f)
    (polar : ∀ g : Vel → ℝ≥0∞, Measurable g →
      (∫⁻ v, g v) =
      ∫⁻ z : Direction × Ioi (0:ℝ), g (z.2.val • z.1.val)
        ∂(volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) :
    (∫⁻ v : Vel, ∫⁻ σ : Direction, f (‖v‖ • σ.val) ∂sphereLaw) = ∫⁻ v, f v := by
  let g : Vel → ℝ≥0∞ := fun v =>
    ∫⁻ σ : Direction, f (‖v‖ • σ.val) ∂sphereLaw
  have hg : Measurable g := spherical_average_measurable f hf
  change (∫⁻ v, g v) = ∫⁻ v, f v
  rw [polar g hg, polar f hf, polar_sphere_swap g hg,
    polar_sphere_swap f hf]
  apply lintegral_congr_ae
  filter_upwards with r
  have hnorm (σ : Direction) : ‖r.val • σ.val‖ = r.val := by
    have hσ : ‖σ.val‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using σ.property
    rw [norm_smul, hσ, mul_one, Real.norm_eq_abs, abs_of_pos r.property]
  simp only [g, hnorm]
  exact normalized_sphere_integral (volume : Measure Vel).toSphere
    (fun σ : Direction => f (r.val • σ.val))

end Kinetic
end
