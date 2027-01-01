module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialUncut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

theorem uniform_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {s t T C : ℝ} {F : ℝ × α → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hm : Measurable F) (hb : ∀ r ∈ Icc 0 T, Integrable (fun x => F (r,x)) μ ∧
      (∫ x, ‖F (r,x)‖ ∂μ) ≤ C) :
    Integrable F ((volume.restrict (Ioc s t)).prod μ) ∧
    (∫ p, ‖F p‖ ∂(volume.restrict (Ioc s t)).prod μ) ≤ T*C := by
  have hh : ∀ᵐ r ∂volume.restrict (Ioc s t), Integrable (fun x => F (r,x)) μ ∧
      (∫ x, ‖F (r,x)‖ ∂μ) ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hb r ⟨hs.trans hr.1.le,hr.2.trans ht⟩
  have hp (r : ℝ) : 0 ≤ ∫ x, ‖F (r,x)‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hi : Integrable (fun r => ∫ x, ‖F (r,x)‖ ∂μ) (volume.restrict (Ioc s t)) := by
    refine (integrable_const C).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hh] with r hr
    rw [Real.norm_of_nonneg (hp r)]
    exact hr.2
  have h := (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hh.mono fun _ h => h.1,hi⟩
  refine ⟨h, ?_⟩
  rw [integral_prod _ (show Integrable (fun p => ‖F p‖) _ from h.norm)]
  refine (integral_mono_ae hi (integrable_const C) (hh.mono fun _ h => h.2)).trans ?_
  have hC := (hp s).trans (hb s ⟨hs,hst.trans ht⟩).2
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hC

end Radial

end Kinetic
end
