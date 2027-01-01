module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialSlab

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

open scoped ContDiff

theorem multiply_cutoff {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hi : Integrable F μ) {χ : ℕ → Density} (hχ : ∀ n, IsTest (χ n))
    (hb : ∀ n v, χ n v ∈ Icc (0:ℝ) 1) (he : ∀ v, ∀ᶠ n in atTop, χ n v = 1)
    {x : α → Vel} (hx : Measurable x) :
    Tendsto (fun n => ∫ p, χ n (x p) * F p ∂μ) atTop (𝓝 (∫ p, F p ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
    (fun n => (((hχ n).1.continuous.measurable.comp hx).aestronglyMeasurable.mul hi.1))
    hi.norm ?_ ?_
  · intro n
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (hb n (x p)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _ _).2
  · filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he (x p)] with n hn
    simp [hn]

theorem Profile.extend {γ T R s t C : ℝ} {g : Path} (h : Profile γ T g) (hr : 0 ≤ R)
    {φ : Density} (hm : ContDiff ℝ ∞ φ) (hb : ∀ v, ‖φ v‖ ≤ C * cap R v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ v, φ v * g t v) - (∫ v, φ v * g s v) =
      ∫ z : Slab, φ z.2 * source γ g z ∂(volume.restrict (Ioc s t)).prod volume := by
  obtain ⟨χ,hχ,hb',he,_⟩ := smooth_cutoff
  have hi (u) (hu : u ∈ Icc 0 T) : Integrable (fun v => φ v * g u v) := by
    refine ((cap_int hr (h.int u hu)).norm.const_mul C).mono'
      (hm.continuous.aestronglyMeasurable.mul (h.int u hu).1) ?_
    filter_upwards with v
    simp only [norm_mul,Real.norm_of_nonneg (cap_nonneg hr _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _)
  have hj := (h.weighted_source hr hm.continuous.measurable hb).mono_measure (restrict_slab hs ht)
  refine tendsto_nhds_unique (((multiply_cutoff (hi t ⟨hs.trans hst,ht⟩) hχ hb' he measurable_id).sub
    (multiply_cutoff (hi s ⟨hs,hst.trans ht⟩) hχ hb' he measurable_id)).congr' ?_)
      (multiply_cutoff hj hχ hb' he measurable_snd)
  filter_upwards with n
  have htest : IsTest (fun v => χ n v * φ v) :=
    ⟨(hχ n).1.mul hm,(hχ n).2.mul_right⟩
  have hbound (v) : ‖χ n v * φ v‖ ≤ C * cap R v := by
    rw [norm_mul,Real.norm_of_nonneg (hb' n v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb' n v).2).trans (hb v)
  simpa only [mul_assoc,id_eq] using h.test _ htest
    (h.weighted_source hr htest.1.continuous.measurable hbound) s t hs hst ht

end Radial

end Kinetic
end
