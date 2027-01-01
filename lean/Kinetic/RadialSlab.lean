module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialLocal
public import Kinetic.TestCutoff

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T R D s t B : ℝ} {g : Path}

theorem Profile.time_bound (h : Profile γ T g) (hr : 0 ≤ R) (hd : 1 ≤ D)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hb : ∀ τ ∈ Icc 0 T, clipped R (g τ) ≤ B) :
    Integrable (fun z : Slab => cap R z.2 * source γ g z)
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ z : Slab, ‖cap R z.2 * source γ g z‖ ∂(volume.restrict (Ioc s t)).prod volume) ≤
      T * (4 * lossBound γ D (mass (g 0)) B) := by
  apply uniform_integral hs hst ht (((cap_meas R).comp measurable_snd).mul (source_meas h.meas γ))
  intro τ hτ
  obtain ⟨hi,hv⟩ := h.source_bound hr hd hτ
  refine ⟨hi,hv.trans ?_⟩
  have := h.mass_nn
  have := avg_nonneg γ
  have hD := zero_lt_one.trans_le hd
  unfold lossBound
  gcongr
  exact hb _ hτ

theorem Profile.slab_cap (h : Profile γ T g) (hr : 0 ≤ R) :
    Integrable (fun z : Slab => cap R z.2 * source γ g z) (slab T) := by
  rw [slab,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact (h.time_bound hr (D := 1) le_rfl le_rfl h.pos.le le_rfl
    (B := R * mass (g 0)) fun _ ht => h.clip_le hr ht).1

theorem Profile.weighted_source (h : Profile γ T g) (hr : 0 ≤ R)
    {φ : Density} (hm : Measurable φ) {C : ℝ} (hb : ∀ v, ‖φ v‖ ≤ C * cap R v) :
    Integrable (fun z : Slab => φ z.2 * source γ g z) (slab T) := by
  refine ((h.slab_cap hr).norm.const_mul C).mono'
    ((hm.comp measurable_snd).mul (source_meas h.meas γ)).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [norm_mul,Real.norm_of_nonneg (cap_nonneg hr _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem restrict_slab (hs : 0 ≤ s) (ht : t ≤ T) :
    (volume.restrict (Ioc s t)).prod (volume : Measure Vel) ≤ slab T :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc hs ht))) le_rfl

end Radial

end Kinetic
end
