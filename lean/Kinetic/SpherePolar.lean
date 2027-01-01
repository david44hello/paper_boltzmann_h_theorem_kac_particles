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

private lemma lintegral_vel_compl_zero (f : Vel → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : ({0}ᶜ : Set Vel), f v.val
      ∂(volume : Measure Vel).comap Subtype.val) = ∫⁻ v, f v := by
  have hs : MeasurableSet ({0}ᶜ : Set Vel) :=
    (measurableSet_singleton _).compl
  have he := MeasurableEmbedding.subtype_coe hs
  have hr : Set.range (Subtype.val : ({0}ᶜ : Set Vel) → Vel) =
      ({0}ᶜ : Set Vel) := by
    ext v
    simp
  rw [← lintegral_map hf he.measurable, he.map_comap, hr,
    restrict_compl_singleton]

theorem sphere_polar (f : Vel → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, f v) =
    ∫⁻ z : Direction × Ioi (0:ℝ), f (z.2.val • z.1.val)
      ∂(volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2) := by
  let e := homeomorphUnitSphereProd Vel
  let g : Direction × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun z => f (e.symm z).val
  have hg : Measurable g :=
    hf.comp (measurable_subtype_coe.comp e.symm.continuous.measurable)
  have hdim : Module.finrank ℝ Vel = 3 := by
    simp [Vel, finrank_euclideanSpace]
  have hp := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hp
  calc
    (∫⁻ v, f v) =
        ∫⁻ v : ({0}ᶜ : Set Vel), f v.val
          ∂(volume : Measure Vel).comap Subtype.val :=
      (lintegral_vel_compl_zero f hf).symm
    _ = ∫⁻ v : ({0}ᶜ : Set Vel), g (e v)
          ∂(volume : Measure Vel).comap Subtype.val := by
      simp only [g, Homeomorph.symm_apply_apply]
    _ = ∫⁻ z, g z
          ∂(volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2) :=
      hp.lintegral_comp hg
    _ = _ := by rfl

end Kinetic
end
