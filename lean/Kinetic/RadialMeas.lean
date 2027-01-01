module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian
public import Kinetic.SphereNormalized
public import Kinetic.SpherePolar
public import Kinetic.SphericalBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem radialMean_measurable {U : Pair → ℝ} (hu : Measurable U) :
    Measurable (radialMean U) := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hm : Measurable (fun p : Pair × Direction =>
      (p.1.1, ‖p.1.2‖ • p.2.val)) := by
    fun_prop
  have h : Measurable (fun p : Pair × Direction =>
      U (p.1.1, ‖p.1.2‖ • p.2.val)) := hu.comp hm
  unfold radialMean
  exact (h.stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable

theorem centeredSmall_measurable {U : Pair → ℝ} (hu : Measurable U) (δ : ℝ) :
    Measurable (centeredSmall δ U) := by
  have hs : MeasurableSet {z : Pair | ‖z.2‖ < δ} :=
    measurableSet_lt measurable_snd.norm measurable_const
  unfold centeredSmall
  exact Measurable.ite hs (hu.sub (radialMean_measurable hu)) measurable_const

end Kinetic
end
