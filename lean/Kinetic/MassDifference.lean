module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.CoshFactor
public import Kinetic.GaussianBounds
public import Kinetic.SymmetryKernel
public import Kinetic.EvenRepresentation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem smoothPair_residual {F G : Pair → ℝ} (hf : Integrable F) (hg : Integrable G)
    (he : evenPair F) (he' : evenPair G) {δ : ℝ} (hd : 0 < δ) (c k : Vel)
    (hN : localMass δ c G = localMass δ c F) :
    Integrable (fun z => damping δ c z * (Real.cosh (crossArg δ k z.2) - 1) * (F z - G z)) ∧
    smoothPair δ F c k - smoothPair δ G c k =
      gRel δ k * ∫ z, damping δ c z * (Real.cosh (crossArg δ k z.2) - 1) * (F z - G z) := by
  obtain ⟨hiF, eqF⟩ := cosh_representation hf he hd c k
  obtain ⟨hiG, eqG⟩ := cosh_representation hg he' hd c k
  have hdF := damping_integrable hf hd c
  have hdG := damping_integrable hg hd c
  have hcosh : Integrable (fun z : Pair =>
      damping δ c z * Real.cosh (crossArg δ k z.2) * F z -
      damping δ c z * Real.cosh (crossArg δ k z.2) * G z) :=
    hiF.sub hiG
  have hmass : Integrable (fun z : Pair =>
      damping δ c z * F z - damping δ c z * G z) :=
    hdF.sub hdG
  have hform :
      (fun z : Pair => damping δ c z * (Real.cosh (crossArg δ k z.2) - 1) *
        (F z - G z)) =
      (fun z : Pair =>
        (damping δ c z * Real.cosh (crossArg δ k z.2) * F z -
         damping δ c z * Real.cosh (crossArg δ k z.2) * G z) -
        (damping δ c z * F z - damping δ c z * G z)) := by
    funext z
    ring
  rw [hform]
  constructor
  · exact hcosh.sub hmass
  · unfold localMass at hN
    rw [eqF, eqG, integral_sub hcosh hmass, integral_sub hiF hiG,
      integral_sub hdF hdG, hN]
    ring

theorem localMass_avg {F G : Pair → ℝ} (hf : Integrable F) (hg : Integrable G)
    {δ : ℝ} (hd : 0 < δ) (c : Vel) (hN : localMass δ c G = localMass δ c F) :
    Integrable (fun z => damping δ c z * ((F z + G z)/2)) ∧
    (∫ z, damping δ c z * ((F z + G z)/2)) = localMass δ c F := by
  have hdF := damping_integrable hf hd c
  have hdG := damping_integrable hg hd c
  have hform :
      (fun z : Pair => damping δ c z * ((F z + G z)/2)) =
      (fun z : Pair => (damping δ c z * F z + damping δ c z * G z) / 2) := by
    funext z
    ring
  rw [hform]
  constructor
  · exact (hdF.add hdG).div_const 2
  · unfold localMass at hN ⊢
    rw [integral_div, integral_add hdF hdG, hN]
    ring

end Kinetic
end
