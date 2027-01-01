module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem local_component {f : Density} {G : VectorField} (h : AngularGradient f G) (i : Fin 3) :
    LocallyIntegrableOn (fun z => G z i) offAxis := by
  let P : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
  intro x hx
  obtain ⟨s, hs, hG⟩ := h.1 x hx
  refine ⟨s, hs, ?_⟩
  exact P.integrable_comp hG

theorem gradient_congr {f : Density} {G H : VectorField} (h : AngularGradient f G)
    (he : G =ᵐ[volume] H) : AngularGradient f H := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hG⟩ := h.1 x hx
    refine ⟨s, hs, ?_⟩
    exact Integrable.congr hG (ae_restrict_of_ae he)
  · filter_upwards [h.2.1, he] with z hz hez
    intro hzero
    exact hez.symm.trans (hz hzero)
  · intro φ hφ hc hs i
    refine Eq.trans ?_ (h.2.2 φ hφ hc hs i)
    apply integral_congr_ae
    filter_upwards [he] with z hz
    change H z i * φ z = G z i * φ z
    rw [hz]

end Kinetic
end
