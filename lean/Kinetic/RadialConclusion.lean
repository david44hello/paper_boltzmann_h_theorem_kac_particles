module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialWeak
public import Kinetic.CutoffAngular
public import Kinetic.BoltzmannChain
public import Kinetic.BoltzmannMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open Radial

/-- Corollary 5.5. The sole companion input is the mass theorem. -/
theorem radial_conservation (cm : Matter.MassConservation) : corRadial := by
  intro γ T f h
  have hc := radial_mass cm h
  obtain ⟨g,hg,he⟩ := profile_exists cm h
  have hlo : -4 ≤ γ := by linarith only [hg.lo]
  have ha := angular_unit
  have hfin := (bounded_angular (b := fun _ => 1) zero_le_one (fun _ _ => le_rfl)).2
  have hsol := hg.solution
  have hcons := boltzmann_conserves hlo hg.hi ha.1 ha.2.1 hfin hg.pos g hsol
  have hbal := boltzmann_balance hlo hg.hi ha hsol
  have hE (t) (ht : t ∈ Icc 0 T) : energy (f t) = energy (g t) :=
    integral_congr_ae (velocity_congr (he t ht) _)
  have hH (t) (ht : t ∈ Icc 0 T) : entropy (f t) = entropy (g t) := by
    apply integral_congr_ae
    filter_upwards [he t ht] with v hv
    rw [hv]
  refine ⟨?_,fun t ht => entropy_congr (he t ht).symm (hbal.1 t ht),?_⟩
  · intro t ht
    exact ⟨(hg.energy_bound.2.2.1 t ht).2.2.2.congr (velocity_congr (he t ht).symm _),
      hc t ht,(hE t ht).trans ((hcons t ht).2.2.trans (hE 0 hg.zero).symm)⟩
  · intro s t hs hst ht
    rw [production_match hs ht he γ,hH s ⟨hs,hst.trans ht⟩,hH t ⟨hs.trans hst,ht⟩]
    exact hbal.2 s t hs hst ht

end Kinetic
end
