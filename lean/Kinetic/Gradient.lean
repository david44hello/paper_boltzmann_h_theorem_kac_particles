module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Selected
public import Kinetic.MollLocal
public import Kinetic.MollTest
public import Kinetic.GradientProjection
public import Kinetic.LandauAE
public import Kinetic.Main
public import Kinetic.SteadyProof

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem selected_ae {g : Density} {G : VectorField} (hg : AngularGradient g G) :
    selected g =ᵐ[volume] G := by
  have hp (i : Fin 3) := moll_tendsto_local (local_component hg i)
  filter_upwards [offAxis_full, ae_all_iff.mpr hp] with z hz h
  ext i
  apply coordinate_limit_real
  apply (h i hz).congr'
  filter_upwards [moll_test z hz] with n hn
  exact hg.2.2 (moll n z) hn.1 hn.2.1 hn.2.2 i

theorem jointly_measurable_gradient : JointGradient := by
  intro γ _ _ T _ f h
  obtain ⟨G, hg, he⟩ := h.2.2.2
  have eq : ∀ᵐ t ∂volume.restrict (Ioc 0 T), G t =ᵐ[volume] selectedPath f t := by
    filter_upwards [hg] with t ht
    exact (selected_ae ht).symm
  have meas : Measurable (Function.uncurry (naturalL γ (selectedPath f))) := by
    have hm := selected_measurable h.1.2.1
    exact (show Measurable (fun p : ℝ × Pair => -(‖p.2.2‖ ^ γ)) by fun_prop).smul hm
  refine ⟨selectedPath f, ?_, meas, continuityL_congr he meas ?_⟩
  · filter_upwards [hg, eq] with t h₁ h₂
    exact gradient_congr h₁ h₂
  · filter_upwards [eq] with t ht
    filter_upwards [ht] with z hz
    simp only [naturalL, hz]

theorem thmMain_of_chain_rules (bchain : thmChain) (lchain : thmLandauU) : thmMain :=
  entropy_balance_of_chain_rules bchain lchain jointly_measurable_gradient
theorem corSteady_of_thmEqui (h : thmEqui) : corSteady :=
  stationary_of_trend h jointly_measurable_gradient

end Kinetic
end
