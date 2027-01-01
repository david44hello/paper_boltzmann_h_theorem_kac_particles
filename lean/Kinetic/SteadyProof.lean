module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ConstantL
public import Kinetic.ConstantB
public import Kinetic.Temperature
public import Kinetic.GaussianSpace
public import Kinetic.WeightedGaussian
public import Kinetic.WeightedL1
public import Kinetic.Stationary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem steady_of_global {g : Density} {K : Dynamics} {γ : ℝ}
    (ha : Admissible g) (he : Equilibrates γ K) (h : Global γ K (fun _ => g)) :
    g =ᵐ[volume] 0 ∨ IsMaxwellian g := by
  rcases mass_pos_or_zero ha with hm | h₀
  · obtain ⟨m, hp, u, θ, hθ, eq⟩ := associated_maxwell ha hm
    have ham : Admissible (associated g) := by
      rw [eq]
      exact gaussian_weighted (fun _ h => gaussian_space h) m u hp hθ
    have hfg := steady_eq_of_equilibrium he h hm (weighted_integrable ha ham)
    rw [eq] at hfg
    exact Or.inr ⟨m, hp, u, θ, hθ, hfg⟩
  · exact Or.inl h₀

theorem stationary_of_trend (trend : thmEqui) (regular : JointGradient) : corSteady := by
  intro γ hlo hhi K hK T hT g h
  have ha : EnergyBound (fun _ => g) T := by cases K <;> exact h.1
  apply steady_of_global (ha.2.2.1 0 ⟨le_rfl,hT.le⟩) (trend γ hlo hhi K hK)
  cases K with
  | boltzmann b => exact steady_boltzmann_global hT h
  | landau => exact steady_landau_global hT hlo hhi regular h
end Kinetic
end
