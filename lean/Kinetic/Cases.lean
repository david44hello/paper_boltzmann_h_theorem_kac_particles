module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Comparison
public import Kinetic.Forces

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem force_range (s : ℝ) (hs : 2 * Real.sqrt 5 - 1 < s) (hu : s < 5) :
    XuData ((s-5)/(s-1)) (2/(s-1)) 2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := xu_energy hs hu
  exact ⟨h₁,h₂,h₃,h₄,h₅,le_rfl,h₆⟩

/-- For these forces the exponent `q = 2` is enough, and the moment of this order is the energy. -/
theorem force_of_cases (h : CasesB) : CasesForce := by
  intro s hs hu b g hg ho n P hn hi he
  refine (h _ b g hg).1 _ 2 (force_range s hs hu) ho ?_ n P hn hi he
  have h2 : Integrable fun v => ‖v‖^2 * g v := hg.2.2.2.2.1.2.2.2
  simpa only [HighMoment,Real.rpow_two] using h2

theorem landau_energy_order {γ : ℝ} (hs : -1 < γ) (hu : γ < 0) :
    γ^2 / (2 + γ) < 1 := by
  rw [div_lt_iff₀ (by linarith : 0 < 2 + γ)]
  nlinarith

theorem exists_path_of_limit {S D R P} (h : NoLoss S D R P) : ∃ f, S f := by
  obtain ⟨p, _, Ω, m, μ, f, hμ, hf, _⟩ := h id tendsto_id
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨ω, hω⟩ := hf.exists
  exact ⟨f ω, hω⟩

theorem chaos_of_unique {S D R P T} (h : NoLoss S D R P) (hp : Propagates S P)
    (ht : 0 < T) (hu : UniqueThrough S T) : ChaosAt S P T :=
  ⟨exists_path_of_limit h, hp T ht hu⟩
end Kinetic
end
