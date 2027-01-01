module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Hard
public import Kinetic.Limits

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-! Published theorems on the equation for hard potentials, stated as propositions. Each theorem that uses
one of them has it as a hypothesis. -/

/-- Uniqueness. X. Lu and C. Mouhot, On measure solutions of the Boltzmann equation, part I: moment production
and stability estimates, J. Differential Equations 252 (2012), Theorem 1.5, parts (b), (c) and (e). -/
def UniqueKept : Prop :=
  ∀ γ b, 0 < γ → Hard γ b → ∀ f₀, ProbState f₀ → ∀ f g, Kept γ b f₀ f → Kept γ b f₀ g →
    ∀ t ≥ 0, f t =ᵐ[volume] g t

/-- The entropy identity. X. Lu, Conservation of energy, entropy identity, and local stability for the spatially
homogeneous Boltzmann equation, J. Statist. Phys. 96 (1999). -/
def EntropyKept : Prop :=
  ∀ γ b, Hard γ b → ∀ f₀, ProbState f₀ → ∀ f, Kept γ b f₀ f →
    ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T

/-- Moment production. X. Lu and C. Mouhot, part I, Theorem 1.3 with Theorem 1.5(c). -/
def MomentsKept : Prop :=
  ∀ γ b, 0 < γ → Hard γ b → ∀ E : ℝ, ∀ q : ℕ, ∀ t₀ > 0, ∃ C : ℝ, ∀ f₀, ProbState f₀ → energy f₀ ≤ E →
    ∀ f, Kept γ b f₀ f → ∀ t ≥ t₀, (∫⁻ v, ENNReal.ofReal (‖v‖^q * f t v)) ≤ ENNReal.ofReal C

end Kinetic.Kac
end
