module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedTurn
public import Kinetic.HardPrintedIdentity
public import Kinetic.KeptGainAll
public import Kinetic.KacFreeHard

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac

/-! Propositions 13.2, 13.5 and 13.7 and Lemmas 13.4 and 13.6, as printed. `one_rotation`, `large_values` and
`small_production` have no hypothesis. The other two are given below with the published theorems that they use:
the superposition theorem of Ambrosio and Trevisan, the uniqueness of the conservative solution, and for the rate
the theorem of Lu and Mouhot in the weighted norm. -/

/-- Lemma 13.1(ii), the equality in the H-theorem for the conservative solution. -/
theorem entropy_identity (sp : Superposition) (hU : UniqueKept) : EntropyKept := entropy_kept sp hU Hard.Gain.moments_kept

/-- Proposition 13.5, exponential decay of the entropy. -/
theorem exponential_entropy (sp : Superposition) (hU : UniqueKept) (hR : RateKept) : ExponentialDecay :=
  exponential_decay (entropy_identity sp hU) hR

/-- The second sentence of Proposition 13.7: the time in Theorem 1.7(b) depends on the initial state only through
bounds for its energy and its entropy. -/
def OneTimeParticles : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b, InClass b → angularMoment b 0 < ⊤ → ∀ ε > (0:ℝ), ∀ E H : ℝ, ∃ T ≥ (0:ℝ),
    ∀ f₀, BoundedData E H f₀ → FixedRelaxation (fun _ => power γ b) f₀ T ε

/-- Proposition 13.7, one time for all initial states, for the solutions and for the particles. -/
theorem one_time_all (sp : Superposition) (hU : UniqueKept) : OneTime ∧ OneTimeParticles := by
  refine ⟨one_time (entropy_identity sp hU) Hard.Gain.moments_kept,fun γ hγ hγ₁ b hb hfin ε hε E H => ?_⟩
  exact (Free.relaxation_result sp hU Hard.Gain.moments_kept γ b (hard_of hγ.le hγ₁ hb hfin)).2 hγ E H ε hε

end Kinetic.Printed
end
