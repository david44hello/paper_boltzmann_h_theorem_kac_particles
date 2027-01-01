module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationDissipation
public import Kinetic.RotationMotion
public import Kinetic.RotationAction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-- One rotation, hard potentials. The convolution increases the production and the action at most by a constant
that does not depend on the width, and for each width the production is small for small angles. -/
def Turns (γ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ K : ℝ, 0 ≤ K ∧ (∀ w : Vel → ℝ, PowerWeight (-γ) B w → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ F : Pair → ℝ, Integrable F → Measurable F → (∀ z, 0 ≤ F z) → evenPair F → ∀ R : Vel ≃ₗᵢ[ℝ] Vel,
        rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal K * rotD R w F ∧
        ∀ U : Pair → ℝ, Measurable U → rotA R w F U < ⊤ →
          rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤ ENNReal.ofReal K * rotA R w F U) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L : ℝ, 0 ≤ L ∧ ∀ w : Vel → ℝ, PowerWeight (-γ) B w →
      ∀ F : Pair → ℝ, Integrable F → Measurable F → (∀ z, 0 ≤ F z) → evenPair F →
        ∀ (R : Vel ≃ₗᵢ[ℝ] Vel) (ψ : ℝ), 0 ≤ ψ → (∀ k, ‖k - R k‖ ≤ ψ * ‖k‖) →
          rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal (L * ψ^2) *
            ∫⁻ z : Pair, ENNReal.ofReal ((1 + ‖z.2‖ ^ (2+γ)) * F z)

end Kinetic.NoCut
end
