module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSuper

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Super

/-! The superposition principle on sequences: the notions that the two halves of the proof share. -/

/-- The first coordinates of a sequence. -/
def first (m : ℕ) (x : ℕ → ℝ) : Fin m → ℝ := fun i => x i

/-- A weakly continuous solution of the continuity equation, the hypotheses of the principle. -/
structure Stream (T : ℝ) (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ) : Prop where
  pos : 0 < T
  cont : ContinuousOn ν (Icc 0 T)
  meas : Measurable (Function.uncurry c)
  fin : ∀ l, (∫⁻ t in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c t x l| ∂(ν t : Measure (ℕ → ℝ))) < ⊤
  eq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → (∃ C, ∀ y, |ψ y| ≤ C ∧ ‖fderiv ℝ ψ y‖ ≤ C) →
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      (∫ x, ψ (fun i => x i) ∂(ν t : Measure (ℕ → ℝ))) - (∫ x, ψ (fun i => x i) ∂(ν s : Measure (ℕ → ℝ))) =
        ∫ τ in Ioc s t, ∫ x, fderiv ℝ ψ (fun i => x i) (fun i => c τ x i) ∂(ν τ : Measure (ℕ → ℝ))

/-- Random absolutely continuous curves in finitely many dimensions that nearly have the given laws, and whose
velocities are nearly those of the field, measured against finitely many continuous functions. -/
structure Nearly (T : ℝ) (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ) (m : ℕ) {k : ℕ}
    (g : Fin k → ℝ × (Fin m → ℝ) → ℝ) (η : ℝ) {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    (X V : Ω → ℝ → Fin m → ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  xmeas : Measurable (Function.uncurry X)
  vmeas : Measurable (Function.uncurry V)
  path : ∀ ω i, IntegrableOn (fun τ => V ω τ i) (Ioc 0 T) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → X ω t i - X ω s i = ∫ τ in Ioc s t, V ω τ i
  law : ∀ t ∈ Icc 0 T, ∀ φ : (Fin m → ℝ) → ℝ, (∀ y, |φ y| ≤ 1) → LipschitzWith 1 φ →
    |(∫ ω, φ (X ω t) ∂ρ) - ∫ x, φ (first m x) ∂(ν t : Measure (ℕ → ℝ))| ≤ η
  speed : ∀ i s t, 0 ≤ s → s ≤ t → t ≤ T → (∫⁻ ω, (∫⁻ τ in Ioc s t, ENNReal.ofReal |V ω τ i|) ∂ρ) ≤
    (∫⁻ τ in Ioc s t, ∫⁻ x, ENNReal.ofReal |c τ x i| ∂(ν τ : Measure (ℕ → ℝ))) + ENNReal.ofReal η
  near : ∀ i j, (∫⁻ ω, (∫⁻ τ in Ioc 0 T, ENNReal.ofReal |V ω τ i - g j (τ, X ω τ)|) ∂ρ) ≤
    (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x i - g j (τ, first m x)| ∂(ν τ : Measure (ℕ → ℝ))) + ENNReal.ofReal η

/-- First half: such curves exist for all bounded and uniformly continuous functions and each error. -/
def Approximable : Prop :=
  ∀ T ν c, Stream T ν c → ∀ (m k : ℕ) (g : Fin k → ℝ × (Fin m → ℝ) → ℝ), (∀ j, UniformContinuous (g j) ∧ ∃ C, ∀ z, |g j z| ≤ C) →
    ∀ η > (0:ℝ), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X V : Ω → ℝ → Fin m → ℝ), Nearly T ν c m g η ρ X V

/-- Second half: the limit of such curves. -/
def Limiting : Prop := Approximable → Kac.Superposition

end Kinetic.Super
end
