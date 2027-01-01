module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSuperTests
public import Kinetic.KacTimesLandau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak Unique

variable {γ : ℝ}

/-- The Landau equation. -/
theorem engine_landau (hl : -4 ≤ γ) (hg : γ < 0) : Engine γ .landau := by
  refine ⟨wide_landau hl hg,repairs_landau hl hg,fun φ hφ E => ?_,fun E => ?_⟩
  · exact warm_lift (F := fun u => pairingL γ φ u) (fun w hw => pairingL_time hφ hw) E
  · exact ⟨fun μ => dualProduction γ (dens μ),dual_meas hg dens_meas,fun μ h hw =>
      (production_dual hg (dens_bound h hw).1).symm⟩

/-- Proposition 11.3 for the Landau equation. -/
theorem random_landau (sp : Superposition) (hl : -4 ≤ γ) (hg : γ < 0)
    {f₀ : Density} (h0 : ProbState f₀)
    {P : ℝ → ProbabilityMeasure Cloud} (hP : ContinuousOn P (Ici 0)) {μ₀ : Cloud}
    (hμ₀ : (μ₀ : Measure Vel) = densityLaw f₀) (hP0 : (P 0 : Measure Cloud) = Measure.dirac μ₀) {E : ℝ}
    (hE : ∀ t ≥ 0, ∀ᵐ μ ∂(P t : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ (μ : Cloud) ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume)
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, productionL γ (dens μ) ∂(P t : Measure Cloud)) < ⊤)
    {χ : ℕ → Density} (hχ : Rich χ)
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P t : Measure Cloud)) -
        (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (χ i) μ) (fun i => pairingL γ (χ i) (dens μ))
          ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume ∧ warmth (X ω t) ≤ ENNReal.ofReal E) ∧
        globalL γ f₀ (fun t => dens (X ω t)) := by
  obtain ⟨Ω,mΩ,ρ,X,h₁,h₂,h₃,h₄⟩ := random_solutions (K := .landau) sp (engine_landau hl hg) h0 hP hμ₀ hP0 hE hac
    hD hχ heq
  refine ⟨Ω,mΩ,ρ,X,h₁,h₂,h₃,?_⟩
  filter_upwards [h₄] with ω h
  refine ⟨h.1,h.2.1,fun T hT => ?_⟩
  obtain ⟨hbd,he,hfin,hev⟩ := h.2.2 T hT
  obtain ⟨M,hM⟩ := hbd.2.2.2
  exact landau_of_evolves hl hg hbd (fun t ht => tame_trivial (hbd.2.2.1 t ht) (hM t ht)) he
    (production_time hg hbd) hfin hev

end Kinetic.Kac
end
