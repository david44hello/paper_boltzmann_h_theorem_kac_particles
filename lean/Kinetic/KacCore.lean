module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacWeak
public import Kinetic.KacSuperTests
public import Kinetic.KacMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-- The initial states of a sequence of particle systems converge as in the theorems. -/
structure Starts (f₀ : Density) {n : ℕ → ℕ} (A : ∀ k, Law (n k + 2)) : Prop where
  state : ProbState f₀
  sym : ∀ k, SymmetricProb (A k)
  fin : ∀ k, FiniteN (A k)
  law : ∀ Φ, LawTest Φ → Tendsto (fun k => microscopic (A k) Φ) atTop (𝓝 (Φ (densityLaw f₀)))
  heat : Tendsto (fun k => energyN (A k)) atTop (𝓝 (energy f₀))
  ent : Tendsto (fun k => entropyN (A k)) atTop (𝓝 (entropy f₀))

/-- A system with a cut-off, or the limit of such systems without one. -/
def Moves (R : ℝ≥0∞ → Kernel) (r : ℝ≥0∞) {N : ℕ} (P : ℝ → Law N) : Prop :=
  if r = ⊤ then ApproxEvolution R P else MasterAt (R r) P

/-- The conclusion of the limit theorem for one sequence of particle systems. -/
def SequenceLimit (S : SolClass) (D : Dissipation) {n : ℕ → ℕ} (B : ℕ → Kernel)
    (P : ∀ k, ℝ → Law (n k + 2)) (p : ℕ → ℕ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (f : Ω → Path),
    IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, S (f ω)) ∧
    Measurable (fun q : Ω × ℝ × Vel => f q.1 q.2.1 q.2.2) ∧
    (∀ t ≥ 0, (∀ᵐ ω ∂μ, EntropyFinite (f ω t)) ∧
      AEMeasurable (fun ω => D (f ω t)) μ ∧ Integrable (fun ω => entropy (f ω t)) μ ∧ ∀ Φ, LawTest Φ →
      Integrable (fun ω => Φ (densityLaw (f ω t))) μ ∧
      Tendsto (fun k => microscopic (P (p k) t) Φ) atTop (𝓝 (stochasticTest μ (fun ω => f ω t) Φ))) ∧
    TendstoUniformlyOn (fun k t => entropyN (P (p k) t)) (fun t => ∫ ω, entropy (f ω t) ∂μ) atTop (Ici 0) ∧
    AEMeasurable (fun t => ∫⁻ ω, D (f ω t) ∂μ) (volume.restrict (Ici 0)) ∧
    (∀ k, AEMeasurable (fun t => productionN (B (p k)) (P (p k) t)) (volume.restrict (Ici 0))) ∧
    (∫⁻ t in Ici (0 : ℝ), ∫⁻ ω, D (f ω t) ∂μ) < ⊤ ∧
    (∀ k, (∫⁻ t in Ici (0 : ℝ), productionN (B (p k)) (P (p k) t)) < ⊤) ∧
    Tendsto (fun k => ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal |(productionN (B (p k)) (P (p k) t)).toReal - (∫⁻ ω, D (f ω t) ∂μ).toReal|) atTop (𝓝 0)

/-- Theorem 1.4 for a sequence of systems whose number, cut-off and initial states vary freely. -/
def SequenceTheorem (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) : Prop :=
  ∀ (n : ℕ → ℕ) (r : ℕ → ℝ≥0∞) (P : ∀ k, ℝ → Law (n k + 2)), Tendsto n atTop atTop → (∀ k, 0 < r k) →
    Tendsto r atTop (𝓝 ⊤) → Starts f₀ (fun k => P k 0) → (∀ k, Moves (cutoff γ b) (r k) (P k)) →
    (∀ k, ∀ t ≥ 0, FiniteN (P k t)) ∧
    ∃ p : ℕ → ℕ, StrictMono p ∧ SequenceLimit (globalB (power γ b) f₀) (productionB (power γ b))
      (fun k => cutoff γ b (r k)) P p

/-- What the assembly uses about one sequence of systems and its limit equation. -/
structure Motor (γ : ℝ) (K : Dynamics) (g : Density)
    {n : ℕ → ℕ} (B : ℕ → Kernel) (P : ∀ k, ℝ → Law (n k + 2)) : Prop where
  many : Tendsto n atTop atTop
  bmeas : ∀ k, Measurable (Function.uncurry (B k))
  herd : ∀ k, Herd (B k) g (P k)
  modulus : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
    ∃ L, 0 ≤ L ∧ ∀ k s t, 0 ≤ s → s ≤ t →
      |(∫ V, P k t V * cyl ψ φ (cloud V)) - ∫ V, P k s V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt (t-s)
  lower : ∀ (p : ℕ → ℕ), StrictMono p → ∀ t ≥ 0, ∀ R : ProbabilityMeasure Cloud,
    Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 R) →
    (∫⁻ μ, prodD γ K (dens μ) ∂(R : Measure Cloud)) ≤ liminf (fun k => productionN (B (p k)) (P (p k) t)) atTop
  equation : ∀ (p : ℕ → ℕ), StrictMono p → ∀ Q : ℝ → ProbabilityMeasure Cloud,
    (∀ t ≥ 0, Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 (Q t))) →
    ∀ E : ℝ, (∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E) →
      (∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, prodD γ K (dens μ) ∂(Q t : Measure Cloud)) < ⊤) →
      ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
      ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairing γ K (φ i) (dens μ)) ∂(Q τ : Measure Cloud)
  dmeas : Measurable (fun μ : Cloud => prodD γ K (dens μ))

end Kinetic.Kac
end
