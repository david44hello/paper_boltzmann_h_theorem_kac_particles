module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Limits
public import Kinetic.WeakBoltzmann

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Printed

/-! The supporting results on the particle system (Lemmas 8.1 and 11.2, Propositions 10.1, 11.1 and 11.3),
stated as in the paper. The proofs are in the files `KacPrintedA`, `KacPrintedB` and `KacPrintedC`. -/

/-- The empirical measures converge in law to a random probability measure with the law `P`: the mean value of each
bounded continuous function of the empirical measure converges. -/
def LawLimit {N : ℕ → ℕ} (Q : ∀ k, Law (N k)) (P : ProbabilityMeasure (ProbabilityMeasure Vel)) : Prop :=
  ∀ Φ, LawTest Φ → Tendsto (fun k => microscopic (Q k) Φ) atTop
    (𝓝 (∫ μ : ProbabilityMeasure Vel, Φ (μ : Measure Vel) ∂(P : Measure (ProbabilityMeasure Vel))))

/-- The density of a probability measure. -/
def density (μ : ProbabilityMeasure Vel) : Density := fun v => ((μ : Measure Vel).rnDeriv volume v).toReal

/-- Lemma 8.1. The entropy per particle and the production per particle of a solution of the master equation with
the kernel that is cut off at `r`, for initial states with a finite energy and entropy. -/
def lemEntropy : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ), -4 ≤ γ → γ < 0 → Angular b → 0 < angularMoment b 2 →
  ∀ N ≥ 2, ∀ r : ℝ≥0∞, 0 < r → r < ⊤ → ∀ F : ℝ → Law N, MasterAt (cutoff γ b r) F → FiniteN (F 0) →
    (∀ t ≥ 0, FiniteN (F t)) ∧ ∀ s t, 0 ≤ s → s < t →
      total (fun τ => productionN (cutoff γ b r) (F τ)) s t < ⊤ ∧
      entropyN (F t) + (total (fun τ => productionN (cutoff γ b r) (F τ)) s t).toReal ≤ entropyN (F s)

/-- Proposition 10.1. Lower semicontinuity of the relative entropy and of the production, where `associated f₀`
is the Maxwellian `M` of the paper. The cut-offs tend to infinity in any way. -/
def propLsc : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density), Soft γ b f₀ →
  ∀ (N : ℕ → ℕ) (n : ℕ → ℝ≥0∞), (∀ k, 2 ≤ N k) → Tendsto N atTop atTop → (∀ k, 0 < n k) → Tendsto n atTop (𝓝 ⊤) →
  ∀ Q : ∀ k, Law (N k), (∀ k, SymmetricProb (Q k)) →
    (∃ C : ℝ, ∀ k, Integrable (fun V => (∑ i, ‖V i‖^2) * Q k V) ∧ energyN (Q k) ≤ C ∧
      relativeN (Q k) (associated f₀) ≤ ENNReal.ofReal C) →
  ∀ P : ProbabilityMeasure (ProbabilityMeasure Vel), LawLimit Q P →
    (∀ᵐ μ : ProbabilityMeasure Vel ∂(P : Measure (ProbabilityMeasure Vel)), (μ : Measure Vel) ≪ volume) ∧
    (∫⁻ μ : ProbabilityMeasure Vel, (∫⁻ v, relativePoint (density μ v) (associated f₀ v))
      ∂(P : Measure (ProbabilityMeasure Vel))) ≤ liminf (fun k => relativeN (Q k) (associated f₀)) atTop ∧
    (∫⁻ μ : ProbabilityMeasure Vel, productionB (power γ b) (density μ) ∂(P : Measure (ProbabilityMeasure Vel))) ≤
      liminf (fun k => productionN (cutoff γ b (n k)) (Q k)) atTop

/-- The setting of Sections 9 to 11: the particles start close to `f₀`, and along a subsequence `N` the laws of
their empirical measures converge to `P t` at each time. -/
structure Setting (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (n : ℕ → ℝ≥0∞) (F : Ensemble) (N : ℕ → ℕ)
    (P : ℝ → ProbabilityMeasure (ProbabilityMeasure Vel)) : Prop where
  soft : Soft γ b f₀
  levels : Levels n
  initial : Initial f₀ F
  evolution : Evolution (cutoff γ b) n F
  sub : StrictMono N
  limit : ∀ t ≥ 0, LawLimit (fun k => F (N k) t) (P t)

open Classical in
/-- The right side of the weak equation for one test function, zero for the measures without a density, with an
infinite energy or with an infinite production. -/
def rightSide (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (μ : ProbabilityMeasure Vel) : ℝ :=
  if (μ : Measure Vel) ≪ volume ∧ (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂(μ : Measure Vel)) < ⊤ ∧
    productionB (power γ b) (density μ) < ⊤ then pairingB γ b φ (density μ) else 0

/-- The mean values of finitely many test functions. -/
def averages {m : ℕ} (φ : Fin m → Density) (μ : ProbabilityMeasure Vel) : Fin m → ℝ := fun l => ∫ v, φ l v ∂(μ : Measure Vel)

/-- The sum of the partial derivatives times the right sides. -/
def rateOf (γ : ℝ) (b : ℝ → ℝ) {m : ℕ} (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (μ : ProbabilityMeasure Vel) : ℝ :=
  ∑ l, fderiv ℝ ψ (averages φ μ) (Pi.single l 1) * rightSide γ b (φ l) μ

/-- Proposition 11.1. The equation for the laws. The integral on the right side converges absolutely. -/
def propCont : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (n : ℕ → ℝ≥0∞) (F : Ensemble) (N : ℕ → ℕ)
    (P : ℝ → ProbabilityMeasure (ProbabilityMeasure Vel)), Setting γ b f₀ n F N P →
  ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ ∞ ψ →
    (∀ i : ℕ, 1 ≤ i → ∃ C, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ C) → (∀ l, IsTest (φ l)) → ∀ s t, 0 ≤ s → s < t →
    (∫⁻ τ in Ioc s t, ∫⁻ μ, ENNReal.ofReal |rateOf γ b ψ φ μ| ∂(P τ : Measure (ProbabilityMeasure Vel))) < ⊤ ∧
    (∫ μ, ψ (averages φ μ) ∂(P t : Measure (ProbabilityMeasure Vel))) -
      (∫ μ, ψ (averages φ μ) ∂(P s : Measure (ProbabilityMeasure Vel))) =
      ∫ τ in Ioc s t, ∫ μ, rateOf γ b ψ φ μ ∂(P τ : Measure (ProbabilityMeasure Vel))

/-- Lemma 11.2. A curve of densities on a set of times of full measure has an extension that is an H-solution. -/
def lemGood : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ), -4 ≤ γ → γ < 0 → Angular b → 0 < angularMoment b 2 →
  ∀ G : Set ℝ, G ⊆ Ici 0 → volume (Ici 0 \ G) = 0 → 0 ∈ G →
  ∀ f : ℝ → Density, (∀ t ∈ G, ProbState (f t)) →
    (∀ T > 0, (∫⁻ t in Ioc 0 T, (productionB (power γ b) (f t) + ENNReal.ofReal (energy (f t)))) < ⊤) →
    (∀ s ∈ G, ∀ t ∈ G, s < t → ∀ φ, IsTest φ →
      (∫ v, φ v * (f t v - f s v)) = ∫ τ in Ioc s t, pairingB γ b φ (f τ)) →
  ∃ g : Path, (∀ t ∈ G, g t =ᵐ[volume] f t) ∧ ∀ T > 0, HSolB (power γ b) g T

/-- Proposition 11.3. A random continuous curve of probability measures whose law at each time is `P t`, and which is
almost surely an H-solution with the initial state `f₀`. -/
def propSuper : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (n : ℕ → ℝ≥0∞) (F : Ensemble) (N : ℕ → ℕ)
    (P : ℝ → ProbabilityMeasure (ProbabilityMeasure Vel)), Setting γ b f₀ n F N P →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Θ : Measure Ω) (X : Ω → C(ℝ≥0, ProbabilityMeasure Vel)),
    IsProbabilityMeasure Θ ∧ (∀ t, Measurable fun x => X x t) ∧
    (∀ t : ℝ≥0, Θ.map (fun x => X x t) = (P t : Measure (ProbabilityMeasure Vel))) ∧
    ∀ᵐ x ∂Θ, ∃ f : Path, globalB (power γ b) f₀ f ∧ ∀ t : ℝ≥0, (X x t : Measure Vel) = densityLaw (f t)

end Kinetic.Printed
end
