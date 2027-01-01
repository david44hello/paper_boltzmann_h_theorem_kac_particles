module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Particles

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev SolClass := Path → Prop

def globalB (B : Kernel) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ ∀ T > 0, HSolB B f T

def globalL (γ : ℝ) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ ∀ T > 0, HSolL γ f T

def conservativeWeak (B : Kernel) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ Measurable (Function.uncurry f) ∧
  (∀ t ≥ 0, Admissible (f t) ∧ mass (f t) = 1 ∧
    momentum (f t) = momentum f₀ ∧ energy (f t) = energy f₀) ∧
  (∀ φ : Vel → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
    ContinuousOn (fun t => ∫ v, φ v * f t v) (Ici 0)) ∧
  ∀ T > 0, ContinuityB f (naturalFlux B f) T

def hardIntegrand (B : Kernel) (g : Density) (v : Vel) (p : Vel × Direction) : ℝ :=
  let k := v - p.1
  let c := (1 / 2 : ℝ) • (v + p.1)
  B k p.2 * (pairValue g c (‖k‖ • p.2.val) - g v * g p.1)

def hardQ (B : Kernel) (g : Density) (v : Vel) : ℝ :=
  ∫ p, hardIntegrand B g v p ∂(volume.prod sphereLaw)

def conservative (B : Kernel) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ Measurable (Function.uncurry f) ∧
  (∀ t ≥ 0, Admissible (f t) ∧ mass (f t) = 1 ∧ energy (f t) ≤ energy f₀ ∧
    (∀ᵐ v, Integrable (hardIntegrand B (f t) v) (volume.prod sphereLaw)) ∧
    Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[Ici 0] t) (𝓝 0)) ∧
  ∀ t ≥ 0, ∀ᵐ v, IntegrableOn (fun s => hardQ B (f s) v) (Ioc 0 t) ∧
    f t v - f 0 v = ∫ s in Ioc 0 t, hardQ B (f s) v

def noncutoff (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) : SolClass := fun f =>
  conservativeWeak (power γ b) f₀ f ∧
  (∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) ∧
  (0 < γ → ∀ q : ℕ, ∀ s t, 0 < s → s < t →
    (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^q * f τ v)) < ⊤)

def timeSet (T : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t ≤ T}

def UniqueThrough (S : SolClass) (T : ℝ≥0∞) : Prop :=
  ∀ f, S f → ∀ g, S g → ∀ t ∈ timeSet T, f t =ᵐ[volume] g t

def Chaos (P : Ensemble) (f : Path) (T : ℝ≥0∞) : Prop :=
  (∀ N ≥ 2, ∀ t ∈ timeSet T, FiniteN (P N t)) ∧
  (∀ t ∈ timeSet T, EntropyFinite (f t)) ∧
  (∀ j : ℕ, 0 < j → ∀ N ≥ j, 2 ≤ N → ∀ t ∈ timeSet T,
    marginal j (P N t) ≪ volume ∧ Integrable (fun W =>
      |((marginal j (P N t)).rnDeriv volume W).toReal - tensor (f t) j W|)) ∧
  ∀ j : ℕ, 0 < j → TendstoUniformlyOn
    (fun N t => |entropyN (P N t) - entropy (f t)| + marginalDist j (P N t) (f t))
    (fun _ => 0) atTop (timeSet T)

def Propagates (S : SolClass) (P : Ensemble) : Prop :=
  ∀ T : ℝ≥0∞, 0 < T → UniqueThrough S T → ∀ f, S f → Chaos P f T

/-- Real representatives are used only outside the null sets of infinite production. -/
def ProductionLimit (P : Ensemble) (R : Rates) (p : ℕ → ℕ) (d : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable d (volume.restrict (Ici 0)) ∧
  (∀ᶠ n in atTop, AEMeasurable (fun t => productionN (R (p n)) (P (p n) t))
    (volume.restrict (Ici 0))) ∧
  (∫⁻ t in Ici (0 : ℝ), d t) < ⊤ ∧
  (∀ᶠ n in atTop, (∫⁻ t in Ici (0 : ℝ), productionN (R (p n)) (P (p n) t)) < ⊤) ∧
  Tendsto (fun n => ∫⁻ t in Ici (0 : ℝ),
    ENNReal.ofReal |(productionN (R (p n)) (P (p n) t)).toReal - (d t).toReal|)
    atTop (𝓝 0)

def RandomLimit (S : SolClass) (D : Dissipation) (R : Rates) (P : Ensemble)
    (p : ℕ → ℕ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (f : Ω → Path),
    IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, S (f ω)) ∧
    Measurable (fun q : Ω × ℝ × Vel => f q.1 q.2.1 q.2.2) ∧
    (∀ N ≥ 2, ∀ t ≥ 0, FiniteN (P N t)) ∧
    (∀ t ≥ 0, (∀ᵐ ω ∂μ, EntropyFinite (f ω t)) ∧
      AEMeasurable (fun ω => D (f ω t)) μ ∧ Integrable (fun ω => entropy (f ω t)) μ ∧ ∀ Φ, LawTest Φ →
      Integrable (fun ω => Φ (densityLaw (f ω t))) μ ∧
      Tendsto (fun n => microscopic (P (p n) t) Φ) atTop
        (𝓝 (stochasticTest μ (fun ω => f ω t) Φ))) ∧
    TendstoUniformlyOn (fun n t => entropyN (P (p n) t))
      (fun t => ∫ ω, entropy (f ω t) ∂μ) atTop (Ici 0) ∧
    ProductionLimit P R p (fun t => ∫⁻ ω, D (f ω t) ∂μ)

def NoLoss (S : SolClass) (D : Dissipation) (R : Rates) (P : Ensemble) : Prop :=
  ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∃ p : ℕ → ℕ, StrictMono p ∧
    RandomLimit S D R P (N ∘ p)

def Near (f₀ : Density) (P : Ensemble) (N : ℕ) (t ε : ℝ) : Prop :=
  relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal ε ∧
    ∀ j ≤ N, marginalDist j (P N t) (associated f₀) ≤ 2 * Real.sqrt (j * ε)

def Truncation (n : ℕ → ℝ) : Prop := (∀ i ≥ 2, 0 < n i) ∧ Tendsto n atTop atTop

def Soft (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) : Prop :=
  -4 ≤ γ ∧ γ < 0 ∧ Angular b ∧ 0 < angularMoment b 2 ∧ ProbState f₀

/-- The cutoff thresholds may depend on the initial sequence, but the time may not. -/
def Relaxes (R : ℝ≥0∞ → Kernel) (f₀ : Density) : Prop :=
  ∀ ε > 0, ∃ T ≥ (0:ℝ), ∀ A : ∀ N, Law N,
    ∃ N₀ : ℕ, ∃ r₀ : ℝ, ∀ P n, Initial f₀ P → (∀ N, P N 0 = A N) →
      Levels n → Evolution R n P →
        ∀ N ≥ N₀, ENNReal.ofReal r₀ ≤ n N → ∀ t ≥ T, Near f₀ P N t ε

def FixedRelaxation (R : Rates) (f₀ : Density) (T ε : ℝ) : Prop :=
  ∀ P, Initial f₀ P → Master R P →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ T, relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal ε

def SoftLimit : Prop :=
  ∀ γ b f₀, Soft γ b f₀ → ∀ n, Levels n → ∀ P, Initial f₀ P →
    Evolution (cutoff γ b) n P →
    NoLoss (globalB (power γ b) f₀) (productionB (power γ b)) (fun N => cutoff γ b (n N)) P

def SoftChaos : Prop :=
  ∀ γ b f₀, Soft γ b f₀ → ∀ n, Levels n → ∀ P, Initial f₀ P →
    Evolution (cutoff γ b) n P → Propagates (globalB (power γ b) f₀) P

def SoftRelaxation : Prop := ∀ γ b f₀, Soft γ b f₀ → Relaxes (cutoff γ b) f₀

def GrazingParticles : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ f₀, ProbState f₀ →
  ∀ ε > 0, ∃ T ≥ (0 : ℝ), ∀ n, Truncation n → ∀ b, grazes b →
  (∀ N, ∃ C, ∀ θ, b N θ ≤ C) →
  let R : Rates := fun N k σ => min (‖k‖ ^ γ) (n N) * b N (angle k σ)
  ∀ P, Initial f₀ P → Master R P →
    NoLoss (globalL γ f₀) (productionL γ) R P ∧ Propagates (globalL γ f₀) P ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ T, Near f₀ P N t ε
end Kinetic
end
