module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Limits

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def Hard (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ Angular b ∧ 0 < angularMoment b 2 ∧ angularMoment b 0 < ⊤

def HasGaussianFloor (g : Density) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᵐ v : Vel, c * Real.exp (-C*‖v‖^2) ≤ g v

def PositiveContinuous (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 Real.pi) ∧ ∀ θ ∈ Icc 0 Real.pi, 0 < b θ

def StrongRelative (P : Ensemble) (f : Path) (t₀ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ t ≥ t₀,
    relativeN (P N t) (f t) ≤ ENNReal.ofReal ε

def HardChaos : Prop :=
  ∀ γ b, Hard γ b → ∀ f₀ P, Initial f₀ P → Master (fun _ => power γ b) P →
  ∀ f, conservative (power γ b) f₀ f →
    Chaos P f ⊤ ∧ ProductionLimit P (fun _ => power γ b) id (productionB (power γ b) ∘ f) ∧
    (PositiveContinuous b → (∀ t₀ > 0, StrongRelative P f t₀) ∧
      (HasGaussianFloor f₀ → StrongRelative P f 0))

def BoundedData (E H : ℝ) (f : Density) : Prop :=
  ProbState f ∧ energy f ≤ E ∧ entropy f ≤ H

def HardRelaxation : Prop :=
  ∀ γ b, Hard γ b →
    (∀ f₀, ProbState f₀ → ∀ ε > 0, ∃ T ≥ 0, FixedRelaxation (fun _ => power γ b) f₀ T ε) ∧
    (0 < γ → ∀ E H, ∀ ε > 0, ∃ T ≥ 0, ∀ f₀, BoundedData E H f₀ →
      FixedRelaxation (fun _ => power γ b) f₀ T ε)

def TwoSided (b : ℝ → ℝ) : Prop :=
  Measurable b ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ θ ∈ Ioo 0 Real.pi, c ≤ b θ ∧ b θ ≤ C

def ExponentialRelaxation : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b, TwoSided b → ∀ E H,
  ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∀ f₀, BoundedData E H f₀ →
    (∀ P, Initial f₀ P → Master (fun _ => power γ b) P →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ N, 0 ≤ δ N) ∧ ∀ N ≥ 2, ∀ t ≥ 0,
        relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal (C * Real.exp (-c*t) + δ N)) ∧
    ∀ ε > 0, FixedRelaxation (fun _ => power γ b) f₀
      (K * (1 + max 0 (Real.log (1/ε)))) ε

def WeakSingularity (b : ℝ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ κ < 2 ∧ angularMoment b κ < ⊤

def HeydeckerKernel (b : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ioo (-1:ℝ) 1) (fun x => b (Real.arccos x) * Real.sin (Real.arccos x)) ∧
  ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ∃ c > (0:ℝ),
    Tendsto (fun θ : ℝ => b θ * θ ^ (2 + ν)) (𝓝[>] 0) (𝓝 c)

def HighMoment (q : ℝ) (g : Density) : Prop := Integrable (fun v => ‖v‖ ^ q * g v)

def NoncutoffLimit : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ b, Angular b → 0 < angularMoment b 2 →
    WeakSingularity b →
    (∀ f₀, ProbState f₀ → Relaxes (hardCut γ b) f₀) ∧
    (0 < γ → ∀ E H, ∀ ε > 0, ∃ T ≥ (0:ℝ), ∀ f₀, BoundedData E H f₀ →
      ∀ A : ∀ N, Law N, ∃ N₀ : ℕ, ∃ r₀ : ℝ, ∀ P n, Initial f₀ P →
        (∀ N, P N 0 = A N) → Levels n → Evolution (hardCut γ b) n P →
        ∀ N ≥ N₀, ENNReal.ofReal r₀ ≤ n N → ∀ t ≥ T, Near f₀ P N t ε) ∧
    ∃ q ≥ (2:ℝ), ∀ f₀ n P, Levels n → Initial f₀ P →
      Evolution (hardCut γ b) n P →
      let S := noncutoff γ b f₀
      NoLoss S (productionB (power γ b)) (fun N => hardCut γ b (n N)) P ∧
      Propagates S P ∧
      ((γ = 0 ∨ (0 < γ ∧ HeydeckerKernel b ∧ HighMoment q f₀)) →
        UniqueThrough S ⊤ ∧ ∀ f, S f → Chaos P f ⊤)
end Kinetic
end
