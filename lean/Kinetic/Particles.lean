module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev State (N : ℕ) := Fin N → Vel
abbrev Law (N : ℕ) := State N → ℝ
abbrev Ensemble := ∀ N : ℕ, ℝ → Law N
abbrev Rates := ℕ → Kernel

def ProbState (f : Density) : Prop := Admissible f ∧ mass f = 1 ∧ EntropyFinite f

def tensor (f : Density) (N : ℕ) : Law N := fun V => ∏ i, f (V i)

def empirical {N : ℕ} (V : State N) : Distribution :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (V i)

def LawTest (Φ : Distribution → ℝ) : Prop :=
  (∃ C, ∀ m, |Φ m| ≤ C) ∧
  ∀ μ ν, (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν → Narrow μ ν →
    Tendsto (fun n => Φ (μ n)) atTop (𝓝 (Φ ν))

def microscopic {N : ℕ} (P : Law N) (Φ : Distribution → ℝ) : ℝ :=
  ∫ V : State N, P V * Φ (empirical V)

def stochasticTest {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Density) (Φ : Distribution → ℝ) : ℝ :=
  ∫ ω, Φ (densityLaw (p ω)) ∂μ

def entropyN {N : ℕ} (P : Law N) : ℝ :=
  (∫ V, P V * Real.log (P V)) / N

def relativeN {N : ℕ} (P : Law N) (g : Density) : ℝ≥0∞ :=
  (∫⁻ V, relativePoint (P V) (tensor g N V)) / N

def jumpState {N : ℕ} (i j : Fin N) (V : State N) (σ : Direction) : State N :=
  let c := (1/2 : ℝ) • (V i + V j)
  let d := (‖V i - V j‖ / 2) • σ.val
  Function.update (Function.update V i (c+d)) j (c-d)

def generator {N : ℕ} (B : Kernel) (P : Law N) (V : State N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, if i < j then
    ∫ σ, B (V i - V j) σ * (P (jumpState i j V σ) - P V) ∂sphereLaw
    else 0) / ((N : ℝ) - 1)

def productionN {N : ℕ} (B : Kernel) (P : Law N) : ℝ≥0∞ :=
  if h : 2 ≤ N then
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    (∫⁻ V : State N, ∫⁻ σ, diss (B (V i - V j) σ) (P (jumpState i j V σ)) (P V)
      ∂sphereLaw) / 4
  else 0

def SymmetricProb {N : ℕ} (P : Law N) : Prop :=
  Measurable P ∧ (∀ V, 0 ≤ P V) ∧ Integrable P ∧ (∫ V, P V) = 1 ∧
  ∀ σ : Equiv.Perm (Fin N), ∀ᵐ V, P (V ∘ σ) = P V

def energyN {N : ℕ} (P : Law N) : ℝ :=
  (∫ V, (∑ i, ‖V i‖^2) * P V) / N

def Initial (f₀ : Density) (P : Ensemble) : Prop :=
  ProbState f₀ ∧
  (∀ N ≥ 2, SymmetricProb (P N 0) ∧
    Integrable (fun V => (∑ i, ‖V i‖^2) * P N 0 V) ∧
    Integrable (fun V => P N 0 V * Real.log (P N 0 V))) ∧
  (∀ Φ, LawTest Φ → Tendsto (fun N => microscopic (P N 0) Φ) atTop
    (𝓝 (Φ (densityLaw f₀)))) ∧
  Tendsto (fun N => energyN (P N 0)) atTop (𝓝 (energy f₀)) ∧
  Tendsto (fun N => entropyN (P N 0)) atTop (𝓝 (entropy f₀))

def MasterAt {N : ℕ} (B : Kernel) (P : ℝ → Law N) : Prop :=
  Measurable (Function.uncurry P) ∧
  ∀ t ≥ 0, SymmetricProb (P t) ∧
    (∀ᵐ V : State N, ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ i j : Fin N, i < j →
      Integrable (fun σ => B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)) sphereLaw) ∧
    ∀ᵐ V : State N, IntegrableOn (fun s => generator B (P s) V) (Ioc 0 t) ∧
      P t V - P 0 V = ∫ s in Ioc 0 t, generator B (P s) V

def Master (R : Rates) (P : Ensemble) : Prop :=
  ∀ N ≥ 2, MasterAt (R N) (P N)

def FiniteN {N : ℕ} (P : Law N) : Prop :=
  Integrable (fun V => (∑ i, ‖V i‖^2) * P V) ∧
  Integrable (fun V => P V * Real.log (P V))

def ApproxEvolution {N : ℕ} (R : ℝ≥0∞ → Kernel) (P : ℝ → Law N) : Prop :=
  (∀ t ≥ 0, SymmetricProb (P t)) ∧
  ∃ U : ℝ → ℝ → Law N,
    (∀ r > 0, U r 0 =ᵐ[volume] P 0 ∧ MasterAt (R (ENNReal.ofReal r)) (U r)) ∧
    ∀ t ≥ 0, Tendsto (fun r => ∫ V, |U r t V - P t V|) atTop (𝓝 0)

def Evolution (R : ℝ≥0∞ → Kernel) (n : ℕ → ℝ≥0∞) (P : Ensemble) : Prop :=
  ∀ N ≥ 2, if n N = ⊤ then ApproxEvolution R (P N) else MasterAt (R (n N)) (P N)

def Levels (n : ℕ → ℝ≥0∞) : Prop :=
  (∀ N ≥ 2, 0 < n N) ∧ Tendsto n atTop (𝓝 ⊤)

def cutoff (γ : ℝ) (b : ℝ → ℝ) (r : ℝ≥0∞) : Kernel :=
  if r = ⊤ then power γ b else
    fun k σ => min (‖k‖ ^ γ) r.toReal * min (max 0 (b (angle k σ))) r.toReal

def hardCut (γ : ℝ) (b : ℝ → ℝ) (r : ℝ≥0∞) : Kernel :=
  if r = ⊤ then power γ b else
    fun k σ => ‖k‖ ^ γ * min (max 0 (b (angle k σ))) r.toReal

def marginal {N : ℕ} (j : ℕ) (P : Law N) : Measure (State j) :=
  if h : j ≤ N then
    Measure.map (fun V : State N => fun i : Fin j => V (Fin.castLE h i))
      (volume.withDensity (fun V => ENNReal.ofReal (P V))) else 0

def marginalDist {N : ℕ} (j : ℕ) (P : Law N) (g : Density) : ℝ :=
  ∫ W : State j, |((marginal j P).rnDeriv volume W).toReal - tensor g j W|

end Kinetic
end
