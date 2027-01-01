module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Comparison
public import Kinetic.Forces

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def OrderAtOrigin (b : ℝ → ℝ) (ν : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ θ ∈ Ioo 0 Real.pi,
    c * θ ^ (-2 - ν) ≤ b θ ∧ b θ ≤ C * θ ^ (-2 - ν)

def Trapped (f : Density) : Prop :=
  ∃ M, ExactMaxwellian M ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ v, c * M v ≤ f v ∧ f v ≤ C * M v

def LocalHolder (g : Density) : Prop :=
  ContDiff ℝ 2 g ∧ ∃ α > (0:ℝ), ∃ N : ℕ, ∃ C > (0:ℝ),
    ∀ R ≥ (1:ℝ), ∀ v w : Vel, ‖v‖ ≤ R → ‖w‖ ≤ R →
      ‖iteratedFDeriv ℝ 2 g v - iteratedFDeriv ℝ 2 g w‖ ≤
        C * R^N * ‖v-w‖ ^ α

def BoundedJet (ρ : Density) : Prop :=
  ∃ p A, WeakJet ρ p A ∧ ∃ C : ℝ, ∀ᵐ v, |ρ v| + ‖p v‖ + ‖A v‖ ≤ C

abbrev ComplexVel := EuclideanSpace ℂ (Fin 3)

def HolomorphicStrip (ρ : Density) : Prop :=
  ∃ r > (0:ℝ), ∃ F : ComplexVel → ℂ,
    let U := {z : ComplexVel | ‖(WithLp.toLp 2 (fun i => (z i).im) : Vel)‖ < r}
    DifferentiableOn ℂ F U ∧ (∃ C : ℝ, ∀ z ∈ U, ‖F z‖ ≤ C) ∧
    ∀ v : Vel, F (WithLp.toLp 2 (fun i => (v i : ℂ))) = (ρ v : ℂ)

def ShortInitial (γ : ℝ) (b : ℝ → ℝ) (f : Density) : Prop :=
  ∃ M ρ, ExactMaxwellian M ∧ (∀ᵐ v, f v = M v * Real.exp (ρ v)) ∧
    ((-3 < γ ∧ angularMoment b 0 < ⊤ ∧ BoundedJet ρ) ∨
      (-4 < γ ∧ HolomorphicStrip ρ ∧
        ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ κ ≤ |γ| ∧ angularMoment b κ < ⊤))

def ChaosAt (S : SolClass) (P : Ensemble) (T : ℝ≥0∞) : Prop :=
  (∃ f, S f) ∧ ∀ f, S f → Chaos P f T

def XuData (γ ν q : ℝ) : Prop :=
  -1 < γ ∧ γ < 0 ∧ 0 < ν ∧ ν < 1 ∧ 0 < γ + ν ∧ 2 ≤ q ∧ γ^2 / (γ + ν) < q

def CasesB : Prop :=
  ∀ γ b g, Soft γ b g → ∀ n P, Levels n → Initial g P →
    Evolution (cutoff γ b) n P →
    let S := globalB (power γ b) g
    (∀ ν q, XuData γ ν q → OrderAtOrigin b ν → HighMoment q g → ChaosAt S P ⊤) ∧
    (ShortInitial γ b g → ∃ T : ℝ, 0 < T ∧ ChaosAt S P (ENNReal.ofReal T))

def CasesL : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ g n b P, Initial g P → Truncation n →
  grazes b → (∀ N, ∃ C, ∀ θ, b N θ ≤ C) →
  Master (fun N k σ => min (‖k‖ ^ γ) (n N) * b N (angle k σ)) P →
    (-1 < γ ∨ (-3 ≤ γ ∧ γ ≤ -2 ∧ (∀ v, 0 < g v) ∧ Trapped g ∧ LocalHolder (fun v => Real.log (g v)))) →
      ChaosAt (globalL γ g) P ⊤

theorem force_range (s : ℝ) (hs : 2 * Real.sqrt 5 - 1 < s) (hu : s < 5) :
    XuData ((s-5)/(s-1)) (2/(s-1)) 2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := xu_energy hs hu
  exact ⟨h₁,h₂,h₃,h₄,h₅,le_rfl,h₆⟩

theorem landau_energy_order {γ : ℝ} (hs : -1 < γ) (hu : γ < 0) :
    γ^2 / (2 + γ) < 1 := by
  rw [div_lt_iff₀ (by linarith : 0 < 2 + γ)]
  nlinarith

theorem exists_path_of_limit {S D R P} (h : NoLoss S D R P) : ∃ f, S f := by
  obtain ⟨p, _, Ω, m, μ, f, hμ, hf, _⟩ := h id tendsto_id
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨ω, hω⟩ := hf.exists
  exact ⟨f ω, hω⟩

theorem chaos_of_unique {S D R P T} (h : NoLoss S D R P) (hp : Propagates S P)
    (ht : 0 < T) (hu : UniqueThrough S T) : ChaosAt S P T :=
  ⟨exists_path_of_limit h, hp T ht hu⟩
end Kinetic
end
