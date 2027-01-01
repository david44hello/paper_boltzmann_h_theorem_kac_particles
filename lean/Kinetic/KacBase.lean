module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.StabilityResult
public import Kinetic.Limits
public import Kinetic.GibbsState
public import Kinetic.PrePost

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

variable {n : ℕ}

/-- Probability measures on the velocities, with the weak topology. -/
abbrev Cloud := ProbabilityMeasure Vel

theorem empirical_prob (V : State (n+2)) : IsProbabilityMeasure (empirical V) := by
  constructor
  unfold empirical
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

/-- The empirical measure of a state. -/
def cloud (V : State (n+2)) : Cloud := ⟨empirical V, empirical_prob V⟩

def avg (φ : Density) (μ : Cloud) : ℝ := ∫ v, φ v ∂(μ : Measure Vel)

/-- The energy of a probability measure. -/
def warmth (μ : Cloud) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂(μ : Measure Vel)

/-- The law of the velocities of all particles. -/
def lawOf {N : ℕ} (P : Law N) : Measure (State N) :=
  volume.withDensity fun V => ENNReal.ofReal (P V)

/-- The first two particles have the center `p.1` and the relative velocity `p.2`. -/
def join (p : Pair) (W : State n) : State (n+2) :=
  Matrix.vecCons (p.1 + (1/2:ℝ) • p.2) (Matrix.vecCons (p.1 - (1/2:ℝ) • p.2) W)

/-- A function of the state before the collision of the first two particles. -/
def before (F : State (n+2) → ℝ) (q : Collision × State n) : ℝ := F (join q.1.1 q.2)
/-- The same function after the collision. -/
def after (F : State (n+2) → ℝ) (q : Collision × State n) : ℝ :=
  F (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)

/-- Collisions of the first two particles together with the other velocities. -/
def fullLaw (n : ℕ) : Measure (Collision × State n) := collisionLaw.prod volume

/-- A bounded rate that a collision and its reverse share. -/
structure Mild (B : Kernel) : Prop where
  meas : Measurable (Function.uncurry B)
  nonneg : ∀ k σ, 0 ≤ B k σ
  bdd : ∃ C, ∀ k σ, B k σ ≤ C
  reverse : ∀ z, rateAt B (reverseCollision z) = rateAt B z

/-- The weak form of the master equation, after the exchange. -/
def WeakMaster (B : Kernel) (P : ℝ → Law (n+2)) : Prop :=
  ∀ Φ : State (n+2) → ℝ, Measurable Φ → (∃ C, ∀ V, |Φ V| ≤ C) →
    (∀ (π : Equiv.Perm (Fin (n+2))) V, Φ (V ∘ π) = Φ V) → ∀ s t, 0 ≤ s → s ≤ t →
    (∫ V, Φ V * (P t V - P s V)) = (((n+2 : ℕ) : ℝ)/4) * ∫ τ in Ioc s t, ∫ q,
      rateAt B q.1 * (before (P τ) q - after (P τ) q) * (after Φ q - before Φ q) ∂fullLaw n

/-- What the limit of many particles uses about one system. -/
structure Herd (B : Kernel) (g : Density) (P : ℝ → Law (n+2)) : Prop where
  meas : Measurable (Function.uncurry P)
  sym : ∀ t, 0 ≤ t → SymmetricProb (P t)
  same : ∀ h : Vel × ℝ → ℝ≥0∞, Measurable h → ∀ t, 0 ≤ t →
    (∫⁻ V, h (∑ i, V i, ∑ i, ‖V i‖^2) ∂lawOf (P t)) = ∫⁻ V, h (∑ i, V i, ∑ i, ‖V i‖^2) ∂lawOf (P 0)
  drop : ∀ s t, 0 ≤ s → s ≤ t →
    relativeN (P t) g + (∫⁻ τ in Ioc s t, productionN B (P τ)) ≤ relativeN (P s) g

/-- Bounds at the time zero that do not depend on the number of the particles. -/
def Level (g : Density) (C : ℝ) (Q : Law (n+2)) : Prop :=
  relativeN Q g ≤ ENNReal.ofReal C ∧
    (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) ≤ ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal C

end Kinetic.Kac
end
