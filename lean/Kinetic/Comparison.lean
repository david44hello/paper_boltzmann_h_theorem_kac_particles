module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Consequences
public import Kinetic.Hard
public import Kinetic.UniquenessStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev Axis3 := Fin 3

def MomentBound (f : Path) (T q R : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, (∫⁻ v, ENNReal.ofReal (f t v * (1+‖v‖)^q)) ≤ ENNReal.ofReal R

def Growing (γ κ Q T : ℝ) (K : Dynamics) (M : Density) (R : ℝ) (g : Path) : Prop :=
  ∃ ρ p A, StrongEq γ K T g ρ p A ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ v, ‖p t v‖ + ‖A t v‖ ≤ R * (1 + ‖v‖)^κ) ∧
    (∀ v, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      |deriv (fun s => ρ s v) t| ≤ R * (1 + ‖v‖)^κ) ∧
    match K with
    | .boltzmann b => Measurable b ∧ (∀ θ, 0 ≤ b θ) ∧ angularMoment b 2 < ⊤ ∧
        ExactMaxwellian M ∧ Profile g ρ M T ∧ (∀ t ∈ Icc 0 T, ∀ v, |ρ t v| ≤ R)
    | .landau => Profile g ρ (fun _ => 1) T ∧ MomentBound g T Q R ∧
        ∀ t ∈ Icc 0 T, ∀ v, g t v ≤ R

def GrowingComparison (γ κ : ℝ) : Prop :=
  ∃ Q ≥ (0 : ℝ), ∀ K M R, ∃ C ≥ (0 : ℝ), ∀ T > 0, ∀ f g,
    Sol γ K f T → InequalityH f (prodD γ K) T → MomentBound f T Q R →
    Growing γ κ Q T K M R g → Controls C T f g

theorem comparison_from_integral {γ T C : ℝ} {K : Dynamics} {f g : Path}
    (ht : 0 < T) (hc : 0 ≤ C) (hf : Sol γ K f T)
    (hg : ∀ t ∈ Icc 0 T, Measurable (g t) ∧ ∀ v, 0 < g t v)
    (hr : ∀ t ∈ Icc 0 T, rel (f t) (g t) < ⊤)
    (hi : IntervalIntegrable (fun t => (rel (f t) (g t)).toReal) volume 0 T)
    (ineq : ∀ t ∈ Icc 0 T, (rel (f t) (g t)).toReal ≤ (rel (f 0) (g 0)).toReal +
      C * ∫ s in (0:ℝ)..t, (rel (f s) (g s)).toReal) :
    Controls C T f g ∧ (f 0 =ᵐ[volume] g 0 → ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t) := by
  have energyBound : EnergyBound f T := by cases K <;> exact hf.1
  have regular : ∀ t ∈ Icc 0 T, Measurable (f t) ∧ ∀ v, 0 ≤ f t v := fun t h =>
    ⟨(energyBound.2.2.1 t h).1, (energyBound.2.2.1 t h).2.1⟩
  obtain ⟨bound, eq⟩ := smooth_comparison ht.le hc regular hg
    (fun t => (rel (f t) (g t)).toReal) (fun t h => ⟨rfl, hr t h⟩) hi ineq
  exact ⟨fun t h => ⟨hr t h, bound t h⟩, eq⟩
end Kinetic
end
