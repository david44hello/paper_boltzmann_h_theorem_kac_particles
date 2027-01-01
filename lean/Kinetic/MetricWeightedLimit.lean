module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricWeights

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def Converges (a : ℕ → Collision → ℝ) (A : Collision → ℝ) : Prop :=
  ∀ F : Collision → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
    Tendsto (fun n => ∫ z, F z * a n z ∂collisionLaw) atTop (𝓝 (∫ z, F z * A z ∂collisionLaw))

variable {γ E : ℝ} {b : ℝ → ℝ} {φ u : Density} {x : ℕ → Density}
    {hx : ∀ n, InBall E (x n)} {h : InBall E u}

theorem incoming_tendsto (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (hn : Tendsto (fun i => law (hx i)) atTop (𝓝 (law h)))
    {F : Collision → ℝ} (hF : Probe F) :
    Tendsto (fun i => ∫ z, F z * incomingWeight γ b φ (x i) z ∂collisionLaw) atTop
      (𝓝 (∫ z, F z * incomingWeight γ b φ u z ∂collisionLaw)) := by
  simp only [incoming_pairing hl hu hb hφ (hx _) hF,incoming_pairing hl hu hb hφ h hF]
  exact pair_test_limit hl hu hb hφ hF hn

theorem weight_limit (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (hn : Tendsto (fun i => law (hx i)) atTop (𝓝 (law h))) :
    Converges (fun n => incomingWeight γ b φ (x n)) (incomingWeight γ b φ u) ∧
    Converges (fun n => outgoingWeight γ b φ (x n)) (outgoingWeight γ b φ u) := by
  constructor
  · rintro F hc ⟨C,hC⟩
    refine incoming_tendsto hl hu hb hφ hn ⟨hc.measurable,fun _ _ => hc.continuousAt,
      |C|,abs_nonneg _,fun z => (hC z).trans (le_abs_self C)⟩
  · rintro F hc ⟨C,hC⟩
    simp only [outgoing_pairing hl hu hb hφ (hx _) hc.measurable,
      outgoing_pairing hl hu hb hφ h hc.measurable]
    refine incoming_tendsto hl hu hb hφ hn ⟨hc.measurable.comp reverseCollision_measurable,
      fun z hz => hc.continuousAt.comp (reverse_cont hz),|C|,abs_nonneg _,
      fun z => (hC _).trans (le_abs_self C)⟩

end Transport

end Kinetic
end
