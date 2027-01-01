module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricMomentLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E : ℝ} {b : ℝ → ℝ} {φ u : Density} {F : Collision → ℝ}

structure Weight (G : Collision → ℝ) : Prop where
  meas : Measurable G
  nn : ∀ z, 0 ≤ G z
  int : Integrable G collisionLaw

def outgoingWeight (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) (z : Collision) :=
  scaledJump γ b φ z * outgoing u z

theorem incoming_weight (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (h : InBall E u) : Weight (incomingWeight γ b φ u) := by
  have hm : Measurable (incomingWeight γ b φ u) :=
    (scaled_meas hb.1 hφ γ).mul (incoming_meas h.1.1)
  have hp (z : Collision) : 0 ≤ incomingWeight γ b φ u z :=
    mul_nonneg (scaled_nn _ _ _ _) (binary_nonneg h.1.2.1 _)
  obtain ⟨C,hC,hc⟩ := incoming_bound hl hu hb E hφ
  refine ⟨hm,hp,hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg (hp _)]
  exact (hc _ h).trans_lt hC

theorem outgoing_weight (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (h : InBall E u) : Weight (outgoingWeight γ b φ u) := by
  have he : outgoingWeight γ b φ u = incomingWeight γ b φ u ∘ reverseCollision := by
    ext1 z
    rw [Function.comp_apply,incomingWeight,scaled_reverse]
    rfl
  have hh := incoming_weight hl hu hb hφ h
  rw [he]
  exact ⟨hh.meas.comp reverseCollision_measurable,fun _ => hh.nn _,
    reverse_preserving.integrable_comp_of_integrable hh.int⟩

theorem incoming_pairing (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (h : InBall E u) (hF : Probe F) :
    ∫ z, F z * incomingWeight γ b φ u z ∂collisionLaw =
      ∫ p, angularTest γ b φ F p * binaryDensity u p := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨A,_,hA⟩ := hF.bd
  have hi := (incoming_weight hl hu hb hφ h).int.bdd_mul (c := A)
    hF.meas.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hA z)
  rw [collisionLaw,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with p
  rw [angularTest,← integral_mul_const]
  simp only [incomingWeight,incoming,binaryDensity,mul_assoc]

theorem outgoing_pairing (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (h : InBall E u) (hF : Measurable F) :
    ∫ z, F z * outgoingWeight γ b φ u z ∂collisionLaw =
      ∫ z, F (reverseCollision z) * incomingWeight γ b φ u z ∂collisionLaw := by
  have hm := hF.mul (outgoing_weight hl hu hb hφ h).meas
  have he := integral_map (μ := collisionLaw) reverseCollision_measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [reverse_preserving.map_eq] at he
  refine he.trans ?_
  simp only [Pi.mul_apply,outgoingWeight,scaled_reverse,incomingWeight]
  simp only [outgoing,reverseCollision,norm_direction_scaled,restore_direction,incoming]

end Transport

end Kinetic
end
