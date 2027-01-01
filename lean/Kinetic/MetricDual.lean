module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricJump
public import Kinetic.MetricSphere
public import Kinetic.MetricBound
public import Kinetic.MeanUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {b : ℝ → ℝ} {φ u : Density} {γ E : ℝ}

def incomingWeight (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) (z : Collision) :=
  scaledJump γ b φ z * incoming u z

def dual (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) (z : Collision) :=
  scaledJump γ b φ z * logMean (incoming u z) (outgoing u z)

theorem jump_meas (h : IsTest φ) : Measurable (jump φ) := by
  have hm := h.1.continuous.measurable
  unfold jump pairTest
  exact ((hm.comp (by fun_prop)).add (hm.comp (by fun_prop))).sub
    ((hm.comp (by fun_prop)).add (hm.comp (by fun_prop)))

theorem scaled_meas (hb : Measurable b) (h : IsTest φ) (γ : ℝ) :
    Measurable (scaledJump γ b φ) := by
  have hm : Measurable (fun z : Collision => ‖z.1.2‖^γ) := by fun_prop
  exact (hm.mul (measurable_const.max (hb.comp impact_meas))).mul ((jump_meas h).pow_const 2)

theorem incoming_bound (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (E : ℝ) (h : IsTest φ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, InBall E u →
      (∫⁻ z, ENNReal.ofReal (incomingWeight γ b φ u z) ∂collisionLaw) ≤ C := by
  obtain ⟨M,hM,hd,hb'⟩ := compact_test_bound h
  obtain ⟨C,hC,hc⟩ := weighted_effective hb
  refine ⟨ENNReal.ofReal (M^2) * (ENNReal.ofReal (5*(1+E)^2) * C),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC),?_⟩
  intro u hh
  have hv := binary_moment_bound hh.1 (add_le_add hh.2.1.le hh.2.2)
  have h₀ := (hc u hh.1).trans (mul_le_mul_of_nonneg_right hv (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ ENNReal.ofReal (M^2) by positivity))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ incoming u z := mul_nonneg (hh.1.2.1 _) (hh.1.2.1 _)
  unfold incomingWeight
  exact (mul_le_mul_of_nonneg_right (scaled_jump_bound h hM hd hb' hl hu b z) hp).trans_eq
    (by ring)

theorem scaled_reverse (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (z : Collision) :
    scaledJump γ b φ (reverseCollision z) = scaledJump γ b φ z := by
  have er (p) : rateAt (power γ b) p = ‖p.1.2‖^γ * max 0 (b (impact p)) := rfl
  have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  simp only [scaledJump,er,reverse_angle,hn,reverse_jump,neg_sq]

theorem dual_nn (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (hp : ∀ v, 0 ≤ u v) (z : Collision) :
    0 ≤ dual γ b φ u z :=
  mul_nonneg (mul_nonneg (rate_nonneg _ _ _) (sq_nonneg _))
    (mean_nonneg (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)))

theorem dual_bound (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (E : ℝ) (h : IsTest φ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, InBall E u →
      (∫⁻ z, ENNReal.ofReal (dual γ b φ u z) ∂collisionLaw) ≤ C := by
  obtain ⟨C,hC,hc⟩ := incoming_bound hl hu hb E h
  refine ⟨C+C,ENNReal.add_lt_top.mpr ⟨hC,hC⟩,?_⟩
  intro u hh
  let F := fun z => ENNReal.ofReal (incomingWeight γ b φ u z)
  have hm : Measurable F :=
    ((scaled_meas hb.1 h γ).mul (incoming_meas hh.1.1)).ennreal_ofReal
  have h₀ : (∫⁻ z, F z ∂collisionLaw) ≤ C := hc u hh
  have h₁ := (reverse_preserving.lintegral_comp hm).trans_le h₀
  refine le_trans ?_ (add_le_add h₀ h₁)
  rw [← lintegral_add_left hm]
  apply lintegral_mono
  intro z
  have hp : 0 ≤ incoming u z := mul_nonneg (hh.1.2.1 _) (hh.1.2.1 _)
  have hq : 0 ≤ outgoing u z := mul_nonneg (hh.1.2.1 _) (hh.1.2.1 _)
  have hd : 0 ≤ scaledJump γ b φ z := mul_nonneg (rate_nonneg _ _ _) (sq_nonneg _)
  have he : incoming u (reverseCollision z) = outgoing u z := rfl
  simp only [F,incomingWeight,he,scaled_reverse]
  rw [← ENNReal.ofReal_add (mul_nonneg hd hp) (mul_nonneg hd hq),← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((mean_upper hp hq).trans (by linarith)) hd)

end Transport

end Kinetic
end
