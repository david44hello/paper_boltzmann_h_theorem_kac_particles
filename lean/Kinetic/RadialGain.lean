module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialProjection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ R D : ℝ} {u φ : Density}

theorem compose_collision {F : Collision → ℝ} {S : Collision → Collision}
    (hs : MeasurePreserving S collisionLaw collisionLaw) (hm : Measurable F)
    (hi : Integrable F collisionLaw) :
    Integrable (fun z => F (S z)) collisionLaw ∧
    (∫ z, F (S z) ∂collisionLaw) = ∫ z, F z ∂collisionLaw :=
  ⟨hs.integrable_comp_of_integrable hi,
    (integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [hs.map_eq])⟩

theorem gain_majorant (hr : 0 ≤ R) (hn : ∀ v, 0 ≤ u v) (γ : ℝ) (z : Collision) :
    weighted γ true u (cap R) z ≤
      loss γ u (cap R) (reverseCollision z) +
      loss γ u (cap R) (interchange (reverseCollision z)) := by
  rw [swap_loss,loss,← add_mul]
  have hb := after_le hr (reverseCollision z)
  have he : probe (cap R) (reverseCollision (reverseCollision z)) = probe (cap R) z := by
    unfold probe
    rw [back]
  rw [he] at hb
  have hk : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  rw [hk]
  exact mul_le_mul_of_nonneg_right hb (side_nn hn γ true z)

theorem weighted_gain (hr : 0 ≤ R) (hm : Measurable u) (hn : ∀ v, 0 ≤ u v)
    (hl : Integrable (loss γ u (cap R)) collisionLaw) :
    Integrable (weighted γ true u (cap R)) collisionLaw ∧
    (∫ z, weighted γ true u (cap R) z ∂collisionLaw) ≤
      2 * (∫ z, loss γ u (cap R) z ∂collisionLaw) := by
  have m := loss_meas (cap_meas R) hm γ
  obtain ⟨h₁,e₁⟩ := compose_collision reverse_preserving m hl
  obtain ⟨h₂,e₂⟩ := compose_collision (swap_preserves.comp reverse_preserving) m hl
  have hi : Integrable (weighted γ true u (cap R)) collisionLaw := by
    refine (h₁.add h₂).mono' (weighted_meas hm (cap_meas R) γ true).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ weighted γ true u (cap R) z from
      mul_nonneg (cap_nonneg hr _) (side_nn hn _ _ _))]
    exact gain_majorant hr hn γ z
  refine ⟨hi,(integral_mono hi (h₁.add h₂) (gain_majorant hr hn γ)).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,e₁,e₂,two_mul]

theorem weighted_both (hl : -2 < γ) (hu : γ < 0) (hr : 0 ≤ R) (hd : 1 ≤ D)
    (hm : Measurable u) (hn : ∀ v, 0 ≤ u v) (hi : Integrable u) (hs : Matter.radial u)
    (b : Bool) :
    Integrable (weighted γ b u (cap R)) collisionLaw ∧
      (∫ z, weighted γ b u (cap R) z ∂collisionLaw) ≤
        2 * lossBound γ D (mass u) (clipped R u) := by
  obtain ⟨h,k⟩ := weighted_loss hl hu hr hd hm hn hi hs
  cases b
  · refine ⟨h,?_⟩
    change (∫ z, loss γ u (cap R) z ∂collisionLaw) ≤ _
    have hp : 0 ≤ ∫ z, loss γ u (cap R) z ∂collisionLaw :=
      integral_nonneg (loss_nonneg (cap_nonneg hr) hn γ)
    linarith only [k,hp]
  · obtain ⟨h',k'⟩ := weighted_gain hr hm hn h
    exact ⟨h',k'.trans (by gcongr)⟩

end Radial

end Kinetic
end
