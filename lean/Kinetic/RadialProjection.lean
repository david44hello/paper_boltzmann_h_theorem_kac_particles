module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialRates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ : ℝ} {u φ : Density}

def weighted (γ : ℝ) (b : Bool) (u φ : Density) (z : Collision) :=
  probe φ z * side γ b u z

def localTerm (γ : ℝ) (b : Bool) (u φ : Density) (v : Vel) :=
  φ v * (Matter.collision (Matter.power γ) u b v).toReal

theorem side_static (hm : Measurable u) (γ : ℝ) (b : Bool) : Measurable (side γ b u) := by
  have hr : Measurable (fun z : Collision => ‖z.1.2‖^γ) := by fun_prop
  cases b
  · exact hr.mul (incoming_meas hm)
  · exact hr.mul (outgoing_meas hm)

theorem weighted_meas (hm : Measurable u) (hφ : Measurable φ) (γ : ℝ) (b : Bool) :
    Measurable (weighted γ b u φ) := (probe_meas hφ).mul (side_static hm γ b)

theorem side_nn (hn : ∀ v, 0 ≤ u v) (γ : ℝ) (b : Bool) (z : Collision) :
    0 ≤ side γ b u z := by
  apply mul_nonneg (by positivity : 0 ≤ ‖z.1.2‖^γ)
  split <;> exact mul_nonneg (hn _) (hn _)

theorem local_eq (hm : Measurable u) (hn : ∀ v, 0 ≤ u v)
    (γ : ℝ) (b : Bool) (φ : Density) (v : Vel) :
    localTerm γ b u φ v = ∫ y, weighted γ b u φ (raw.symm (v,y)) ∂partners := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let G := fun y : Vel × Direction => side γ b u (raw.symm (v,y))
  have hG : Measurable G := (side_static hm γ b).comp
    (raw.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have h₁ : ∀ᵐ y ∂partners, 0 ≤ G y := ae_of_all _ fun _ => side_nn hn _ _ _
  rw [localTerm,side_to_collision]
  have he : (∫ y, G y ∂partners) =
      (∫⁻ w : Vel, ∫⁻ σ, ENNReal.ofReal (side γ b u (raw.symm (v,w,σ))) ∂sphereLaw).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae h₁ hG.aestronglyMeasurable,
      partners,lintegral_prod _ hG.ennreal_ofReal.aemeasurable]
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hp : probe φ (raw.symm (v,y)) = φ v := by
    change φ (velocities (centerRelative (v,y.1))).1 = _
    rw [velocities_inverse]
  rw [weighted,hp]

theorem local_int (hm : Measurable u) (hn : ∀ v, 0 ≤ u v) {b : Bool}
    (hi : Integrable (weighted γ b u φ) collisionLaw) :
    Integrable (localTerm γ b u φ) ∧
      (∫ v, localTerm γ b u φ v) = ∫ z, weighted γ b u φ z ∂collisionLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let : SFinite partners := by unfold partners; infer_instance
  have hj : Integrable (fun a : Raw => weighted γ b u φ (raw.symm a))
      ((volume : Measure Vel).prod partners) := raw_preserving.symm.integrable_comp_of_integrable hi
  rw [show localTerm γ b u φ =
    fun v => ∫ y, weighted γ b u φ (raw.symm (v,y)) ∂partners from
    funext (local_eq hm hn γ b φ)]
  exact ⟨hj.integral_prod_left,(integral_prod _ hj).symm.trans
    (raw_preserving.symm.integral_comp' _)⟩

end Radial

end Kinetic
end
