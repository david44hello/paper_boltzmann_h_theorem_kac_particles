module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialDifference

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

def pairedNet (γ : ℝ) (g : Path) (φ : Density) (p : ℝ × Collision) :=
  net γ g φ p + net γ g φ (p.1,interchange p.2)

theorem pairedNet_eq (γ : ℝ) (g : Path) (φ : Density) (p : ℝ × Collision) :
    pairedNet γ g φ p =
      pairTest φ p.2.1.1 p.2.1.2 * (‖p.2.1.2‖^γ * (outgoing (g p.1) p.2 - incoming (g p.1) p.2)) := by
  have h₁ : incoming (g p.1) (interchange p.2) = incoming (g p.1) p.2 := by
    simp [interchange,incoming,pairValue,sub_eq_add_neg,mul_comm]
  have h₂ : outgoing (g p.1) (interchange p.2) = outgoing (g p.1) p.2 := by
    simp [interchange,outgoing]
  have h₃ : ‖(interchange p.2).1.2‖ = ‖p.2.1.2‖ := norm_neg _
  have h₄ : pairTest φ p.2.1.1 p.2.1.2 = probe φ p.2 + secondProbe φ p.2 := rfl
  simp only [pairedNet,net,weighted,side,Bool.false_eq_true,ite_false,ite_true,h₁,h₂,h₃,h₄,swap_probe]
  ring

theorem direct_net (γ : ℝ) (g : Path) (φ : Density) (p : ℝ × Collision) :
    directTermB γ (fun _ => 1) g φ p =
      pairedNet γ g φ p + pairedNet γ g φ (p.1,reverseCollision p.2) := by
  have h₁ : incoming (g p.1) (reverseCollision p.2) = outgoing (g p.1) p.2 := rfl
  have h₂ : outgoing (g p.1) (reverseCollision p.2) = incoming (g p.1) p.2 := by
    simp only [reverseCollision,outgoing,incoming,norm_direction_scaled,restore_direction]
  have h₃ : ‖(reverseCollision p.2).1.2‖ = ‖p.2.1.2‖ := norm_direction_scaled _ _
  simp only [pairedNet_eq,directTermB,naturalFlux,rate_one,h₁,h₂,h₃,jump]
  change _ = _ + pairTest φ p.2.1.1 (‖p.2.1.2‖ • p.2.2.val) * _
  ring

theorem Profile.symmetry {γ T s t : ℝ} {g : Path} {φ : Density}
    (h : Profile γ T g) (hφ : QuadraticTest φ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    let μ := (volume.restrict (Ioc s t)).prod collisionLaw
    Integrable (directTermB γ (fun _ => 1) g φ) μ ∧
    (∫ p, directTermB γ (fun _ => 1) g φ p ∂μ) = 4 * ∫ p, net γ g φ p ∂μ := by
  intro μ
  have hm := net_meas h.meas γ hφ.1
  have hi := h.net_int hφ hs hst ht
  obtain ⟨hj,ej⟩ := timed_symmetry swap_preserves hm hi
  have hp : Integrable (pairedNet γ g φ) μ := hi.add hj
  have hq : Measurable (pairedNet γ g φ) :=
    hm.add (hm.comp (measurable_fst.prodMk (swap_preserves.measurable.comp measurable_snd)))
  obtain ⟨hk,ek⟩ := timed_symmetry reverse_preserving hq hp
  have he : directTermB γ (fun _ => 1) g φ =
      fun p => pairedNet γ g φ p + pairedNet γ g φ (p.1,reverseCollision p.2) :=
    funext (direct_net γ g φ)
  rw [he]
  refine ⟨hp.add hk,?_⟩
  unfold μ at *
  rw [integral_add hp hk,ek]
  unfold pairedNet
  rw [integral_add hi hj,ej]
  ring

end Radial

end Kinetic
end
