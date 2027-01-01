module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialWeight
public import Kinetic.TurnKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

def interchange (z : Collision) : Collision := ((z.1.1,-z.1.2),z.2)
def secondProbe (φ : Density) (z : Collision) := φ (velocities z.1).2

theorem swap_preserves : MeasurePreserving interchange collisionLaw collisionLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  exact (turn_preserves (LinearIsometryEquiv.neg ℝ)).prod (MeasurePreserving.id _)

theorem swap_probe (φ : Density) (z : Collision) :
    probe φ (interchange z) = secondProbe φ z := by
  simp [probe,secondProbe,velocities,interchange,sub_eq_add_neg]

theorem swap_loss (γ : ℝ) (u φ : Density) (z : Collision) :
    loss γ u φ (interchange z) = secondProbe φ z * (‖z.1.2‖^γ * incoming u z) := by
  rw [loss,swap_probe]
  simp [interchange,incoming,pairValue,sub_eq_add_neg,mul_comm]

theorem back (z : Collision) :
    (reverseCollision (reverseCollision z)).1 = z.1 := by
  simp only [reverseCollision,norm_direction_scaled,restore_direction]

theorem probe_meas {φ : Density} (hm : Measurable φ) : Measurable (probe φ) :=
  hm.comp (measurable_fst.comp (velocityEquiv.measurable.comp measurable_fst))

theorem after_le {R : ℝ} (hr : 0 ≤ R) (z : Collision) :
    probe (cap R) (reverseCollision z) ≤ probe (cap R) z + secondProbe (cap R) z := by
  have he := sub_eq_zero.mp (jump_energy z)
  change ‖(velocities (reverseCollision z).1).1‖^2 + ‖(velocities (reverseCollision z).1).2‖^2 =
    ‖(velocities z.1).1‖^2 + ‖(velocities z.1).2‖^2 at he
  unfold probe secondProbe cap
  have h := sq_nonneg ‖(velocities (reverseCollision z).1).2‖
  have h₁ := sq_nonneg ‖(velocities z.1).1‖
  have h₂ := sq_nonneg ‖(velocities z.1).2‖
  rw [min_def R (‖(velocities z.1).1‖^2),min_def R (‖(velocities z.1).2‖^2)]
  split_ifs
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_right ..).trans (by linarith)

end Radial

end Kinetic
end
