module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Particles
public import Kinetic.Variance
public import Kinetic.VariancePos

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- A nonzero integrable density in Euclidean velocity space has strictly positive
temperature, without assuming any moment above energy. -/
theorem temperature_pos {g : Density} (h : Admissible g) (hm : 0 < mass g) :
    0 < (energy g / mass g - ‖(mass g)⁻¹ • momentum g‖^2) / 3 := by
  let u := (mass g)⁻¹ • momentum g
  obtain ⟨hi, he⟩ := centered_energy g h u
  have hp := variance_pos h hm u hi
  rw [he] at hp
  have hmu : momentum g = mass g • u := by
    unfold u
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hiu : inner ℝ (momentum g) u = mass g * ‖u‖^2 := by
    rw [hmu, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hiu] at hp
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  rw [lt_div_iff₀ hm]
  change ‖u‖^2 * mass g < energy g
  linarith

theorem associated_maxwell {g : Density} (h : Admissible g) (hm : 0 < mass g) :
    ∃ m > (0:ℝ), ∃ u, ∃ θ > (0:ℝ), associated g = maxwellian m u θ :=
  ⟨mass g, hm, (mass g)⁻¹ • momentum g, _, temperature_pos h hm, rfl⟩
end Kinetic
end
