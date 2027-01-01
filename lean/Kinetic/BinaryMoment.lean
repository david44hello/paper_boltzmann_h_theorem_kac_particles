module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CoordinateVolume
public import Kinetic.RotationWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem binary_integrable {f : Density} (hf : Integrable f) :
    Integrable (binaryDensity f) :=
  coordinate_volume.integrable_comp_of_integrable (hf.mul_prod hf)

theorem binary_total (f : Density) : (∫ z, binaryDensity f z) = mass f ^ 2 := by
  have h := coordinate_volume.integral_comp' (fun z : Pair => f z.1 * f z.2)
  refine h.trans ?_
  rw [sq]
  exact integral_prod_mul (μ := volume) (ν := volume) f f

def pairEnergy (f : Density) (z : Pair) : ℝ :=
  (2 * ‖z.1‖^2 + ‖z.2‖^2 / 2) * binaryDensity f z

theorem binary_energy {f : Density} (hf : Admissible f) :
    Integrable (pairEnergy f) ∧ (∫ z, pairEnergy f z) = 2 * mass f * energy f := by
  let g : Density := fun v => ‖v‖^2 * f v
  have hi : Integrable f := hf.2.2.1
  have hj : Integrable g := hf.2.2.2
  let h : Pair → ℝ := fun z => g z.1 * f z.2 + f z.1 * g z.2
  have hm : Integrable h := (hj.mul_prod hi).add (hi.mul_prod hj)
  have he : pairEnergy f = h ∘ velocityEquiv := by
    funext z
    have hn : ‖z.1+(1/2:ℝ) • z.2‖^2 + ‖z.1-(1/2:ℝ) • z.2‖^2 =
        2 * ‖z.1‖^2 + ‖z.2‖^2 / 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    change _ = h (velocities z)
    unfold pairEnergy binaryDensity pairValue
    rw [← hn]
    simp only [h, g, velocities]
    ring
  rw [he]
  refine ⟨coordinate_volume.integrable_comp_of_integrable hm, ?_⟩
  rw [Function.comp_def, coordinate_volume.integral_comp' h]
  change (∫ z, g z.1 * f z.2 + f z.1 * g z.2 ∂(volume.prod volume)) = _
  rw [integral_add (hj.mul_prod hi) (hi.mul_prod hj), integral_prod_mul, integral_prod_mul]
  change energy f * mass f + mass f * energy f = _
  ring

theorem binary_moment {f : Density} (hf : Admissible f) :
    Integrable (fun z : Pair => ‖z.2‖^2 * binaryDensity f z) ∧
    pairMoment (binaryDensity f) ≤ ENNReal.ofReal (mass f ^ 2 + 4 * mass f * energy f) := by
  obtain ⟨hi,he⟩ := binary_energy hf
  have hj := binary_integrable hf.2.2.1
  have hp (z : Pair) : 0 ≤ binaryDensity f z := mul_nonneg (hf.2.1 _) (hf.2.1 _)
  have hd (z : Pair) : ‖z.2‖^2 * binaryDensity f z ≤ 2 * pairEnergy f z := by
    unfold pairEnergy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖z.1‖]) (hp z)
  have hm := binary_measurable hf.1
  refine ⟨(hi.const_mul 2).mono' ((measurable_snd.norm.pow_const (2:ℕ)).mul hm).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp z))]
    exact hd z
  · have hu : Integrable (fun z => binaryDensity f z + 2 * pairEnergy f z) := hj.add (hi.const_mul 2)
    have hn : ∀ᵐ z : Pair, 0 ≤ binaryDensity f z + 2 * pairEnergy f z :=
      ae_of_all _ fun z => add_nonneg (hp z) ((mul_nonneg (sq_nonneg _) (hp z)).trans (hd z))
    have he' : (∫ z, binaryDensity f z + 2 * pairEnergy f z) =
        mass f ^ 2 + 4 * mass f * energy f := by
      rw [integral_add hj (hi.const_mul 2), integral_const_mul, binary_total, he]
      ring
    rw [← he', ofReal_integral_eq_lintegral_ofReal hu hn]
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul, one_mul]
    exact add_le_add_right (hd z) _

end Kinetic
end
