module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem positive_angular {b : ℝ → ℝ} (hm : Measurable b)
    (hb : ∀ x ∈ Ioo 0 Real.pi, 0 < b x) : 0 < angularMoment b 2 := by
  let f : ℝ → ℝ≥0∞ := fun θ =>
    ENNReal.ofReal (b θ * θ ^ (2 : ℝ) * Real.sin θ / 2)
  have hf : Measurable f := by
    unfold f
    simp only [Real.rpow_two]
    fun_prop
  have hpos : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < f θ := by
    intro θ hθ
    apply ENNReal.ofReal_pos.mpr
    exact div_pos
      (mul_pos (mul_pos (hb θ hθ) (Real.rpow_pos_of_pos hθ.1 _))
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
      (by norm_num)
  change 0 < ∫⁻ θ in Ioo (0 : ℝ) Real.pi, f θ
  refine pos_iff_ne_zero.mpr ?_
  intro h
  have hz : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) Real.pi), f θ = 0 :=
    (lintegral_eq_zero_iff hf).mp h
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hz
  have hnull : volume (Ioo (0 : ℝ) Real.pi) = 0 := by
    refine measure_mono_null ?_ hz
    intro θ hθ
    exact fun hzero => (hpos θ hθ).ne' (hzero hθ)
  rw [Real.volume_Ioo, sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hnull

end Kinetic
end
