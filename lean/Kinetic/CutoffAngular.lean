module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem bounded_angular {b : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ Ioo 0 Real.pi, b x ≤ C) :
    angularMoment b 0 < ⊤ ∧ angularMoment b 2 < ⊤ := by
  have h : ∀ p : ℝ, 0 ≤ p → angularMoment b p < ⊤ := by
    intro p hp
    unfold angularMoment
    calc
      _ ≤ ∫⁻ _θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (C * Real.pi ^ p / 2) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
          apply ENNReal.ofReal_le_ofReal
          apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
          have hsin : 0 ≤ Real.sin θ :=
            (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
          have hprod : b θ * θ ^ p ≤ C * Real.pi ^ p :=
            mul_le_mul (hb θ hθ)
              (Real.rpow_le_rpow hθ.1.le hθ.2.le hp)
              (Real.rpow_nonneg hθ.1.le p) hc
          exact (mul_le_mul_of_nonneg_right hprod hsin).trans
            (mul_le_of_le_one_right
              (mul_nonneg hc (Real.rpow_nonneg Real.pi_pos.le p))
              (Real.sin_le_one θ))
      _ < ⊤ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨h 0 le_rfl, h 2 (by norm_num)⟩

end Kinetic
end
