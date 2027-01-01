module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem landau_polar {a F : ℝ} (ha : 0 < a) (hf : 0 ≤ F) (V G : Vel) :
    2 * ENNReal.ofReal (-(inner ℝ V G / F)) +
        ENNReal.ofReal a⁻¹ * quadratic ‖V + a • G‖ F =
      ENNReal.ofReal a⁻¹ * quadratic ‖V‖ F +
        ENNReal.ofReal a * quadratic ‖G‖ F +
          2 * ENNReal.ofReal (inner ℝ V G / F) ∨ F = 0 := by
  by_cases hF0 : F = 0
  · exact Or.inr hF0
  left
  have hF : 0 < F := lt_of_le_of_ne hf (Ne.symm hF0)
  have ha_inv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hq : ∀ u : ℝ, quadratic u F = ENNReal.ofReal (u ^ 2 / F) := by
    intro u
    unfold quadratic
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu, hF0]
  have h2_mul : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
    intro x
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have h1 : 0 ≤ a⁻¹ * (‖V + a • G‖ ^ 2 / F) :=
    mul_nonneg ha_inv (div_nonneg (sq_nonneg _) hF.le)
  have h2 : 0 ≤ a⁻¹ * (‖V‖ ^ 2 / F) :=
    mul_nonneg ha_inv (div_nonneg (sq_nonneg _) hF.le)
  have h3 : 0 ≤ a * (‖G‖ ^ 2 / F) :=
    mul_nonneg ha.le (div_nonneg (sq_nonneg _) hF.le)
  have hnorm : ‖V + a • G‖ ^ 2 = ‖V‖ ^ 2 + 2 * a * inner ℝ V G + a ^ 2 * ‖G‖ ^ 2 := by
    rw [norm_add_sq_real V (a • G), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    ring
  have hreal :
      a⁻¹ * (‖V + a • G‖ ^ 2 / F) =
        a⁻¹ * (‖V‖ ^ 2 / F) + a * (‖G‖ ^ 2 / F) + 2 * (inner ℝ V G / F) := by
    rw [hnorm]
    field_simp
    ring
  simp only [hq]
  rw [h2_mul, h2_mul, ← ENNReal.ofReal_mul ha_inv, ← ENNReal.ofReal_mul ha_inv,
    ← ENNReal.ofReal_mul ha.le]
  rcases le_total 0 (inner ℝ V G / F) with hc | hc
  · have hneg : 2 * -(inner ℝ V G / F) ≤ 0 := by linarith
    have hpos : 0 ≤ 2 * (inner ℝ V G / F) := by linarith
    rw [ENNReal.ofReal_eq_zero.mpr hneg, zero_add,
      ← ENNReal.ofReal_add h2 h3,
      ← ENNReal.ofReal_add (add_nonneg h2 h3) hpos]
    exact congrArg ENNReal.ofReal hreal
  · have hpos : 2 * (inner ℝ V G / F) ≤ 0 := by linarith
    have hneg : 0 ≤ 2 * -(inner ℝ V G / F) := by linarith
    rw [ENNReal.ofReal_eq_zero.mpr hpos, add_zero,
      ← ENNReal.ofReal_add hneg h1,
      ← ENNReal.ofReal_add h2 h3]
    congr 1
    rw [hreal]
    ring

end Kinetic
end
