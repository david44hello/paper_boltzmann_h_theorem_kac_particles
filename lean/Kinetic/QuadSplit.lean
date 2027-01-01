module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem quadratic_pos_formula {u w : ℝ} (hw : 0 < w) :
    quadratic u w = ENNReal.ofReal (u^2/w) := by
  by_cases hu : u = 0
  · simp [quadratic, hu]
  · simp [quadratic, hu, hw.ne']

theorem quadratic_split {x y w : ℝ} (hw : 0 ≤ w) :
    quadratic (x+y) w ≤ 2 * (quadratic x w + quadratic y w) := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    rw [two_mul]
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simp [quadratic, hx, hy]
      · simp [quadratic, hy]
    · simp [quadratic, hx]
  · have hx : 0 ≤ x^2 / w := div_nonneg (sq_nonneg x) hw.le
    have hy : 0 ≤ y^2 / w := div_nonneg (sq_nonneg y) hw.le
    rw [quadratic_pos_formula hw, quadratic_pos_formula hw,
      quadratic_pos_formula hw, two_mul,
      ← ENNReal.ofReal_add hx hy,
      ← ENNReal.ofReal_add (add_nonneg hx hy) (add_nonneg hx hy),
      ← add_div, ← add_div]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hw.le
    nlinarith [sq_nonneg (x - y)]

theorem quadratic_finite_sq {u w : ℝ} (hw : 0 ≤ w) (hf : quadratic u w < ⊤) :
    u^2 = w * (quadratic u w).toReal := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    by_cases hu : u = 0
    · simp [hu]
    · simp [quadratic, hu] at hf
  · rw [quadratic_pos_formula hw,
      ENNReal.toReal_ofReal (div_nonneg (sq_nonneg u) hw.le),
      mul_comm w, div_mul_cancel₀ _ hw.ne']

end Kinetic
end
