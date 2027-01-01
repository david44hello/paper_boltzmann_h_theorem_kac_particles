module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.QuadSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem quadratic_fold {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    quadratic (x+y) (a+b) ≤ quadratic x a + quadratic y b := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    by_cases hx : x = 0
    · simp [hx,quadratic]
    · simp [quadratic,hx]
  rcases hb.eq_or_lt with hb | hb
  · subst b
    by_cases hy : y = 0
    · simp [hy,quadratic]
    · simp [quadratic,hy]
  rw [quadratic_pos_formula (add_pos ha hb), quadratic_pos_formula ha, quadratic_pos_formula hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

theorem quadratic_scaled {u w t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * quadratic (u/t) w = quadratic u (t*w) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  unfold quadratic
  by_cases hu : u = 0
  · have hut : u / t = 0 := by rw [hu, zero_div]
    rw [if_pos hut, mul_zero, if_pos hu]
  · have hut : u / t ≠ 0 := div_ne_zero hu ht0
    by_cases hw : w = 0
    · have htw : t * w = 0 := by rw [hw, mul_zero]
      have hpos : ENNReal.ofReal t ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ht)
      rw [if_neg hut, if_pos hw, ENNReal.mul_top hpos, if_neg hu, if_pos htw]
    · have htw : t * w ≠ 0 := mul_ne_zero ht0 hw
      rw [if_neg hut, if_neg hw, if_neg hu, if_neg htw, ← ENNReal.ofReal_mul ht.le]
      congr 1
      field_simp <;> ring

end Kinetic
end
