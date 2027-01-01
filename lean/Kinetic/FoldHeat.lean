module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem diss_scaled {a : ℝ} (ha : 0 ≤ a) (w x y : ℝ) :
    ENNReal.ofReal a * diss w x y = diss (a*w) x y := by
  by_cases ha0 : a = 0
  · simp [ha0, diss]
  · have haw : a * w = 0 ↔ w = 0 := by simp [ha0]
    simp only [diss, haw]
    by_cases h1 : w = 0 ∨ x = y
    · simp only [if_pos h1, mul_zero]
    · by_cases h2 : x = 0 ∨ y = 0
      · simp only [if_neg h1, if_pos h2]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne ha (Ne.symm ha0))).ne'
      · simp only [if_neg h1, if_neg h2]
        rw [← ENNReal.ofReal_mul ha]
        simp only [mul_assoc]

theorem diss_fold {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    diss (a+b) x y = diss a x y + diss b x y := by
  have h : ∀ {c : ℝ}, 0 ≤ c → diss c x y = ENNReal.ofReal c * diss 1 x y := fun hc => by
    have := (diss_scaled hc 1 x y).symm
    rwa [mul_one] at this
  rw [h (add_nonneg ha hb), h ha, h hb, ENNReal.ofReal_add ha hb, add_mul]

end Kinetic
end
