module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem small_power {a δ r : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hδ : 0 < δ) (hr : 0 < r) (hl : r ≤ δ) :
    r ^ (-a) * (r/δ)^4 ≤ δ ^ (-a) := by
  have hratio : 0 < r / δ := div_pos hr hδ
  have hone : r / δ ≤ 1 := (div_le_one hδ).2 hl
  have hpow : (r / δ) ^ (4 : ℕ) ≤ (r / δ) ^ a := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hratio hone
    simpa using hu
  calc
    r ^ (-a) * (r / δ) ^ 4 ≤ r ^ (-a) * (r / δ) ^ a :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
    _ = δ ^ (-a) := by
      rw [Real.div_rpow hr.le hδ.le, Real.rpow_neg hr.le,
        Real.rpow_neg hδ.le, ← mul_div_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hr a).ne', one_div]

end Kinetic
end
