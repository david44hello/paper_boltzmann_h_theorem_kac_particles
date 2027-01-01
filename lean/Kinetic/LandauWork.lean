module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem natural_landau_work (γ : ℝ) (z : Pair) (g : Density) (v : Vel)
    (hg : 0 ≤ pairValue g z.1 z.2) (hv : pairValue g z.1 z.2 = 0 → v = 0) :
    let j := inner ℝ ((-(‖z.2‖ ^ γ)) • v) v / pairValue g z.1 z.2
    ENNReal.ofReal (-j) = ENNReal.ofReal (‖z.2‖ ^ γ) *
      quadratic ‖v‖ (pairValue g z.1 z.2) ∧ ENNReal.ofReal j = 0 := by
  by_cases h : pairValue g z.1 z.2 = 0
  · simp [hv h, quadratic]
  by_cases h₀ : v = 0
  · simp [h₀, quadratic]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h₀
  have hp : 0 ≤ ‖z.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  dsimp only
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul, neg_div,
    neg_neg, mul_div_assoc]
  constructor
  · rw [quadratic, if_neg hn, if_neg h, ENNReal.ofReal_mul hp]
  · exact ENNReal.ofReal_of_nonpos
      (neg_nonpos.mpr (mul_nonneg hp (div_nonneg (sq_nonneg _) hg)))

end Kinetic
end
