module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem centered_algebra {q b l N M w B d q' t U : ℝ}
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hN : 0 ≤ N) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hq' : 0 ≤ q')
    (hM : q*N ≤ M)
    (hl : l^2 ≤ N * (Real.exp 1 * (B * t) * d))
    (hu : |U| ≤ q * (b * (2*l)))
    (ha : q * b^2 * t ≤ q' * (8 * B * Real.exp 110) * w) :
    U^2 ≤ (w*M) * (q' * (32 * B^2 * Real.exp 110 * Real.exp 1) * d) := by
  have hM0 : 0 ≤ M := le_trans (mul_nonneg hq hN) hM
  calc
    U^2 = |U|^2 := (sq_abs U).symm
    _ ≤ (q * (b * (2*l)))^2 := pow_le_pow_left₀ (abs_nonneg U) hu 2
    _ = (4 * q^2 * b^2) * l^2 := by ring
    _ ≤ (4 * q^2 * b^2) * (N * (Real.exp 1 * (B * t) * d)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (q*N) * (q * b^2 * t) * (4 * Real.exp 1 * B * d) := by ring
    _ ≤ M * (q' * (8 * B * Real.exp 110) * w) * (4 * Real.exp 1 * B * d) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hM ha (by positivity) hM0) (by positivity)
    _ = (w*M) * (q' * (32 * B^2 * Real.exp 110 * Real.exp 1) * d) := by ring

end Kinetic
end
