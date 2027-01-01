module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeightedBall
public import Kinetic.BinaryWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def arcScale (z : Pair) : ℝ := 1 + 4 * ‖z.1‖^2 + ‖z.2‖^2
def arcLog (z : Pair) : ℝ := 1 + Real.log (arcScale z)
def arcFactor (a : ℝ) : ℝ := (1 + 4 / min a 2)^2
def arcWeight (z : Pair) : ℝ := ‖z.2‖ * min ‖z.2‖ 1 * arcLog z

theorem arcScale_one (z : Pair) : 1 ≤ arcScale z := by
  unfold arcScale
  linarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

theorem arcLog_one (z : Pair) : 1 ≤ arcLog z :=
  le_add_of_nonneg_right (Real.log_nonneg (arcScale_one z))

theorem arcWeight_nonneg (z : Pair) : 0 ≤ arcWeight z :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) zero_le_one))
    (zero_le_one.trans (arcLog_one _))

theorem arcWeight_meas : Measurable arcWeight := by
  unfold arcWeight arcLog arcScale
  fun_prop

theorem power_arc_bound {a s y : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hs : 1 ≤ s) (hy : 0 < y) (h : y^2 ≤ s) :
    y^(-a) * (y * min y 1)^2 ≤ s ^ (1 - min a 2 / 2) := by
  have hc : 0 ≤ 1 - min a 2 / 2 := by linarith [min_le_right a 2]
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_left hy1, ← sq, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hy]
    apply le_trans _ (Real.one_le_rpow hs hc)
    exact Real.rpow_le_one hy.le hy1 (by norm_num; linarith)
  · rw [min_eq_right hy1, mul_one, ← Real.rpow_natCast, ← Real.rpow_add hy]
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) h hc)
    rw [← Real.rpow_natCast_mul hy.le]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num; linarith [min_le_left a 2])

theorem arcWeight_control {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) {z : Pair} (hz : 0 < ‖z.2‖) :
    w z.2 * (arcWeight z)^2 ≤ B * arcFactor a * arcScale z := by
  have hB := zero_le_one.trans hw.one_le
  have hs := arcScale_one z
  have hy : ‖z.2‖^2 ≤ arcScale z := by unfold arcScale; linarith [sq_nonneg ‖z.1‖]
  have hp := power_arc_bound ha hu hs hz hy
  have hl := log_growth_moment hs (lt_min ha (by norm_num : (0:ℝ) < 2))
  have hs0 := zero_lt_one.trans_le hs
  unfold arcWeight arcLog arcFactor
  rw [mul_pow (‖z.2‖ * min ‖z.2‖ 1), ← mul_assoc]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (hw.upper _ hz) (sq_nonneg _))
    hl (sq_nonneg _) (by positivity)) ?_
  rw [mul_assoc B]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hs0,
    sub_add_cancel, Real.rpow_one]

def energyEnvelope (f : Density) (z : Pair) := arcScale z * binaryDensity f z

theorem energy_envelope_integrable {f : Density} (hf : Admissible f) :
    Integrable (energyEnvelope f) ∧
    (∫ z, energyEnvelope f z) = mass f ^ 2 + 4 * mass f * energy f := by
  obtain ⟨hi,he⟩ := binary_energy hf
  have hx : energyEnvelope f = fun z => binaryDensity f z + 2 * pairEnergy f z := by
    funext z
    unfold energyEnvelope arcScale pairEnergy
    ring
  rw [hx]
  have hj := binary_integrable hf.2.2.1
  refine ⟨hj.add (hi.const_mul _), ?_⟩
  rw [integral_add hj (hi.const_mul _), integral_const_mul, he, binary_total]
  ring

end Kinetic
end
