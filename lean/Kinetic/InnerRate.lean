module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.DissEnvelope
public import Kinetic.DampingEnvelope
public import Kinetic.SmallPower

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem inner_rate {δ B a ψ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    {k h : Vel} (hk : 0 < ‖k‖) (hh : 0 < ‖h‖) (hi : ‖k‖ ≤ δ) :
    w k * ψ^2 * (‖k‖/δ)^4 * momentWeight (‖h‖/δ) ≤
      B * Real.exp 81 * δ ^ (-a - 2) * ψ^2 := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hpow : δ ^ (-a) ≤ δ ^ (-a - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith)
  have hrate : w k * (‖k‖ / δ)^4 ≤ B * δ ^ (-a - 2) := by
    calc
      w k * (‖k‖ / δ)^4
          ≤ (B * ‖k‖ ^ (-a)) * (‖k‖ / δ)^4 :=
        mul_le_mul_of_nonneg_right (hw.upper k hk) (by positivity)
      _ = B * (‖k‖ ^ (-a) * (‖k‖ / δ)^4) := mul_assoc _ _ _
      _ ≤ B * δ ^ (-a) :=
        mul_le_mul_of_nonneg_left (small_power ha hu hd hk hi) hB
      _ ≤ B * δ ^ (-a - 2) :=
        mul_le_mul_of_nonneg_left hpow hB
  have hm : momentWeight (‖h‖ / δ) ≤ Real.exp 81 := by
    simpa only [Real.rpow_zero, one_mul] using
      (moment_envelope (a := 0) le_rfl (by norm_num) (div_pos hh hd))
  have hm0 : 0 ≤ momentWeight (‖h‖ / δ) := by
    unfold momentWeight
    positivity
  calc
    w k * ψ^2 * (‖k‖/δ)^4 * momentWeight (‖h‖/δ)
        = w k * (‖k‖/δ)^4 * momentWeight (‖h‖/δ) * ψ^2 := by ring
    _ ≤ B * δ ^ (-a - 2) * Real.exp 81 * ψ^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hrate hm hm0 (mul_nonneg hB (Real.rpow_nonneg hd.le _)))
        (sq_nonneg ψ)
    _ = B * Real.exp 81 * δ ^ (-a - 2) * ψ^2 := by ring

end Kinetic
end
