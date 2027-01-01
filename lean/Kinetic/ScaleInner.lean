module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.DissEnvelope
public import Kinetic.SmallPower
public import Kinetic.DampingEnvelope
public import Kinetic.OuterRatio
public import Kinetic.SymmetryKernel
public import Kinetic.RelDoubling

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem inner_singular_bound {a B δ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {k h : Vel}
    (hk : 0 < ‖k‖) (hh : 0 < ‖h‖) (hi : ‖k‖ ≤ δ) :
    w k * (‖k‖/δ)^4 * momentWeight (‖h‖/δ) ≤ (B^2 * Real.exp 81) * w h := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hm : 0 ≤ momentWeight (‖h‖/δ) := by
    unfold momentWeight
    positivity
  have hs : w k * (‖k‖/δ)^4 ≤ B * δ ^ (-a) := by
    calc
      w k * (‖k‖/δ)^4 ≤ B * ‖k‖ ^ (-a) * (‖k‖/δ)^4 :=
        mul_le_mul_of_nonneg_right (hw.upper k hk) (by positivity)
      _ = B * (‖k‖ ^ (-a) * (‖k‖/δ)^4) := mul_assoc _ _ _
      _ ≤ B * δ ^ (-a) :=
        mul_le_mul_of_nonneg_left (small_power ha hu hd hk hi) hB
  calc
    w k * (‖k‖/δ)^4 * momentWeight (‖h‖/δ)
        ≤ B * δ ^ (-a) * momentWeight (‖h‖/δ) :=
      mul_le_mul_of_nonneg_right hs hm
    _ = B * (δ ^ (-a) * momentWeight (‖h‖/δ)) := mul_assoc _ _ _
    _ ≤ B * (Real.exp 81 * ‖h‖ ^ (-a)) :=
      mul_le_mul_of_nonneg_left (scaled_moment ha.le hu hd hh) hB
    _ ≤ B * (Real.exp 81 * (B * w h)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hw.lower h hh) (Real.exp_pos _).le) hB
    _ = (B^2 * Real.exp 81) * w h := by ring

end Kinetic
end
