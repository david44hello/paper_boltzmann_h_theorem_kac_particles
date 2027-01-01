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

theorem outer_singular_bound {a B δ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {k h : Vel}
    (hh : 0 < ‖h‖) (ho : δ ≤ ‖k‖) :
    w k * gRel δ (k-h) ≤ gRel (2*δ) (k-h) * ((8 * B^2 * Real.exp 24) * w h) := by
  have hk : 0 < ‖k‖ := lt_of_lt_of_le hd ho
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hg : 0 ≤ gRel (2*δ) (k-h) := by
    unfold gRel
    positivity
  have htri : ‖h‖ ≤ ‖k‖ + ‖k-h‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le k (k-h)
  have hpow := outer_power_gaussian ha hu hd ho hh (norm_nonneg (k-h)) htri
  have hweight :
      w k * Real.exp (-(3:ℝ)/16 * (‖k-h‖/δ)^2) ≤
        B * (Real.exp 24 * (B * w h)) := by
    calc
      w k * Real.exp (-(3:ℝ)/16 * (‖k-h‖/δ)^2)
          ≤ B * ‖k‖ ^ (-a) * Real.exp (-(3:ℝ)/16 * (‖k-h‖/δ)^2) :=
        mul_le_mul_of_nonneg_right (hw.upper k hk) (Real.exp_pos _).le
      _ = B * (‖k‖ ^ (-a) * Real.exp (-(3:ℝ)/16 * (‖k-h‖/δ)^2)) :=
        mul_assoc _ _ _
      _ ≤ B * (Real.exp 24 * ‖h‖ ^ (-a)) :=
        mul_le_mul_of_nonneg_left hpow hB
      _ ≤ B * (Real.exp 24 * (B * w h)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw.lower h hh) (Real.exp_pos _).le) hB
  rw [relative_doubling hd (k-h)]
  calc
    _ = 8 * gRel (2*δ) (k-h) *
        (w k * Real.exp (-(3:ℝ)/16 * (‖k-h‖/δ)^2)) := by ring
    _ ≤ 8 * gRel (2*δ) (k-h) * (B * (Real.exp 24 * (B * w h))) :=
      mul_le_mul_of_nonneg_left hweight (mul_nonneg (by norm_num) hg)
    _ = gRel (2*δ) (k-h) * ((8 * B^2 * Real.exp 24) * w h) := by ring

end Kinetic
end
