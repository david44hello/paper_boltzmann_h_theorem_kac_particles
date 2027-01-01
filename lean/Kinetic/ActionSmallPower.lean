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
public import Kinetic.ScaleOuter

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem action_small_power {δ B a : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {h : Vel}
    (hh : 0 < ‖h‖) (hi : ‖h‖ ≤ δ) :
    ‖h‖^4 * w h ≤ B * (δ^4 * δ ^ (-a)) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hp := small_power ha hu hd hh hi
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hd 4)] at hp
  calc
    ‖h‖^4 * w h ≤ ‖h‖^4 * (B * ‖h‖ ^ (-a)) :=
      mul_le_mul_of_nonneg_left (hw.upper h hh) (by positivity)
    _ = B * (‖h‖ ^ (-a) * ‖h‖^4) := by ring
    _ ≤ B * (δ ^ (-a) * δ^4) :=
      mul_le_mul_of_nonneg_left hp hB
    _ = B * (δ^4 * δ ^ (-a)) := by ring

theorem inv_rate {B a : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    {k : Vel} (hk : 0 < ‖k‖) :
    (w k)⁻¹ ≤ B * ‖k‖ ^ a := by
  have hl := hw.lower k hk
  rw [Real.rpow_neg hk.le, ← one_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hk a)] at hl
  rw [← one_div, div_le_iff₀ (hw.pos hk)]
  calc
    1 ≤ B * w k * ‖k‖ ^ a := hl
    _ = B * ‖k‖ ^ a * w k := by ring

end Kinetic
end
