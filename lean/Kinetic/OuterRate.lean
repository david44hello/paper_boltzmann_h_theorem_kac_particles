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

theorem outer_rate {δ B a : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hd : 0 < δ) {k : Vel} (ho : δ ≤ ‖k‖) :
    w k ≤ B * δ ^ (-a) := by
  have hk : 0 < ‖k‖ := lt_of_lt_of_le hd ho
  have hb : 0 ≤ B := zero_le_one.trans hw.one_le
  refine (hw.upper k hk).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [Real.rpow_neg hk.le, Real.rpow_neg hd.le]
  simpa only [one_div] using
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hd a)
      (Real.rpow_le_rpow hd.le ho ha.le)

theorem shift_rate {δ B a ψ r s : ℝ} (hb : 0 ≤ B) (hd : 0 < δ)
    (hr : 0 ≤ r) (hs : r ≤ ψ * s) :
    (B * δ ^ (-a)) * (r^2 / (2*δ^2)) ≤ B * δ ^ (-a - 2) * ψ^2 * s^2 := by
  have hsq : r ^ 2 ≤ (ψ * s) ^ 2 := pow_le_pow_left₀ hr hs 2
  have hden : δ ^ 2 ≤ 2 * δ ^ 2 := by
    linarith [sq_nonneg δ]
  have hfrac : r ^ 2 / (2 * δ ^ 2) ≤ (ψ * s) ^ 2 / δ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul hsq hden (sq_nonneg δ) (sq_nonneg (ψ * s))
  calc
    (B * δ ^ (-a)) * (r ^ 2 / (2 * δ ^ 2))
        ≤ (B * δ ^ (-a)) * ((ψ * s) ^ 2 / δ ^ 2) :=
      mul_le_mul_of_nonneg_left hfrac
        (mul_nonneg hb (Real.rpow_nonneg hd.le _))
    _ = B * δ ^ (-a - 2) * ψ ^ 2 * s ^ 2 := by
      rw [Real.rpow_sub hd, Real.rpow_two]
      ring

end Kinetic
end
