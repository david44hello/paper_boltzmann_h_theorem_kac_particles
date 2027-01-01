module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem cancel_mass {X Y N q L : ℝ} (hn : 0 < N) (hq : 0 < q)
    (hx : q*N ≤ X) (hy : q*N ≤ Y)
    (hb : (X-Y)^2 ≤ q^2*N*L) :
    (X-Y) * Real.log (X/Y) ≤ q * L := by
  have hqn : 0 < q * N := mul_pos hq hn
  have hX : 0 < X := hqn.trans_le hx
  have hY : 0 < Y := hqn.trans_le hy
  have hm : q * N ≤ logMean X Y :=
    (le_min hx hy).trans (mean_ge_min hX hY)
  have hL : 0 ≤ L := by
    by_contra! hL
    exact (not_lt_of_ge ((sq_nonneg (X - Y)).trans hb))
      (mul_neg_of_pos_of_neg (mul_pos (pow_pos hq 2) hn) hL)
  apply le_of_mul_le_mul_left _ (hqn.trans_le hm)
  calc
    logMean X Y * ((X - Y) * Real.log (X / Y)) =
        (X - Y) * (logMean X Y * Real.log (X / Y)) := mul_left_comm _ _ _
    _ = (X - Y)^2 := by rw [mean_times_log hX hY, pow_two]
    _ ≤ q^2 * N * L := hb
    _ = q * N * (q * L) := by ring
    _ ≤ logMean X Y * (q * L) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg hq.le hL)

end Kinetic
end
