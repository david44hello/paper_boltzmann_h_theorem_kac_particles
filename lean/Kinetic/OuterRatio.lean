module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem outer_power_gaussian {a δ r s t : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hδ : 0 < δ) (hr : δ ≤ r) (hs : 0 < s) (ht : 0 ≤ t) (hst : s ≤ r+t) :
    r ^ (-a) * Real.exp (-(3:ℝ)/16 * (t/δ)^2) ≤ Real.exp 24 * s ^ (-a) := by
  have hr0 : 0 < r := lt_of_lt_of_le hδ hr
  have hx : 0 ≤ t / δ := div_nonneg ht hδ.le
  have hratio : s / r ≤ Real.exp (t / δ) := by
    calc
      s / r ≤ (r + t) / r := div_le_div_of_nonneg_right hst hr0.le
      _ = t / r + 1 := by rw [add_div, div_self hr0.ne', add_comm]
      _ ≤ t / δ + 1 := add_le_add (div_le_div_of_nonneg_left ht hδ hr) le_rfl
      _ ≤ Real.exp (t / δ) := Real.add_one_le_exp _
  have hpow : (s / r) ^ a ≤ (Real.exp (t / δ)) ^ a :=
    Real.rpow_le_rpow (div_nonneg hs.le hr0.le) hratio ha.le
  have hexp : (t / δ) * a + (-(3:ℝ) / 16 * (t / δ)^2) ≤ 24 := by
    nlinarith [mul_le_mul_of_nonneg_left hu hx, sq_nonneg (3 * (t / δ) - 32)]
  rw [Real.rpow_neg hr0.le, Real.rpow_neg hs.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hs a)]
  calc
    _ = (s / r) ^ a * Real.exp (-(3:ℝ)/16 * (t/δ)^2) := by
      rw [Real.div_rpow hs.le hr0.le, div_eq_mul_inv (s ^ a) (r ^ a)]
      ring
    _ ≤ (Real.exp (t / δ)) ^ a * Real.exp (-(3:ℝ)/16 * (t/δ)^2) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ Real.exp 24 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp

end Kinetic
end
