module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem moment_envelope {a s : ℝ} (ha : 0 ≤ a) (hu : a ≤ 4) (hs : 0 < s) :
    s ^ a * momentWeight s ≤ Real.exp 81 := by
  have hsexp : s ≤ Real.exp s := by
    linarith [Real.add_one_le_exp s]
  have h4 : s ^ 4 ≤ Real.exp (4 * s) := by
    calc
      s ^ 4 ≤ (Real.exp s) ^ 4 := pow_le_pow_left₀ hs.le hsexp 4
      _ = Real.exp (4 * s) := by
        rw [show (4 : ℝ) * s = s + s + s + s by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
  have hpow : s ^ a ≤ Real.exp (4 * s) := by
    rcases le_total s 1 with h | h
    · calc
        s ^ a ≤ (1 : ℝ) ^ a := Real.rpow_le_rpow hs.le h ha
        _ = 1 := Real.one_rpow a
        _ ≤ Real.exp (4 * s) := by
          linarith [Real.add_one_le_exp (4 * s)]
    · calc
        s ^ a ≤ s ^ (↑(4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by simpa using hu)
        _ = s ^ 4 := Real.rpow_natCast s 4
        _ ≤ Real.exp (4 * s) := h4
  unfold momentWeight
  rw [← mul_assoc]
  calc
    s ^ a * s ^ 4 * Real.exp (-s ^ 2 / 4 + s)
        ≤ Real.exp (4 * s) * Real.exp (4 * s) * Real.exp (-s ^ 2 / 4 + s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hpow h4 (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp (4 * s + 4 * s + (-s ^ 2 / 4 + s)) := by
      rw [Real.exp_add (4 * s + 4 * s) (-s ^ 2 / 4 + s),
        Real.exp_add (4 * s) (4 * s)]
    _ ≤ Real.exp 81 := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (s - 18)]

theorem scaled_moment {a δ r : ℝ} (ha : 0 ≤ a) (hu : a ≤ 4)
    (hδ : 0 < δ) (hr : 0 < r) :
    δ ^ (-a) * momentWeight (r/δ) ≤ Real.exp 81 * r ^ (-a) := by
  have h := moment_envelope ha hu (div_pos hr hδ)
  rw [Real.div_rpow hr.le hδ.le] at h
  rw [Real.rpow_neg hδ.le, Real.rpow_neg hr.le,
    ← div_eq_mul_inv (Real.exp 81), le_div_iff₀ (Real.rpow_pos_of_pos hr a)]
  calc
    (δ ^ a)⁻¹ * momentWeight (r / δ) * r ^ a
        = r ^ a / δ ^ a * momentWeight (r / δ) := by
      rw [div_eq_mul_inv (r ^ a)]
      ring
    _ ≤ Real.exp 81 := h

end Kinetic
end
