module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricAngle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {φ : Density} {M γ : ℝ}

theorem first_jump (h : IsTest φ) (hM : 0 ≤ M) (hd : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (z : Collision) : |jump φ z| ≤ M * (impact z * ‖z.1.2‖) := by
  have hb (u : Vel) : ‖pairSlope φ z.1.1 u‖ ≤ M := by
    unfold pairSlope gradientDifference
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hd _) (hd _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    ring
  rw [← Real.norm_eq_abs]
  exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := univ) (f := pairTest φ z.1.1) (x := z.1.2) (y := ‖z.1.2‖ • z.2.val)
    (fun x _ => (pairSlope_derivative h _ x).hasFDerivWithinAt) (fun x _ => hb x)
    convex_univ (mem_univ _) (mem_univ _)).trans
    (mul_le_mul_of_nonneg_left (impact_chord _ _) hM)

def scaledJump (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (z : Collision) :=
  rateAt (power γ b) z * (jump φ z)^2

theorem size_estimate (h : IsTest φ) (hM : 0 ≤ M) (hd : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (hb : GradientBound φ M) (hl : -4 ≤ γ) (hu : γ < 0) (z : Collision) :
    ‖z.1.2‖ ^ γ * (jump φ z)^2 ≤ M^2 * (impact z)^2 * (1+‖z.1.2‖^2) := by
  have hk : 0 ≤ ‖z.1.2‖ := norm_nonneg _
  rcases hk.eq_or_lt with hk|hk
  · rw [← hk,Real.zero_rpow hu.ne,zero_mul]
    positivity
  rcases le_total ‖z.1.2‖ 1 with h₁|h₁
  · have he := pow_le_pow_left₀ (abs_nonneg _) (impact_jump_bound h hM hb z) 2
    rw [sq_abs] at he
    refine (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hk.le γ)).trans ?_
    have hh := mul_le_mul_of_nonneg_left (small_power_bound hk h₁ hl)
      (mul_nonneg (sq_nonneg M) (sq_nonneg (impact z)))
    nlinarith only [hh,mul_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg (impact z)))
      (sq_nonneg ‖z.1.2‖)]
  · have he := pow_le_pow_left₀ (abs_nonneg _) (first_jump h hM hd z) 2
    rw [sq_abs] at he
    refine (mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos h₁ hu.le)).trans
      (he.trans ?_)
    nlinarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (impact z))]

theorem scaled_jump_bound (h : IsTest φ) (hM : 0 ≤ M) (hd : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (hb : GradientBound φ M) (hl : -4 ≤ γ) (hu : γ < 0) (b : ℝ → ℝ) (z : Collision) :
    scaledJump γ b φ z ≤ M^2 * (1+‖z.1.2‖^2) * effective b z := by
  have hh : ‖z.1.2‖ ^ γ * (jump φ z)^2 ≤ M^2 * deflection z ^ 2 * (1+‖z.1.2‖^2) := by
    unfold deflection
    rcases le_total (impact z) (Real.pi - impact z) with he|he
    · rw [min_eq_left he]
      exact size_estimate h hM hd hb hl hu z
    · rw [min_eq_right he]
      have h' := size_estimate h hM hd hb hl hu (reverseOut z)
      rw [jump_reverse,impact_reverse] at h'
      exact h'
  have hp := mul_le_mul_of_nonneg_left hh (le_max_left (0:ℝ) (b (impact z)))
  change ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * (jump φ z)^2 ≤ _
  unfold effective
  linarith only [hp]

end Transport

end Kinetic
end
