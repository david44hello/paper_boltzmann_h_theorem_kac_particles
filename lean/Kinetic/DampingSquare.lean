module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian
public import Kinetic.EntropyBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_point_square {δ : ℝ} (hδ : 0 < δ) (h k : Vel) (hk : ‖k‖ ≤ δ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (radialFactor δ h * (Real.cosh (crossArg δ k h) - 1) * |x-y|)^2 ≤
      (radialFactor δ h * ((x+y)/2)) *
        ((‖k‖ / δ)^4 * momentWeight (‖h‖/δ) * ((x-y) * Real.log (x/y))) := by
  let a := ‖k‖ / δ
  let b := ‖h‖ / δ
  let u := crossArg δ k h
  have ha : a ≤ 1 := (div_le_one hδ).mpr hk
  have hb : 0 ≤ b := div_nonneg (norm_nonneg h) hδ.le
  have hcross : |u| ≤ a * b / 2 := by
    dsimp only [u, crossArg, a, b]
    rw [abs_div, abs_of_pos (show 0 < 2 * δ ^ 2 by positivity)]
    calc
      _ ≤ ‖k‖ * ‖h‖ / (2 * δ ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [← Real.norm_eq_abs]
        exact norm_inner_le_norm k h
      _ = _ := by field_simp <;> ring
  have hsmall : |u| ≤ b / 2 := by
    apply hcross.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hb
  have hs : u ^ 2 / 2 ≤ a ^ 2 * b ^ 2 := by
    have hu : |u| ≤ a * b := by
      linarith only [hcross, abs_nonneg u]
    calc
      u ^ 2 / 2 ≤ u ^ 2 := by linarith only [sq_nonneg u]
      _ = |u| * |u| := by rw [← sq, sq_abs]
      _ ≤ (a * b) * (a * b) := mul_self_le_mul_self (abs_nonneg u) hu
      _ = _ := by ring
  obtain ⟨h₀, hg⟩ := even_gaussian_gain u
  have hle : Real.cosh u - 1 ≤ a ^ 2 * b ^ 2 * Real.exp (b / 2) :=
    hg.trans (mul_le_mul hs (Real.exp_le_exp.mpr hsmall)
      (Real.exp_pos _).le (mul_nonneg (sq_nonneg a) (sq_nonneg b)))
  have hbound : (Real.cosh u - 1) ^ 2 ≤
      (a ^ 2 * b ^ 2 * Real.exp (b / 2)) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self h₀ hle
  have hrad : radialFactor δ h * (Real.exp (b / 2)) ^ 2 =
      Real.exp (-b ^ 2 / 4 + b) := by
    unfold radialFactor
    rw [sq (Real.exp (b / 2)), ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [b]
    field_simp <;> ring
  have hent := two_mul_sub_sq_le_entropy_prod hx hy
  change (radialFactor δ h * (Real.cosh u - 1) * |x-y|)^2 ≤
    (radialFactor δ h * ((x+y)/2)) *
      (a^4 * momentWeight b * ((x-y) * Real.log (x/y)))
  rw [mul_pow, mul_pow, sq_abs]
  calc
    _ ≤ (radialFactor δ h) ^ 2 *
        (a ^ 2 * b ^ 2 * Real.exp (b / 2)) ^ 2 * (x-y) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)) (sq_nonneg _)
    _ = (radialFactor δ h * (a ^ 4 * momentWeight b) / 2) *
        (2 * (x-y) ^ 2) := by
      unfold momentWeight
      rw [← hrad]
      ring
    _ ≤ (radialFactor δ h * (a ^ 4 * momentWeight b) / 2) *
        ((x+y) * ((x-y) * Real.log (x/y))) := by
      apply mul_le_mul_of_nonneg_left hent
      unfold radialFactor momentWeight
      positivity
    _ = _ := by ring

end Kinetic
end
