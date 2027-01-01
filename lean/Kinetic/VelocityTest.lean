module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

private theorem half_comp_identity (A B : Vel →L[ℝ] ℝ) :
    A.comp ((1/2 : ℝ) • ContinuousLinearMap.id ℝ Vel) +
      B.comp (-((1/2 : ℝ) • ContinuousLinearMap.id ℝ Vel)) = (1/2 : ℝ) • (A - B) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show A ((1/2 : ℝ) • v) + B (-((1/2 : ℝ) • v)) = (1/2 : ℝ) * (A v - B v)
  simp only [map_neg, map_smul, smul_eq_mul]
  ring

private theorem pairTest_hasFDerivAt {φ : Density} (hd : Differentiable ℝ φ) (c k : Vel) :
    HasFDerivAt (pairTest φ c)
      ((1/2 : ℝ) • (fderiv ℝ φ (c + (1/2 : ℝ) • k) - fderiv ℝ φ (c - (1/2 : ℝ) • k))) k := by
  have hL : HasFDerivAt (fun x : Vel => (1/2 : ℝ) • x)
      ((1/2 : ℝ) • ContinuousLinearMap.id ℝ Vel) k := by
    first
      | exact ((1/2 : ℝ) • ContinuousLinearMap.id ℝ Vel).hasFDerivAt
      | exact (hasFDerivAt_id k).const_smul (1/2 : ℝ)
  have h1 : HasFDerivAt (fun x : Vel => c + (1/2 : ℝ) • x)
      ((1/2 : ℝ) • ContinuousLinearMap.id ℝ Vel) k := hL.const_add c
  have h2 : HasFDerivAt (fun x : Vel => c - (1/2 : ℝ) • x)
      (-((1/2 : ℝ) • ContinuousLinearMap.id ℝ Vel)) k := hL.const_sub c
  have hA : HasFDerivAt φ (fderiv ℝ φ (c + (1/2 : ℝ) • k))
      ((fun x : Vel => c + (1/2 : ℝ) • x) k) := (hd (c + (1/2 : ℝ) • k)).hasFDerivAt
  have hB : HasFDerivAt φ (fderiv ℝ φ (c - (1/2 : ℝ) • k))
      ((fun x : Vel => c - (1/2 : ℝ) • x) k) := (hd (c - (1/2 : ℝ) • k)).hasFDerivAt
  have h3 := HasFDerivAt.comp (f := fun x : Vel => c + (1/2 : ℝ) • x) k hA h1
  have h4 := HasFDerivAt.comp (f := fun x : Vel => c - (1/2 : ℝ) • x) k hB h2
  have h5 := h3.add h4
  have h6 := h5.congr_fderiv
    (half_comp_identity (fderiv ℝ φ (c + (1/2 : ℝ) • k)) (fderiv ℝ φ (c - (1/2 : ℝ) • k)))
  exact h6

private theorem pairTest_deriv_bound {φ : Density} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (h2 : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x-y‖) (c x : Vel) {r : ℝ}
    (hx : ‖x‖ ≤ r) :
    ‖(1/2 : ℝ) • (fderiv ℝ φ (c + (1/2 : ℝ) • x) - fderiv ℝ φ (c - (1/2 : ℝ) • x))‖
      ≤ M * min r 1 := by
  have hdiff : (c + (1/2 : ℝ) • x) - (c - (1/2 : ℝ) • x) = x := by module
  have a1 := h2 (c + (1/2 : ℝ) • x) (c - (1/2 : ℝ) • x)
  rw [hdiff] at a1
  have a2 := norm_sub_le (fderiv ℝ φ (c + (1/2 : ℝ) • x)) (fderiv ℝ φ (c - (1/2 : ℝ) • x))
  have a3 := h1 (c + (1/2 : ℝ) • x)
  have a4 := h1 (c - (1/2 : ℝ) • x)
  have a5 : M * ‖x‖ ≤ M * r := mul_le_mul_of_nonneg_left hx hM
  have a6 : 0 ≤ M * r := mul_nonneg hM ((norm_nonneg x).trans hx)
  have a7 : ‖(1/2 : ℝ)‖ = 1/2 := by
    rw [Real.norm_eq_abs]
    exact abs_of_pos (by norm_num)
  rw [norm_smul, a7]
  rcases le_total r 1 with hr | hr
  · rw [min_eq_left hr]
    linarith
  · rw [min_eq_right hr]
    linarith

theorem velocity_jump_bound {φ : Density}
    (h : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (h2 : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x-y‖) (c k l : Vel) (he : ‖l‖ = ‖k‖) :
    |pairTest φ c l - pairTest φ c k| ≤ M * min ‖k‖ 1 * ‖l - k‖ := by
  have hd : Differentiable ℝ φ := h.differentiable (by simp)

  have hk : k ∈ Metric.closedBall (0 : Vel) ‖k‖ :=
    mem_closedBall_zero_iff.mpr le_rfl
  have hk' : l ∈ Metric.closedBall (0 : Vel) ‖k‖ :=
    mem_closedBall_zero_iff.mpr he.le
  have key : ‖pairTest φ c l - pairTest φ c k‖
      ≤ (M * min ‖k‖ 1) * ‖l - k‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := pairTest φ c)
      (f' := fun x : Vel =>
        (1/2 : ℝ) • (fderiv ℝ φ (c + (1/2 : ℝ) • x) - fderiv ℝ φ (c - (1/2 : ℝ) • x)))
      (s := Metric.closedBall (0 : Vel) ‖k‖)
      (fun x _ => (pairTest_hasFDerivAt hd c x).hasFDerivWithinAt)
      (fun x hx => pairTest_deriv_bound hM h1 h2 c x (mem_closedBall_zero_iff.mp hx))
      (convex_closedBall (0 : Vel) ‖k‖) hk hk'
  rw [Real.norm_eq_abs] at key
  exact key

end Kinetic
end
