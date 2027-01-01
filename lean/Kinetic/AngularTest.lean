module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff
theorem tangent_norm (i : Fin 3) (k : Vel) : ‖tangent i k‖ ≤ ‖k‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [tangent, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

theorem testL_component {φ : Density} (h : ContDiff ℝ ∞ φ) (z : Pair) (i : Fin 3) :
    testL φ z i =
      ((fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) - fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2))
        (tangent i z.2)) / 2 := by
  let P := ContinuousLinearMap.fst ℝ Vel Vel
  let Q := (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ Vel Vel
  have d := h.differentiable (by simp)
  have ep := (d ((P+Q) z)).hasFDerivAt.comp z (P+Q).hasFDerivAt
  have em := (d ((P-Q) z)).hasFDerivAt.comp z (P-Q).hasFDerivAt
  change fderiv ℝ ((φ ∘ (P+Q)) + (φ ∘ (P-Q))) z (0, tangent i z.2) = _
  rw [(ep.add em).fderiv]
  simp [P,Q]
  ring

theorem testL_component_bound {φ : Density} (h : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ M)
    (hl : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M*‖x-y‖)
    (z : Pair) (i : Fin 3) : |testL φ z i| ≤ M*(‖z.2‖ * min ‖z.2‖ 1) := by
  rw [testL_component h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let x := z.1 + (1/2:ℝ) • z.2
  let y := z.1 - (1/2:ℝ) • z.2
  let D := fderiv ℝ φ x - fderiv ℝ φ y
  have e : x - y = z.2 := by unfold x y; module
  have hb : ‖D‖ ≤ 2*M*min ‖z.2‖ 1 := by
    rcases le_total ‖z.2‖ 1 with hk | hk
    · rw [min_eq_left hk]
      have h₁ := hl x y
      rw [e] at h₁
      exact h₁.trans (by nlinarith [mul_nonneg hM (norm_nonneg z.2)])
    · rw [min_eq_right hk,mul_one,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hd x) (hd y))
  have he := (D.le_opNorm (tangent i z.2)).trans
    (mul_le_mul hb (tangent_norm i z.2) (norm_nonneg _) (le_trans (norm_nonneg _) hb))
  rw [Real.norm_eq_abs] at he
  change |D (tangent i z.2)| / 2 ≤ _
  linarith only [he]

end Kinetic
end
