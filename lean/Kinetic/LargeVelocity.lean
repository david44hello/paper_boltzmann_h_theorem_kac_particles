module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CollisionSymmetry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem large_term_bound {γ : ℝ} (hγ : γ ≤ 0) (b : ℝ → ℝ) (f : Path)
    (p : ℝ × Collision) (hf : Admissible (f p.1)) (hk : 1 < ‖p.2.1.2‖)
    {x C : ℝ} (hC : 0 ≤ C) (hx : |x| ≤ C * impact p.2 ^ 2 * ‖p.2.1.2‖^2) :
    ‖rateAt (power γ b) p.2 * incoming (f p.1) p.2 * x‖ ≤ C * collisionBudget b f p := by
  have hi : 0 ≤ incoming (f p.1) p.2 := mul_nonneg (hf.2.1 _) (hf.2.1 _)
  have hr : 0 ≤ rateAt (power γ b) p.2 :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
  have he : rateAt (power γ b) p.2 ≤ max 0 (b (impact p.2)) :=
    mul_le_of_le_one_left (le_max_left _ _) (Real.rpow_le_one_of_one_le_of_nonpos hk.le hγ)
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg hr hi),Real.norm_eq_abs]
  have hl := hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (mul_nonneg hC (sq_nonneg _)))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he hi) hl (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold collisionBudget impactCost pairBudget
  change _ = C * (_ * ((1+‖p.2.1.2‖^2) * incoming (f p.1) p.2))
  ring

theorem largeTerm_incoming_bound {γ : ℝ} (hγ : γ ≤ 0) (b : ℝ → ℝ) (f : Path)
    (p : ℝ × Collision) (hf : Admissible (f p.1)) {r : ℝ} (hr : 0 < r)
    {φ : Density} {M : ℝ} (h : IsTest φ) (hM : 0 ≤ M) (hb : GradientBound φ M) :
    ‖(largeSet r).indicator (incomingTerm γ b f φ) p‖ ≤ (M/r) * collisionBudget b f p := by
  by_cases hp : p ∈ largeSet r
  · rw [indicator_of_mem hp]
    refine large_term_bound hγ b f p hf hp.1 (by positivity) ((impact_jump_bound h hM hb _).trans ?_)
    have hn : r ≤ impact p.2 := hp.2
    have he := mul_le_mul_of_nonneg_left hn (hr.le.trans hn)
    rw [← mul_assoc M,div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mpr ?_) (sq_nonneg _)
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left he hM
  rw [indicator_of_notMem hp,norm_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (impactCost_nonneg _ _)
    (mul_nonneg (by positivity) (binary_nonneg hf.2.1 _)))

theorem largeTerm_axial_bound {γ : ℝ} (hγ : γ ≤ 0) (b : ℝ → ℝ) (f : Path)
    (p : ℝ × Collision) (hf : Admissible (f p.1)) {φ : Density} {M : ℝ}
    (h : IsTest φ) (hM : 0 ≤ M) (hb : GradientBound φ M) :
    ‖(largeSet 0).indicator (axialTerm γ b f φ) p‖ ≤ 3*M * collisionBudget b f p := by
  by_cases hp : p ∈ largeSet 0
  · rw [indicator_of_mem hp]
    exact large_term_bound hγ b f p hf hp.1 (by positivity) (axialJump_bound h hM hb _)
  rw [indicator_of_notMem hp,norm_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (impactCost_nonneg _ _)
    (mul_nonneg (by positivity) (binary_nonneg hf.2.1 _)))

end Kinetic
end
