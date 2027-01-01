module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem logMean_of_pos_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    logMean x y = (x - y) / Real.log (x / y) := by
  simp [logMean, hxy, hx.ne', hy.ne']

theorem mean_times_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logMean x y * Real.log (x/y) = x-y := by
  by_cases hxy : x = y
  · subst y
    simp [logMean, div_self hx.ne']
  · have hlog : Real.log (x / y) ≠ 0 := by
      rw [Real.log_div hx.ne' hy.ne']
      exact sub_ne_zero.mpr (fun h =>
        hxy (Real.strictMonoOn_log.injOn hx hy h))
    rw [logMean_of_pos_ne hx hy hxy, div_mul_cancel₀ _ hlog]

private theorem logMean_symm_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    logMean x y = logMean y x := by
  rw [logMean_of_pos_ne hx hy hxy, logMean_of_pos_ne hy hx hxy.symm,
    Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne',
    ← neg_sub x y, ← neg_sub (Real.log x) (Real.log y), neg_div_neg_eq]

private theorem logMean_ge_right {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    y ≤ logMean x y := by
  have hx : 0 < x := hy.trans hyx
  have hlog : 0 < Real.log (x / y) := by
    rw [Real.log_div hx.ne' hy.ne']
    exact sub_pos.mpr (Real.strictMonoOn_log hy hx hyx)
  rw [logMean_of_pos_ne hx hy hyx.ne']
  apply (le_div_iff₀ hlog).2
  calc
    y * Real.log (x / y) ≤ y * (x / y - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
    _ = x - y := by
      rw [mul_sub, mul_one, mul_comm y (x / y), div_mul_cancel₀ _ hy.ne']

theorem mean_ge_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y ≤ logMean x y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [min_eq_left hxy.le, logMean_symm_pos hx hy hxy.ne]
    exact logMean_ge_right hx hxy
  · subst y
    simp [logMean]
  · rw [min_eq_right hxy.le]
    exact logMean_ge_right hy hxy

theorem mean_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ logMean x y := by
  by_cases hxy : x = y
  · subst y
    simpa [logMean] using hx
  by_cases hz : x = 0 ∨ y = 0
  · rw [logMean, if_neg hxy, if_pos hz]
  · have hx' : 0 < x :=
      lt_of_le_of_ne hx (fun h => hz (Or.inl h.symm))
    have hy' : 0 < y :=
      lt_of_le_of_ne hy (fun h => hz (Or.inr h.symm))
    exact (le_min hx hy).trans (mean_ge_min hx' hy')

end Kinetic
end
