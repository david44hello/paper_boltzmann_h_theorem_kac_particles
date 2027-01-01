module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Current
public import Kinetic.LogMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem polar_finite (u w l : ℝ) (hw : 0 < w) :
    2 * ENNReal.ofReal (u * l) + quadratic (u - w * l) w =
      quadratic u w + ENNReal.ofReal (w * l * l) +
        2 * ENNReal.ofReal (-u * l) := by
  have hq (a : ℝ) : quadratic a w = ENNReal.ofReal (a ^ 2 / w) := by
    by_cases ha : a = 0
    · simp [quadratic, ha]
    · simp [quadratic, ha, hw.ne']
  have hu : 0 ≤ u ^ 2 / w :=
    div_nonneg (sq_nonneg _) hw.le
  have hr : 0 ≤ (u - w * l) ^ 2 / w :=
    div_nonneg (sq_nonneg _) hw.le
  have hd : 0 ≤ w * l * l := by
    rw [mul_assoc]
    exact mul_nonneg hw.le (mul_self_nonneg _)
  rw [hq (u - w * l), hq u, neg_mul, ← ENNReal.ofReal_add hu hd]
  rcases le_total 0 (u * l) with h | h
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),
        mul_zero, add_zero, two_mul,
        ← ENNReal.ofReal_add h h,
        ← ENNReal.ofReal_add (add_nonneg h h) hr]
    apply congrArg ENNReal.ofReal
    field_simp <;> ring
  · have hn : 0 ≤ -(u * l) := neg_nonneg.mpr h
    rw [ENNReal.ofReal_eq_zero.mpr h,
        mul_zero, zero_add, two_mul,
        ← ENNReal.ofReal_add hn hn,
        ← ENNReal.ofReal_add (add_nonneg hu hd) (add_nonneg hn hn)]
    apply congrArg ENNReal.ofReal
    field_simp <;> ring

theorem polar_drop {u b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * logWork u x y + quadratic (u - b * (x-y)) (b * logMean x y) =
      quadratic u (b * logMean x y) + diss b x y + 2 * logWork (-u) x y := by
  by_cases hb0 : b = 0
  · subst b
    by_cases hu : u = 0
    · simp [hu, logWork, quadratic, diss]
    · simp [hu, quadratic, diss]
  by_cases hxy : x = y
  · subst y
    simp [logWork, diss]
  by_cases hz : x = 0 ∨ y = 0
  · have hd : diss b x y = ⊤ := by
      rw [diss, if_neg (not_or.mpr ⟨hb0, hxy⟩), if_pos hz]
    have hw : b * logMean x y = 0 := by
      rw [logMean, if_neg hxy, if_pos hz, mul_zero]
    rw [hd, hw]
    by_cases hu : u = b * (x - y)
    · subst u
      have hwork : logWork (b * (x - y)) x y = ⊤ :=
        (natural_work b x y hb hx hy).1.trans hd
      simp [hwork, two_mul]
    · have hr : quadratic (u - b * (x - y)) 0 = ⊤ := by
        rw [quadratic, if_neg (sub_ne_zero.mpr hu), if_pos rfl]
      simp [hr]
  obtain ⟨hx0, hy0⟩ := not_or.mp hz
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hw : 0 < b * logMean x y :=
    mul_pos hb' (lt_of_lt_of_le (lt_min hx' hy') (mean_ge_min hx' hy'))
  have hn : b * logMean x y * Real.log (x / y) = b * (x - y) := by
    rw [mul_assoc, mean_times_log hx' hy']
  have hwork (a : ℝ) :
      logWork a x y = ENNReal.ofReal (a * Real.log (x / y)) := by
    by_cases ha : a = 0
    · simp [logWork, ha]
    · simp [logWork, ha, hxy, hx0, hy0]
  rw [hwork u, hwork (-u), diss, if_neg (not_or.mpr ⟨hb0, hxy⟩),
      if_neg hz, ← hn]
  exact polar_finite u (b * logMean x y) (Real.log (x / y)) hw

end Kinetic
end
