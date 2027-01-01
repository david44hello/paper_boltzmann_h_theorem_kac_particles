module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem natural_action (b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    quadratic (b * (x-y)) (b * logMean x y) = diss b x y := by
  by_cases hb : b = 0
  · simp [hb, quadratic, diss]
  by_cases he : x = y
  · simp [he, quadratic, diss]
  have hu := mul_ne_zero hb (sub_ne_zero.mpr he)
  by_cases hx0 : x = 0
  · rw [quadratic, if_neg hu, logMean, if_neg he, if_pos (Or.inl hx0), mul_zero,
      if_pos rfl, diss, if_neg (not_or.mpr ⟨hb, he⟩), if_pos (Or.inl hx0)]
  by_cases hy0 : y = 0
  · rw [quadratic, if_neg hu, logMean, if_neg he, if_pos (Or.inr hy0), mul_zero,
      if_pos rfl, diss, if_neg (not_or.mpr ⟨hb, he⟩), if_pos (Or.inr hy0)]
  have hl : Real.log (x/y) ≠ 0 := by
    rw [Real.log_div hx0 hy0]
    exact sub_ne_zero.mpr (Real.strictMonoOn_log.injOn.ne
      (lt_of_le_of_ne hx (Ne.symm hx0)) (lt_of_le_of_ne hy (Ne.symm hy0)) he)
  have hw : b * ((x-y) / Real.log (x/y)) ≠ 0 :=
    mul_ne_zero hb (div_ne_zero (sub_ne_zero.mpr he) hl)
  simp only [quadratic, logMean, diss, hu, he, hb, hx0, hy0, hw, or_self, ite_false]
  congr 1
  have hxy := sub_ne_zero.mpr he
  field_simp

theorem natural_work (b x y : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logWork (b*(x-y)) x y = diss b x y ∧ logWork (-(b*(x-y))) x y = 0 := by
  rcases hb.eq_or_lt with h|hb
  · simp [← h, logWork, diss]
  by_cases he : x = y
  · simp [he, logWork, diss]
  have hu := mul_ne_zero hb.ne' (sub_ne_zero.mpr he)
  simp only [logWork, diss, he, hu, neg_ne_zero.mpr hu, hb.ne', or_self, ite_false]
  rcases hx.eq_or_lt with h|hx
  · have hp : 0 < y := lt_of_le_of_ne hy (h.trans_ne he)
    subst x
    simp [hp.ne', mul_pos hb hp, not_lt_of_ge (mul_pos hb hp).le]
  rcases hy.eq_or_lt with h|hy
  · subst y
    simp [hx.ne', mul_pos hb hx, not_lt_of_ge (mul_pos hb hx).le]
  have hn : 0 ≤ b * (x-y) * Real.log (x/y) := by
    rcases le_total x y with hl|hl
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hl))
        (Real.log_nonpos (by positivity) ((div_le_one hy).mpr hl))
    · exact mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hl))
        (Real.log_nonneg ((one_le_div hy).mpr hl))
  simp [hx.ne', hy.ne', neg_mul, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hn)]

theorem action_naturalFlux (B : Kernel) (f : Path) (t : ℝ) (hf : ∀ v, 0 ≤ f t v) :
    actionB B (f t) (naturalFlux B f t) = productionB B (f t) := by
  unfold actionB productionB
  congr 1
  apply lintegral_congr
  intro z
  exact natural_action _ _ _ (mul_nonneg (hf _) (hf _)) (mul_nonneg (hf _) (hf _))

end Kinetic
end
