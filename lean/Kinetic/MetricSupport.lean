module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MeanUpper
public import Kinetic.MeanSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def Majorizes (a b : ℝ) := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → logMean x y ≤ a*x+b*y

theorem mean_zero (x : ℝ) : logMean 0 x = 0 ∧ logMean x 0 = 0 := by
  by_cases h : x = 0
  · simp [h,logMean]
  · simp [logMean,h,Ne.symm h]

theorem majorizer_axis {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) :
    ∃ a b, Majorizes a b ∧ b*y < r := by
  let c := (y+1)/r
  have hc : 0 < c := by unfold c; positivity
  have he := Real.exp_pos (-c)
  have hl : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  obtain ⟨a,b,hab,h⟩ := mean_support he one_pos
  have ha := h 1 0 one_pos.le le_rfl
  rw [(mean_zero _).2,mul_zero,mul_one,add_zero] at ha
  have hu : b ≤ 1/c := by
    have hh : logMean (Real.exp (-c)) 1 ≤ 1/c := by
      rw [logMean,ite_eq_right hl.ne,ite_eq_right (not_or.mpr ⟨he.ne',one_ne_zero⟩),
        div_one,Real.log_exp,div_neg,← neg_div,div_le_div_iff_of_pos_right hc]
      linarith
    rw [hab,mul_one] at hh
    exact le_trans (le_add_of_nonneg_left (mul_nonneg ha he.le)) hh
  refine ⟨a,b,h,(mul_le_mul_of_nonneg_right hu hy).trans_lt ?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hc]
  unfold c
  rw [mul_div_cancel₀ _ hr.ne']
  linarith

theorem majorizer {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : logMean x y < r) :
    ∃ a b, Majorizes a b ∧ a*x+b*y < r := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    rw [(mean_zero _).1] at hr
    obtain ⟨a,b,h,hl⟩ := majorizer_axis hy hr
    exact ⟨a,b,h,by simpa using hl⟩
  rcases hy.eq_or_lt with hy|hy
  · subst y
    rw [(mean_zero _).2] at hr
    obtain ⟨a,b,h,hl⟩ := majorizer_axis hx.le hr
    refine ⟨b,a,?_,by simpa using hl⟩
    intro u v hu hv
    rw [add_comm]
    have he : logMean u v = logMean v u := by
      rcases hu.eq_or_lt with hu|hu
      · subst u
        rw [(mean_zero _).1,(mean_zero _).2]
      rcases hv.eq_or_lt with hv|hv
      · subst v
        rw [(mean_zero _).1,(mean_zero _).2]
      by_cases e : u = v
      · rw [e]
      rw [logMean,logMean,ite_eq_right e,ite_eq_right (Ne.symm e),
        ite_eq_right (not_or.mpr ⟨hu.ne',hv.ne'⟩),ite_eq_right (not_or.mpr ⟨hv.ne',hu.ne'⟩),
        Real.log_div hu.ne' hv.ne',Real.log_div hv.ne' hu.ne',
        ← neg_sub u v, ← neg_sub (Real.log u) (Real.log v), neg_div_neg_eq]
    rw [he]
    exact h v u hv hu
  obtain ⟨a,b,he,h⟩ := mean_support hx hy
  exact ⟨a,b,h,he.symm.trans_lt hr⟩

end Transport

end Kinetic
end
