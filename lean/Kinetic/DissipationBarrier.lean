module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.EntropyBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem flux_sq_control {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : diss b x y < ⊤) :
    2 * (b * (x-y))^2 ≤ b * (x+y) * (diss b x y).toReal := by
  by_cases ht : b = 0 ∨ x = y
  · rcases ht with hb0 | hxy
    · subst b
      simp [diss]
    · subst x
      simp [diss]
  unfold diss at h ⊢
  rw [if_neg ht] at h ⊢
  by_cases hz : x = 0 ∨ y = 0
  · rw [if_pos hz] at h
    exact (lt_irrefl _ h).elim
  rw [if_neg hz]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm (fun hx0 => hz (Or.inl hx0)))
  have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm (fun hy0 => hz (Or.inr hy0)))
  have hlog : 0 ≤ (x - y) * Real.log (x / y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
        (Real.log_nonpos (div_nonneg hx hy) ((div_le_one hy').mpr hxy))
    · exact mul_nonneg (sub_nonneg.mpr hyx)
        (Real.log_nonneg ((one_le_div hy').mpr hyx))
  have hd : 0 ≤ b * (x - y) * Real.log (x / y) := by
    rw [mul_assoc]
    exact mul_nonneg hb hlog
  rw [ENNReal.toReal_ofReal hd]
  calc
    2 * (b * (x - y)) ^ 2 = b ^ 2 * (2 * (x - y) ^ 2) := by ring
    _ ≤ b ^ 2 * ((x + y) * ((x - y) * Real.log (x / y))) :=
      mul_le_mul_of_nonneg_left (two_mul_sub_sq_le_entropy_prod hx' hy')
        (sq_nonneg b)
    _ = b * (x + y) * (b * (x - y) * Real.log (x / y)) := by ring

end Kinetic
end
