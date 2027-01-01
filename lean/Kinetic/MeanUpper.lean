module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mean_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logMean x y ≤ (x+y)/2 := by
  by_cases hxy : x = y
  · subst y
    rw [logMean, if_pos rfl]
    linarith
  by_cases hz : x = 0 ∨ y = 0
  · rw [logMean, if_neg hxy, if_pos hz]
    positivity
  have hx' : 0 < x :=
    lt_of_le_of_ne hx (fun h => hz (Or.inl h.symm))
  have hy' : 0 < y :=
    lt_of_le_of_ne hy (fun h => hz (Or.inr h.symm))
  have hs : 0 < (x - y) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hbound : 2 * logMean x y * (x - y) ^ 2 ≤ (x + y) * (x - y) ^ 2 := by
    calc
      _ = logMean x y * (2 * (x - y) ^ 2) := by ring
      _ ≤ logMean x y * ((x + y) * ((x - y) * Real.log (x / y))) :=
        mul_le_mul_of_nonneg_left
          (two_mul_sub_sq_le_entropy_prod hx' hy') (mean_nonneg hx hy)
      _ = (x + y) * ((x - y) * (logMean x y * Real.log (x / y))) := by ring
      _ = (x + y) * (x - y) ^ 2 := by
        rw [mean_times_log hx' hy', sq]
  have h := le_of_mul_le_mul_right hbound hs
  linarith

theorem mean_scale {x y p : ℝ} (hp : 0 ≤ p) :
    logMean (p*x) (p*y) = p * logMean x y := by
  rcases hp.eq_or_lt with hp' | hp'
  · subst p
    simp [logMean]
  have hp0 : p ≠ 0 := hp'.ne'
  have hxy : p * x = p * y ↔ x = y :=
    ⟨fun h => mul_left_cancel₀ hp0 h, fun h => by rw [h]⟩
  simp only [logMean, hxy, mul_eq_zero, hp0, false_or,
    mul_div_mul_left x y hp0]
  split_ifs <;> ring

end Kinetic
end
