module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/- Adapted from Dave Goel, BoltzmannRelaxation.Proofs.Elementary, entropy inequalities. -/
/-- Elementary inequality `2(x - 1) / (x + 1) ≤ log x` for `x ≥ 1` (used in Lemma 3.2 / `lem:K`). -/
theorem two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hg1 : g 1 = 0 := by simp [g]
  suffices hmono : MonotoneOn g (Ici 1) by
    have := hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) hx hx
    linarith [hg1]
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [mem_Ici.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ici.mp ht]
    exact ((Real.continuousAt_log ht0).sub
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) ht1)).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := by linarith [mem_Ioi.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.mp ht]
    exact ((Real.differentiableAt_log ht0).sub
      (((differentiableAt_id.sub_const 1).const_mul 2).div
        (differentiableAt_id.add_const 1) ht1)).differentiableWithinAt
  · intro t ht
    have ht' : 1 < t := by simpa [interior_Ici] using ht
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht0
    have hd2 : HasDerivAt (fun s : ℝ => 2 * (s - 1) / (s + 1)) (4 / (t + 1) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
      convert hnum.div hden ht1 using 1
      ring
    have hdg : HasDerivAt g (t⁻¹ - 4 / (t + 1) ^ 2) t := hd1.sub hd2
    rw [hdg.deriv]
    have hpos : 0 < t * (t + 1) ^ 2 := by positivity
    have heq : t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp
      ring
    rw [heq]
    positivity

/-- **Lemma 3.2 (`lem:K`) algebraic inequality:**
For `a, b > 0`, `2 (a - b)² ≤ (a + b) (a - b) log(a / b)`. -/
theorem two_mul_sub_sq_le_entropy_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 ≤ (a + b) * ((a - b) * Real.log (a / b)) := by
  rcases le_total b a with hba | hab
  · have hx : 1 ≤ a / b := (one_le_div hb).mpr hba
    have hlog := two_mul_sub_div_add_le_log hx
    have hfrac : 2 * (a / b - 1) / (a / b + 1) = 2 * (a - b) / (a + b) := by
      field_simp
    rw [hfrac] at hlog
    have hmul : 2 * (a - b) ≤ (a + b) * Real.log (a / b) :=
      (div_le_iff₀ (by linarith)).mp hlog |>.trans_eq (mul_comm _ _)
    have hdiff : 0 ≤ a - b := by linarith
    nlinarith
  · have hx : 1 ≤ b / a := (one_le_div ha).mpr hab
    have hlog := two_mul_sub_div_add_le_log hx
    have hfrac : 2 * (b / a - 1) / (b / a + 1) = 2 * (b - a) / (a + b) := by
      field_simp
      ring
    rw [hfrac] at hlog
    have hmul : 2 * (b - a) ≤ (a + b) * Real.log (b / a) :=
      (div_le_iff₀ (by linarith)).mp hlog |>.trans_eq (mul_comm _ _)
    have hlogneg : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha), Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
      ring
    rw [hlogneg] at hmul
    have hdiff : 0 ≤ b - a := by linarith
    nlinarith

end Kinetic
end
