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

theorem mean_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logMean x y = ∫ t : ℝ in (0:ℝ)..1,
      Real.exp (t * Real.log x + (1-t) * Real.log y) := by
  by_cases hxy : x = y
  · subst y
    have he (t : ℝ) :
        t * Real.log x + (1 - t) * Real.log x = Real.log x := by
      ring
    simp [logMean, he, Real.exp_log hx, intervalIntegral.integral_const]
  · have hlog : Real.log (x / y) ≠ 0 := by
      rw [Real.log_div hx.ne' hy.ne']
      exact sub_ne_zero.mpr (fun h =>
        hxy (Real.strictMonoOn_log.injOn hx hy h))
    let g : ℝ → ℝ := fun t => t * Real.log x + (1 - t) * Real.log y
    have hg (t : ℝ) : HasDerivAt g (Real.log (x / y)) t := by
      rw [Real.log_div hx.ne' hy.ne']
      have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hid
      rw [show Real.log x - Real.log y =
        1 * Real.log x + (0 - 1) * Real.log y by ring]
      exact (hid.mul_const (Real.log x)).add
        (hsub.mul_const (Real.log y))
    have hd (t : ℝ) :
        HasDerivAt (fun s : ℝ => Real.exp (g s) / Real.log (x / y))
          (Real.exp (g t)) t := by
      have hcancel (a : ℝ) :
          a * Real.log (x / y) / Real.log (x / y) = a :=
        (div_eq_iff hlog).2 rfl
      simpa only [hcancel] using (hg t).exp.div_const (Real.log (x / y))
    have hc : Continuous (fun t : ℝ => Real.exp (g t)) := by
      unfold g
      fun_prop
    change logMean x y = ∫ t : ℝ in (0:ℝ)..1, Real.exp (g t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable 0 1)]
    rw [← sub_div]
    simp [g, logMean, hxy, hx.ne', hy.ne', Real.exp_log hx, Real.exp_log hy]

end Kinetic
end
