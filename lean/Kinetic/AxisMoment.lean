module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mean_deflection {q : ℝ} (hq : 0 ≤ q) :
    ((∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (q*(1-u^2))) / 2) =
      ENNReal.ofReal ((2/3:ℝ) * q) := by
  have hcont : Continuous (fun u : ℝ => q*(1-u^2)) := by fun_prop
  have hint : IntegrableOn (fun u : ℝ => q*(1-u^2)) (Ioo (-1:ℝ) 1) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] (fun u : ℝ => q*(1-u^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have h2 : 0 < 1 + u := by linarith [hu.1]
    have h3 : 0 ≤ 1 - u^2 := by nlinarith [mul_pos h1 h2]
    exact mul_nonneg hq h3
  have hd : ∀ u ∈ uIcc (-1:ℝ) 1,
      HasDerivAt (fun u : ℝ => q*(u-u^3/3)) (q*(1-u^2)) u := by
    intro u _
    have h := ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 3)).const_mul q
    exact h.congr_deriv (by
      first
        | (push_cast; ring)
        | norm_num
        | (norm_num; ring))
  have hval : ∫ u in Ioo (-1:ℝ) 1, q*(1-u^2) = (4/3:ℝ) * q := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    show q*((1:ℝ)-1^3/3) - q*((-1:ℝ)-(-1)^3/3) = (4/3:ℝ) * q
    ring
  have hlin : ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (q*(1-u^2)) =
      ENNReal.ofReal ((4/3:ℝ) * q) := by
    rw [← hval]
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [hlin, h2, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

end Kinetic
end
