module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem slope_squared_limit {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ} {v : ℝ} (hf : f 0 = x)
    (hd : HasDerivAt f v 0) (b : ℝ) :
    Tendsto (fun t : ℝ => (b * (x - f t) * Real.log (x / f t)) / t^2)
      (𝓝[>] 0) (𝓝 (b * (v^2 / x))) := by
  have hlog : HasDerivAt (fun t => Real.log (f t)) (v / x) 0 := by
    have h1 : HasDerivAt Real.log x⁻¹ (f 0) := by
      rw [hf]
      exact Real.hasDerivAt_log (ne_of_gt hx)
    have h2 : HasDerivAt (fun t => Real.log (f t)) (x⁻¹ * v) 0 := h1.comp 0 hd
    have hmul : x⁻¹ * v = v / x := by
      rw [div_eq_mul_inv, mul_comm]
    rw [← hmul]
    exact h2
  have hf_slope : Tendsto (fun t : ℝ => t⁻¹ * (f t - x)) (𝓝[>] 0) (𝓝 v) := by
    simpa [hf] using hd.tendsto_slope_zero_right
  have hlog_slope :
      Tendsto (fun t : ℝ => t⁻¹ * (Real.log (f t) - Real.log x)) (𝓝[>] 0) (𝓝 (v / x)) := by
    simpa [hf] using hlog.tendsto_slope_zero_right
  have hprod :
      Tendsto
        (fun t : ℝ => b * ((t⁻¹ * (f t - x)) * (t⁻¹ * (Real.log (f t) - Real.log x))))
        (𝓝[>] 0) (𝓝 (b * (v ^ 2 / x))) := by
    have hlim : b * (v * (v / x)) = b * (v ^ 2 / x) := by
      simp only [div_eq_mul_inv]
      ring
    rw [← hlim]
    exact (hf_slope.mul hlog_slope).const_mul b
  have hcont : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    rw [← hf]
    exact hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t :=
    hcont.eventually (eventually_gt_nhds hx)
  refine hprod.congr' (hpos.mono fun t ht => ?_)
  dsimp only
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt ht), div_eq_mul_inv, sq, mul_inv_rev]
  ring

end Kinetic
end
