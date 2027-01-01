module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- A real estimate is needed only when the extended majorant has finite integral. -/
theorem bound_of_finite_cost {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A C : ℝ} {d : α → ℝ} (hc : 0 < C)
    (hd : Measurable d) (hp : ∀ᵐ z ∂μ, 0 ≤ d z)
    (h : Integrable d μ → A ≤ C * ∫ z, d z ∂μ) :
    ENNReal.ofReal A ≤ ∫⁻ z, ENNReal.ofReal (C * d z) ∂μ := by
  by_cases htop : (∫⁻ z, ENNReal.ofReal (C * d z) ∂μ) = ⊤
  · rw [htop]
    exact le_top
  have hc' : ∀ᵐ z ∂μ, 0 ≤ C * d z := hp.mono fun _ hz => mul_nonneg hc.le hz
  have hi : Integrable (fun z => C * d z) μ := by
    refine ⟨(measurable_const.mul hd).aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖C * d z‖ₑ ∂μ) < ⊤
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (lt_top_iff_ne_top.mpr htop)
    filter_upwards [hc'] with z hz
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz]
  have hi' : Integrable d μ := by
    refine (hi.const_mul C⁻¹).congr ?_
    filter_upwards with z
    exact inv_mul_cancel_left₀ hc.ne' (d z)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hc', integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (h hi')

/-- The Gaussian kernel with relative scale s and relative displacement y. -/
def gaussianKernel (δ s : ℝ) (y : Pair → Vel) (x z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (gCenter δ (x.1-z.1)) * ENNReal.ofReal (gRel s (x.2-y z))

theorem measurable_gaussianKernel {δ s : ℝ} {y : Pair → Vel} (hy : Measurable y) :
    Measurable (Function.uncurry (gaussianKernel δ s y)) := by
  unfold Function.uncurry gaussianKernel gCenter gRel
  fun_prop

/-- A two-sided comparison with the singular potential away from the diagonal. -/
structure PowerWeight (a B : ℝ) (w : Vel → ℝ) : Prop where
  measurable : Measurable w
  one_le : 1 ≤ B
  lower : ∀ k, 0 < ‖k‖ → ‖k‖ ^ (-a) ≤ B * w k
  upper : ∀ k, 0 < ‖k‖ → w k ≤ B * ‖k‖ ^ (-a)

theorem PowerWeight.pos {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    {k : Vel} (hk : 0 < ‖k‖) : 0 < w k := by
  have h := lt_of_lt_of_le (Real.rpow_pos_of_pos hk _) (hw.lower k hk)
  exact pos_of_mul_pos_right h (zero_le_one.trans hw.one_le)

end Kinetic
end
