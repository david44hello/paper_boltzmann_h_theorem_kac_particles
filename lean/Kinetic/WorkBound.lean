module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeightedCS
public import Kinetic.WorkMeas
public import Kinetic.DissReal
public import Kinetic.MobilityMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem diss_real_log_square {x y b : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (diss b x y).toReal = b * logMean x y * (Real.log (y/x))^2 := by
  by_cases he : x = y
  · by_cases hz : y = 0
    · simp [diss, he, hz]
    · simp [diss, he, div_self hz]
  by_cases hb' : b = 0
  · simp [diss, hb']
  by_cases hx' : x = 0
  · subst x
    simp [diss, he, hb']
  by_cases hy' : y = 0
  · simp [diss, hb', hy', hx']
  have hxp := lt_of_le_of_ne hx (Ne.symm hx')
  have hyp := lt_of_le_of_ne hy (Ne.symm hy')
  have hlog : Real.log (y/x) = -Real.log (x/y) := by
    rw [Real.log_div hx' hy', Real.log_div hy' hx']
    ring
  simp only [diss, he, hb', hx', hy', or_self, ite_false, mul_assoc b (x-y)]
  rw [ENNReal.toReal_ofReal (mul_nonneg hb (j_nonneg hx hy)), hlog, neg_sq, sq,
    ← mul_assoc (b * logMean x y), mul_assoc b (logMean x y), mean_times_log hxp hyp, mul_assoc]

theorem pairing_square {x y b u : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : quadratic u (b * logMean x y) < ⊤) :
    (u * Real.log (y/x))^2 =
      (quadratic u (b * logMean x y)).toReal * (diss b x y).toReal := by
  rw [mul_pow, quadratic_finite_sq (mul_nonneg hb (mean_nonneg hx hy)) hf,
    diss_real_log_square hb hx hy]
  ring

theorem pairing_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x y u b : α → ℝ} (mx : Measurable x) (my : Measurable y) (mu : Measurable u)
    (mb : Measurable b) (hx : ∀ᵐ z ∂μ, 0 ≤ x z) (hy : ∀ᵐ z ∂μ, 0 ≤ y z)
    (hb : ∀ᵐ z ∂μ, 0 ≤ b z)
    (ha : (∫⁻ z, quadratic (u z) (b z * logMean (x z) (y z)) ∂μ) < ⊤)
    (hd : (∫⁻ z, diss (b z) (x z) (y z) ∂μ) < ⊤) :
    Integrable (fun z => u z * Real.log (y z / x z)) μ ∧
    (∫ z, |u z * Real.log (y z / x z)| ∂μ)^2 ≤
      (∫⁻ z, quadratic (u z) (b z * logMean (x z) (y z)) ∂μ).toReal *
      (∫⁻ z, diss (b z) (x z) (y z) ∂μ).toReal := by
  have ma := measurable_action_density mu (measurable_mobility mb mx my)
  have md := measurable_diss mb mx my
  have ha' := ae_lt_top ma ha.ne
  have hd' := ae_lt_top md hd.ne
  have hi := integrable_toReal_of_lintegral_ne_top ma.aemeasurable ha.ne
  have hj := integrable_toReal_of_lintegral_ne_top md.aemeasurable hd.ne
  rw [← integral_toReal ma.aemeasurable ha', ← integral_toReal md.aemeasurable hd']
  refine weak_change_integrable hi hj (ae_of_all μ fun _ => ENNReal.toReal_nonneg)
    (ae_of_all μ fun _ => ENNReal.toReal_nonneg) (mu.mul (my.div mx).log).aestronglyMeasurable ?_
  filter_upwards [ha', hx, hy, hb] with z hz hx' hy' hb'
  exact (pairing_square hb' hx' hy' hz).le

end Kinetic
end
