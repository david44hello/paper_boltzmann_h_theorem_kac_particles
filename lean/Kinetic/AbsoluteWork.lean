module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WorkBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma sqrt_square (x : ℝ≥0∞) :
    (x ^ 2) ^ (1/2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem root_product_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A D : α → ℝ≥0∞} (ha : Measurable A) (hd : Measurable D) :
    (∫⁻ z, (A z * D z) ^ (1/2 : ℝ) ∂μ) ≤
      ((∫⁻ z, A z ∂μ) * (∫⁻ z, D z ∂μ)) ^ (1/2 : ℝ) := by
  have hh : Real.HolderConjugate 2 2 := by
    have h := Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 2)
    norm_num [Real.conjExponent] at h
    exact h
  have ma : Measurable (fun z => (A z) ^ (1/2 : ℝ)) := ha.pow_const _
  have md : Measurable (fun z => (D z) ^ (1/2 : ℝ)) := hd.pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh ma.aemeasurable md.aemeasurable
  have hsq (x : ℝ≥0∞) : (x ^ (1/2:ℝ)) ^ (2:ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), hsq,
    Pi.mul_apply] using h

theorem point_work_le {x y u b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hf : quadratic u (b * logMean x y) < ⊤) :
    logWork u x y ≤ (quadratic u (b * logMean x y) * diss b x y) ^ (1/2 : ℝ) ∧
    logWork (-u) x y ≤ (quadratic u (b * logMean x y) * diss b x y) ^ (1/2 : ℝ) := by
  by_cases h : u = 0
  · simp [h, logWork]
  by_cases he : x = y
  · simp [he, logWork]
  have hn : x ≠ 0 ∧ y ≠ 0 := by
    by_contra! hz
    have hv : x = 0 ∨ y = 0 := or_iff_not_imp_left.mpr hz
    simp [quadratic, logMean, h, he, hv] at hf
  have hlog : Real.log (x/y) = -Real.log (y/x) := by
    rw [Real.log_div hn.1 hn.2, Real.log_div hn.2 hn.1]
    ring
  have hp := pairing_square hb hx hy hf
  have hc : ENNReal.ofReal |u * Real.log (y/x)| ≤
      (quadratic u (b * logMean x y) * diss b x y) ^ (1/2 : ℝ) := by
    rw [← sqrt_square (ENNReal.ofReal _)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hp,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  simp only [logWork, h, neg_eq_zero, he, hn.1, hn.2, or_self, ite_false, hlog,
    mul_neg, neg_mul, neg_neg]
  exact ⟨(ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans hc,
    (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hc⟩

theorem root_scale {x y : ℝ≥0∞} :
    (x * y) ^ (1/2 : ℝ) / 4 = (x / 4 * (y / 4)) ^ (1/2 : ℝ) := by
  rw [div_eq_mul_inv _ (4 : ℝ≥0∞), div_eq_mul_inv x 4, div_eq_mul_inv y 4, mul_mul_mul_comm x,
    ← pow_two, ENNReal.mul_rpow_of_nonneg (x*y) _ (by norm_num : (0:ℝ) ≤ 1/2), sqrt_square]

end Kinetic
end
