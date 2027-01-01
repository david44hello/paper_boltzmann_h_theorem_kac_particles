module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem entropy_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p f : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable p μ) (h1 : (∫ x, p x ∂μ) = 1)
    (hj : Integrable (fun x => p x*f x) μ)
    (hk : Integrable (fun x => p x*(f x*Real.log (f x))) μ) :
    (∫ x, p x*f x ∂μ) * Real.log (∫ x, p x*f x ∂μ) ≤
      ∫ x, p x*(f x*Real.log (f x)) ∂μ := by
  have hnn : (0 : α → ℝ) ≤ fun x => p x * f x := fun x => mul_nonneg (hp x) (hf x)
  have hm0 : 0 ≤ ∫ x, p x * f x ∂μ := integral_nonneg hnn
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (∫ x, p x * f x ∂μ) = m := ⟨_, rfl⟩
  rw [hm] at hm0 ⊢
  rcases hm0.eq_or_lt with h0 | hpos
  · have hz : (fun x => p x * f x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hj).1 (hm.trans h0.symm)
    have hr : (∫ x, p x * (f x * Real.log (f x)) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      have hx' : p x * f x = 0 := hx
      show p x * (f x * Real.log (f x)) = 0
      rw [← mul_assoc, hx', zero_mul]
    have hl : m * Real.log m = 0 := by
      rw [← h0, zero_mul]
    exact (hl.trans hr.symm).le
  · have key : ∀ x, (1 + Real.log m) * (p x * f x) - m * p x ≤
        p x * (f x * Real.log (f x)) := by
      intro x
      have hb : (1 + Real.log m) * f x - m ≤ f x * Real.log (f x) := by
        rcases (hf x).eq_or_lt with hx | hx
        · rw [← hx, mul_zero, zero_mul]
          linarith
        · have hne : f x ≠ 0 := hx.ne'
          have h := Real.log_le_sub_one_of_pos (div_pos hpos hx)
          rw [Real.log_div hpos.ne' hne] at h
          have e : m / f x * f x = m := by field_simp
          generalize m / f x = q at h e
          have h2 := mul_le_mul_of_nonneg_left h hx.le
          nlinarith [h2, e]
      have h3 := mul_le_mul_of_nonneg_left hb (hp x)
      nlinarith [h3]
    have ha : Integrable (fun x => (1 + Real.log m) * (p x * f x)) μ :=
      hj.const_mul (1 + Real.log m)
    have hc : Integrable (fun x => m * p x) μ := hi.const_mul m
    have hI : (∫ x, ((1 + Real.log m) * (p x * f x) - m * p x) ∂μ) ≤
        ∫ x, p x * (f x * Real.log (f x)) ∂μ :=
      integral_mono (ha.sub hc) hk (fun x => key x)
    have hs : (∫ x, ((1 + Real.log m) * (p x * f x) - m * p x) ∂μ) =
        (1 + Real.log m) * m - m := by
      rw [integral_sub ha hc, integral_const_mul, integral_const_mul, hm, h1, mul_one]
    rw [hs] at hI
    nlinarith [hI]

end Kinetic
end
