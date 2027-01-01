module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem integrate_support {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ F x) (hq : ∀ᵐ x ∂μ, 0 ≤ G x)
    {m : ℝ → ℝ → ℝ} (hm : AEStronglyMeasurable (fun z => m (F z) (G z)) μ)
    (hm0 : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ m x y)
    {A B : ℝ} (ha : ∀ x y, 0 ≤ x → 0 ≤ y → m x y ≤ A*x+B*y)
    (hb : m (∫ z, F z ∂μ) (∫ z, G z ∂μ) = A*(∫ z, F z ∂μ) + B*(∫ z, G z ∂μ)) :
    Integrable (fun z => m (F z) (G z)) μ ∧
    (∫ z, m (F z) (G z) ∂μ) ≤ m (∫ z, F z ∂μ) (∫ z, G z ∂μ) := by
  have hlin : Integrable (fun z => A * F z + B * G z) μ :=
    (hf.const_mul A).add (hg.const_mul B)
  have hle : ∀ᵐ z ∂μ, m (F z) (G z) ≤ A * F z + B * G z := by
    filter_upwards [hp, hq] with z hzF hzG
    exact ha _ _ hzF hzG
  have hi : Integrable (fun z => m (F z) (G z)) μ := by
    apply hlin.mono' hm
    filter_upwards [hp, hq, hle] with z hzF hzG hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hm0 _ _ hzF hzG)]
    exact hz
  refine ⟨hi, ?_⟩
  calc
    (∫ z, m (F z) (G z) ∂μ) ≤ ∫ z, A * F z + B * G z ∂μ :=
      integral_mono_ae hi hlin hle
    _ = A * (∫ z, F z ∂μ) + B * (∫ z, G z ∂μ) := by
      rw [integral_add (hf.const_mul A) (hg.const_mul B),
        integral_const_mul, integral_const_mul]
    _ = m (∫ z, F z ∂μ) (∫ z, G z ∂μ) := hb.symm

end Kinetic
end
