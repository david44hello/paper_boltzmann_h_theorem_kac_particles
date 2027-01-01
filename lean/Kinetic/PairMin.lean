module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem pair_min {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {F G : α → ℝ} {C : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ)
    (hg : ∀ n, Integrable (g n) μ) (hG : Integrable G μ)
    (hg₀ : ∀ z, 0 ≤ G z) (hc : 0 ≤ C)
    (hzero : ∀ᵐ z ∂μ, G z = 0 → F z = 0)
    (hl : ∀ᵐ z ∂μ, G z ≠ 0 → Tendsto (fun n => f n z) atTop (𝓝 (F z))) :
    Tendsto (fun n => ∫ z, min |f n z - F z| (C * G z + |F z|) ∂μ) atTop (𝓝 0) := by
  have hdom : Integrable (fun z => C * G z + |F z|) μ :=
    (hG.const_mul C).add hF.abs
  have hdom_nonneg : ∀ z, 0 ≤ C * G z + |F z| := fun z =>
    add_nonneg (mul_nonneg hc (hg₀ z)) (abs_nonneg _)
  have hmin_nonneg : ∀ n z, 0 ≤ min |f n z - F z| (C * G z + |F z|) := fun n z =>
    le_min (abs_nonneg _) (hdom_nonneg z)
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun z => min |f n z - F z| (C * G z + |F z|)) μ := by
    intro n
    have h1 : Integrable (fun z => |f n z - F z|) μ := ((hf n).sub hF).abs
    exact (h1.aestronglyMeasurable.aemeasurable.min
      hdom.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ z ∂μ,
      ‖min |f n z - F z| (C * G z + |F z|)‖ ≤ C * G z + |F z| := by
    intro n
    refine Filter.Eventually.of_forall (fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hmin_nonneg n z)]
    exact min_le_right _ _
  have hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => min |f n z - F z| (C * G z + |F z|)) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hzero, hl] with z hz hlz
    by_cases h : G z = 0
    · have hFz : F z = 0 := hz h
      have hall : ∀ n, min |f n z - F z| (C * G z + |F z|) = 0 := by
        intro n
        have hd : C * G z + |F z| = 0 := by
          rw [h, hFz, mul_zero, abs_zero, add_zero]
        rw [hd]
        exact min_eq_right (abs_nonneg _)
      simp only [hall]
      exact tendsto_const_nhds
    · have h1 : Tendsto (fun n => |f n z - F z|) atTop (𝓝 (0 : ℝ)) := by
        have h2 := ((hlz h).sub_const (F z)).abs
        simpa only [sub_self, abs_zero] using h2
      exact squeeze_zero (fun n => hmin_nonneg n z) (fun n => min_le_left _ _) h1
  have key : Tendsto (fun n => ∫ z, min |f n z - F z| (C * G z + |F z|) ∂μ) atTop
      (𝓝 (∫ _z, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun z => C * G z + |F z|) hmeas hdom hbound hlim
  simpa only [integral_zero] using key

end Kinetic
end
