module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.BinaryMoment
public import Kinetic.RotationCutLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem binary_nonneg {f : Density} (hp : ∀ v, 0 ≤ f v) (z : Pair) :
    0 ≤ binaryDensity f z := mul_nonneg (hp _) (hp _)

theorem binary_smoothing {δ : ℝ} (hd : 0 < δ) (f : Density) :
    binaryDensity (smooth δ f) = pairSmoothed δ (binaryDensity f) := by
  funext z
  exact binary_convolution hd f z.1 z.2

/-- Absolute convergence at fixed time and rotation in Lemma 3.4. -/
theorem binary_work_motion {δ a B ψ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ)
    {f : Density} {U : Pair → ℝ} (hf : Admissible f) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k-R k‖ ≤ ψ*‖k‖)
    (hfin : rotA R w (binaryDensity f) U < ⊤) :
    let W := rotationPairing R (binaryDensity (smooth δ f)) (Function.uncurry (smoothFlux δ U))
    Integrable W ∧
    (∫ z, |W z|)^2 ≤ actionConstant B * (rotA R w (binaryDensity f) U).toReal *
      ((B * Real.exp 81 + B) * δ ^ (-a-2) * ψ^2 * (mass f ^ 2 + 4 * mass f * energy f)) := by
  have hM := (binary_moment hf).2
  have ht := hM.trans_lt ENNReal.ofReal_lt_top
  have hb := zero_le_one.trans hw.one_le
  have hf₀ := hf.2.1
  have hm₀ : 0 ≤ mass f := integral_nonneg hf₀
  have he₀ : 0 ≤ energy f := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf₀ v)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  obtain ⟨hi,hs⟩ := smoothed_work_motion hw ha hu hd hd' hψ (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf₀) (binary_even f) hU ht hR hfin
  rw [binary_smoothing hd]
  have hc : 0 ≤ actionConstant B := by unfold actionConstant nearConstant; positivity
  exact ⟨hi, hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))⟩

end Kinetic
end
