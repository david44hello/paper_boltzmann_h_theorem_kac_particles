module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem l1_ae_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {F : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ)
    (h : Tendsto (fun n => ∫ x, |f n x - F x| ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f (φ n) x) atTop (𝓝 (F x)) := by
  have he (n : ℕ) : eLpNorm (f n - F) 1 μ = ENNReal.ofReal (∫ x, |f n x - F x| ∂μ) := by
    have hi : Integrable (fun x => |f n x - F x|) μ := ((hf n).sub hF).abs
    rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => abs_nonneg _)]
    · exact lintegral_congr fun x => Real.eNorm_eq_ofReal_abs _
    · exact ((hf n).sub hF).aestronglyMeasurable
  have hl : Tendsto (fun n => eLpNorm (f n - F) 1 μ) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae

end Kinetic
end
