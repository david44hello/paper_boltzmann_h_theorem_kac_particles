module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TranslationL1
public import Kinetic.ApproxKernel
public import Kinetic.FarEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem shiftedKernel_product {f q : E → ℝ} (hf : Integrable f μ) (hq : Integrable q μ)
    (d : ℝ) : Integrable (fun p : E × E => q p.1 * f (p.2 - d • p.1)) (μ.prod μ) := by
  have hid : MeasurePreserving id μ μ := ⟨measurable_id, by simp⟩
  have hg : Measurable (fun p : E × E => p.2 - d • p.1) := by fun_prop
  have ht := hid.skew_product (μc := μ) (μd := μ) (g := fun y x => x-d • y)
    hg (ae_of_all μ fun y => (measurePreserving_sub_right μ (d • y)).map_eq)
  exact ht.integrable_comp_of_integrable (hq.mul_prod hf)

theorem scaled_noise {f q : E → ℝ} (hf : Integrable f μ) (hq : Integrable q μ)
    (hu : (∫ y, q y ∂μ) = 1) (d : ℝ) :
    Integrable (fun x => ∫ y, q y * f (x-d • y) ∂μ) μ ∧
    (∫ x, ∫ y, q y * f (x-d • y) ∂μ ∂μ) = ∫ x, f x ∂μ := by
  have hi := shiftedKernel_product hf hq d
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  simp only [integral_const_mul, integral_sub_right_eq_self, integral_mul_const, hu, one_mul]

end

theorem smooth_mass {δ : ℝ} (hd : 0 < δ) {f : Density} (hf : Integrable f) :
    Integrable (smooth δ f) ∧ mass (smooth δ f) = mass f := by
  have he : smooth δ f = fun v => ∫ y, gVel 1 y * f (v - δ • y) := funext (rescale_smooth hd f)
  rw [he]
  obtain ⟨hi,hu⟩ := vel_normalized zero_lt_one
  exact scaled_noise hf hi hu δ

theorem smoothed_pair_mass {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F) :
    Integrable (pairSmoothed δ F) ∧ (∫ z, pairSmoothed δ F z) = ∫ z, F z := by
  letI := pair_haar
  have he : pairSmoothed δ F = fun x => ∫ z, scaledPair 1 1 z * F (x - δ • z) :=
    funext (rescale_smoothPair hd F)
  rw [he]
  obtain ⟨hi,hu⟩ := scaled_normalized zero_lt_one zero_lt_one
  exact scaled_noise hf hi hu δ

theorem smooth_L1 {f : Density} (hf : Integrable f) (hm : Measurable f)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |smooth (d n) f x - f x|) atTop (𝓝 0) := by
  simp_rw [rescale_smooth (hd _)]
  obtain ⟨hi,hu⟩ := vel_normalized zero_lt_one
  exact approximate_by_rescaling hf hm hi (by unfold gVel; fun_prop)
    (by intro x; unfold gVel; positivity) hu (translation_L1 hf) ht

theorem smoothPair_L1 {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |pairSmoothed (d n) F x - F x|) atTop (𝓝 0) := by
  letI := pair_haar
  simp_rw [rescale_smoothPair (hd _)]
  obtain ⟨hi,hu⟩ := scaled_normalized zero_lt_one zero_lt_one
  exact approximate_by_rescaling hf hm hi (by unfold scaledPair gCenter gRel; fun_prop)
    (by intro z; unfold scaledPair gCenter gRel; positivity) hu (translation_L1 hf) ht

theorem widen_L1_limit {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |widen (d n) F x - F x|) atTop (𝓝 0) := by
  letI := pair_haar
  unfold widen
  simp_rw [rescale_pair (hd _) (by norm_num : (0:ℝ) < 2)]
  obtain ⟨hi,hu⟩ := scaled_normalized zero_lt_one (by norm_num : (0:ℝ) < 2)
  exact approximate_by_rescaling hf hm hi (by unfold scaledPair gCenter gRel; fun_prop)
    (wide_nonneg zero_lt_one) hu (translation_L1 hf) ht

end Kinetic
end
