module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GaussianScaling
public import Kinetic.RotationWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem normalized_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : α → ℝ} (hm : Measurable q) (hp : ∀ z, 0 ≤ q z)
    (hu : (∫⁻ z, ENNReal.ofReal (q z) ∂μ) = 1) :
    Integrable q μ ∧ (∫ z, q z ∂μ) = 1 := by
  have he : (∫ z, q z ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable, hu,
      ENNReal.toReal_one]
  refine ⟨?_, he⟩
  by_contra hi
  rw [integral_undef hi] at he
  exact zero_ne_one he

theorem vel_normalized {δ : ℝ} (hd : 0 < δ) :
    Integrable (gVel δ) ∧ (∫ v, gVel δ v) = 1 := by
  refine normalized_real (by unfold gVel; fun_prop) (by intro z; unfold gVel; positivity) ?_
  simpa only [sub_zero] using gVel_unit hd 0

theorem scaled_normalized {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) :
    Integrable (scaledPair δ s) ∧ (∫ z, scaledPair δ s z) = 1 := by
  have hsd := mul_pos hs hd
  refine normalized_real (by unfold scaledPair gCenter gRel; fun_prop)
    (fun z => mul_nonneg (center_bound hd _).1.le (rel_bound hsd _).1.le) ?_
  have h := gaussianKernel_unit hd hsd (fun _ => 0) (0,0)
  simp only [gaussianKernel, sub_zero] at h
  unfold scaledPair
  simpa only [ENNReal.ofReal_mul (center_bound hd _).1.le] using h

theorem rescale_smooth {δ : ℝ} (hd : 0 < δ) (f : Density) (v : Vel) :
    smooth δ f v = ∫ y, gVel 1 y * f (v - δ • y) := by
  refine rescale_convolution (μ := volume) (r := gVel δ) f hd (fun y => ?_) v
  simpa only [show Module.finrank ℝ Vel = 3 by simp [Vel, finrank_euclideanSpace]]
    using velocity_scaling hd y

theorem pair_haar : (volume : Measure Pair).IsAddHaarMeasure := by
  change ((volume : Measure Vel).prod (volume : Measure Vel)).IsAddHaarMeasure
  infer_instance

theorem rescale_pair {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) (F : Pair → ℝ) (x : Pair) :
    (∫ z, scaledPair δ s (x-z) * F z) = ∫ z, scaledPair 1 s z * F (x - δ • z) := by
  letI := pair_haar
  refine rescale_convolution (μ := volume) (r := scaledPair δ s) F hd (fun y => ?_) x
  have hdim : Module.finrank ℝ Pair = 6 := by
    simp [Pair, Vel, Module.finrank_prod, finrank_euclideanSpace]
  rw [hdim, pair_scaling hd hs]

theorem rescale_smoothPair {δ : ℝ} (hd : 0 < δ) (F : Pair → ℝ) (x : Pair) :
    pairSmoothed δ F x = ∫ z, scaledPair 1 1 z * F (x - δ • z) := by
  simpa only [scaledPair, one_mul, pairSmoothed, smoothPair, Prod.fst_sub, Prod.snd_sub] using
    rescale_pair hd (by norm_num : (0:ℝ) < 1) F x

end Kinetic
end
