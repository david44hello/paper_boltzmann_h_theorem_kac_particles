module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem rescale_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f q : E → ℝ} (hm : Measurable f) (hmq : Measurable q) (d : ℝ) :
    Measurable (fun p : E × E => q p.1 * (f (p.2 - d • p.1) - f p.2)) := by
  have h1 : Measurable (fun p : E × E => p.2 - d • p.1) :=
    measurable_snd.sub (measurable_fst.const_smul d)
  have h2 : Measurable (fun p : E × E => f (p.2 - d • p.1)) := hm.comp h1
  have h3 : Measurable (fun p : E × E => f p.2) := hm.comp measurable_snd
  have h4 : Measurable (fun p : E × E => q p.1) := hmq.comp measurable_fst
  exact h4.mul (h2.sub h3)

private theorem translate_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hf : Integrable f μ) (a : E) :
    (∫ x, |f (x - a) - f x| ∂μ) ≤ 2 * ∫ x, |f x| ∂μ := by
  have h1 : Integrable (fun x => f (x - a)) μ := hf.comp_sub_right a
  have h2 : (∫ x, |f (x - a)| ∂μ) = ∫ x, |f x| ∂μ :=
    integral_sub_right_eq_self (μ := μ) (fun x => |f x|) a
  have h3 : Integrable (fun x => |f (x - a) - f x|) μ := (h1.sub hf).abs
  have h4 : Integrable (fun x => |f (x - a)|) μ := h1.abs
  have h5 : Integrable (fun x => |f x|) μ := hf.abs
  have h6 : Integrable (fun x => |f (x - a)| + |f x|) μ := h4.add h5
  have h7 : (∫ x, (|f (x - a)| + |f x|) ∂μ)
      = (∫ x, |f (x - a)| ∂μ) + ∫ x, |f x| ∂μ := integral_add h4 h5
  have h8 : ∀ x, |f (x - a) - f x| ≤ |f (x - a)| + |f x| := by
    intro x
    have h := norm_sub_le (f (x - a)) (f x)
    simpa only [Real.norm_eq_abs] using h
  have h9 : (∫ x, |f (x - a) - f x| ∂μ) ≤ ∫ x, (|f (x - a)| + |f x|) ∂μ :=
    integral_mono h3 h6 h8
  linarith [h2, h7, h9]

private theorem inner_norm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (a : E) :
    (∫ x, ‖c * (f (x - a) - f x)‖ ∂μ) = c * ∫ x, |f (x - a) - f x| ∂μ := by
  have h1 : (∫ x, c * |f (x - a) - f x| ∂μ) = c * ∫ x, |f (x - a) - f x| ∂μ :=
    integral_const_mul c (fun x => |f (x - a) - f x|)
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ‖c * (f (x - a) - f x)‖ = c * |f (x - a) - f x|
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]

private theorem rescale_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f q : E → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) (hq : Integrable q μ)
    (hmq : Measurable q) (h0 : ∀ x, 0 ≤ q x) (d : ℝ) :
    Integrable (fun p : E × E => q p.1 * (f (p.2 - d • p.1) - f p.2)) (μ.prod μ) := by
  have hs : AEStronglyMeasurable
      (fun p : E × E => q p.1 * (f (p.2 - d • p.1) - f p.2)) (μ.prod μ) :=
    (rescale_measurable hm hmq d).aestronglyMeasurable
  refine (integrable_prod_iff hs).2 ⟨?_, ?_⟩
  · refine Eventually.of_forall fun y => ?_
    have h1 : Integrable (fun x => f (x - d • y)) μ := hf.comp_sub_right (d • y)
    have h2 : Integrable (fun x => f (x - d • y) - f x) μ := h1.sub hf
    have h3 : Integrable (fun x => q y * (f (x - d • y) - f x)) μ := h2.const_mul (q y)
    exact h3
  · have hb : Integrable (fun y => q y * (2 * ∫ x, |f x| ∂μ)) μ := hq.mul_const _
    refine hb.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact hs.norm.integral_prod_right'
    · have h1 : (∫ x, ‖q y * (f (x - d • y) - f x)‖ ∂μ)
          = q y * ∫ x, |f (x - d • y) - f x| ∂μ := inner_norm (h0 y) (d • y)
      have h2 : 0 ≤ ∫ x, ‖q y * (f (x - d • y) - f x)‖ ∂μ :=
        integral_nonneg fun x => norm_nonneg _
      show ‖∫ x, ‖q y * (f (x - d • y) - f x)‖ ∂μ‖ ≤ q y * (2 * ∫ x, |f x| ∂μ)
      rw [Real.norm_of_nonneg h2, h1]
      exact mul_le_mul_of_nonneg_left (translate_bound hf (d • y)) (h0 y)

private theorem rescale_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {f q : E → ℝ}
    (hq : Integrable q μ) (hu : (∫ x, q x ∂μ) = 1) (d : ℝ) (x : E)
    (hx : Integrable (fun y => q y * (f (x - d • y) - f x)) μ) :
    |(∫ y, q y * f (x - d • y) ∂μ) - f x|
      ≤ ∫ y, ‖q y * (f (x - d • y) - f x)‖ ∂μ := by
  have hqx : Integrable (fun y => q y * f x) μ := hq.mul_const _
  have e0 : (∫ y, (q y * (f (x - d • y) - f x) + q y * f x) ∂μ)
      = (∫ y, q y * (f (x - d • y) - f x) ∂μ) + ∫ y, q y * f x ∂μ :=
    integral_add hx hqx
  have e1 : (∫ y, q y * f (x - d • y) ∂μ)
      = ∫ y, (q y * (f (x - d • y) - f x) + q y * f x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show q y * f (x - d • y) = q y * (f (x - d • y) - f x) + q y * f x
    ring
  have e2 : (∫ y, q y * f x ∂μ) = f x := by
    rw [integral_mul_const, hu, one_mul]
  have e3 : (∫ y, q y * f (x - d • y) ∂μ) - f x
      = ∫ y, q y * (f (x - d • y) - f x) ∂μ := by
    rw [e1, e0, e2, add_sub_cancel_right]
  rw [e3, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

private theorem rescale_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f q : E → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) (hq : Integrable q μ)
    (hmq : Measurable q) (h0 : ∀ x, 0 ≤ q x) (hu : (∫ x, q x ∂μ) = 1) (d : ℝ) :
    (∫ x, |(∫ y, q y * f (x - d • y) ∂μ) - f x| ∂μ)
      ≤ ∫ y, q y * (∫ x, |f (x - d • y) - f x| ∂μ) ∂μ := by
  have hP := rescale_integrable hf hm hq hmq h0 d
  have hN : Integrable
      (fun p : E × E => ‖q p.1 * (f (p.2 - d • p.1) - f p.2)‖) (μ.prod μ) := hP.norm
  have hI : Integrable (fun x => ∫ y, ‖q y * (f (x - d • y) - f x)‖ ∂μ) μ :=
    hN.integral_prod_right
  have hae : ∀ᵐ x ∂μ, Integrable (fun y => q y * (f (x - d • y) - f x)) μ :=
    hP.prod_left_ae
  have hle : ∀ᵐ x ∂μ, |(∫ y, q y * f (x - d • y) ∂μ) - f x|
      ≤ ∫ y, ‖q y * (f (x - d • y) - f x)‖ ∂μ :=
    hae.mono fun x hx => rescale_pointwise hq hu d x hx
  have hnn : ∀ᵐ x ∂μ, (0 : ℝ) ≤ |(∫ y, q y * f (x - d • y) ∂μ) - f x| :=
    Eventually.of_forall fun x => abs_nonneg _
  have s1 : (∫ x, |(∫ y, q y * f (x - d • y) ∂μ) - f x| ∂μ)
      ≤ ∫ x, (∫ y, ‖q y * (f (x - d • y) - f x)‖ ∂μ) ∂μ :=
    integral_mono_of_nonneg hnn hI hle
  have s2 : (∫ p, ‖q p.1 * (f (p.2 - d • p.1) - f p.2)‖ ∂(μ.prod μ))
      = ∫ x, (∫ y, ‖q y * (f (x - d • y) - f x)‖ ∂μ) ∂μ :=
    integral_prod_symm _ hN
  have s3 : (∫ p, ‖q p.1 * (f (p.2 - d • p.1) - f p.2)‖ ∂(μ.prod μ))
      = ∫ y, (∫ x, ‖q y * (f (x - d • y) - f x)‖ ∂μ) ∂μ :=
    integral_prod _ hN
  have s4 : (∫ y, (∫ x, ‖q y * (f (x - d • y) - f x)‖ ∂μ) ∂μ)
      = ∫ y, q y * (∫ x, |f (x - d • y) - f x| ∂μ) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact inner_norm (h0 y) (d • y)
  exact s1.trans (le_of_eq (s2.symm.trans (s3.trans s4)))

private theorem rescale_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f q : E → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) (hq : Integrable q μ)
    (hmq : Measurable q) (h0 : ∀ x, 0 ≤ q x)
    (ht : Tendsto (fun a : E => ∫ x, |f (x-a) - f x| ∂μ) (𝓝 0) (𝓝 0))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, q y * (∫ x, |f (x - δ n • y) - f x| ∂μ) ∂μ)
      atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun y => q y * (∫ x, |f (x - δ n • y) - f x| ∂μ)) μ := by
    intro n
    have hN : Integrable
        (fun p : E × E => ‖q p.1 * (f (p.2 - δ n • p.1) - f p.2)‖) (μ.prod μ) :=
      (rescale_integrable hf hm hq hmq h0 (δ n)).norm
    have h1 : Integrable (fun y => ∫ x, ‖q y * (f (x - δ n • y) - f x)‖ ∂μ) μ :=
      hN.integral_prod_left
    have h2 : (fun y => ∫ x, ‖q y * (f (x - δ n • y) - f x)‖ ∂μ)
        = fun y => q y * (∫ x, |f (x - δ n • y) - f x| ∂μ) := by
      funext y
      exact inner_norm (h0 y) (δ n • y)
    rw [← h2]
    exact h1.aestronglyMeasurable
  have hb : Integrable (fun y => q y * (2 * ∫ x, |f x| ∂μ)) μ := hq.mul_const _
  have hbound : ∀ n, ∀ᵐ y ∂μ, ‖q y * (∫ x, |f (x - δ n • y) - f x| ∂μ)‖
      ≤ q y * (2 * ∫ x, |f x| ∂μ) := by
    intro n
    refine Eventually.of_forall fun y => ?_
    have h1 : 0 ≤ ∫ x, |f (x - δ n • y) - f x| ∂μ :=
      integral_nonneg fun x => abs_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (h0 y) h1)]
    exact mul_le_mul_of_nonneg_left (translate_bound hf (δ n • y)) (h0 y)
  have hlim : ∀ᵐ y ∂μ, Tendsto
      (fun n => q y * (∫ x, |f (x - δ n • y) - f x| ∂μ)) atTop (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun y => ?_
    have h1 : Tendsto (fun n => δ n • y) atTop (𝓝 ((0 : ℝ) • y)) := hd.smul_const y
    rw [zero_smul] at h1
    have h2 : Tendsto (fun n => ∫ x, |f (x - δ n • y) - f x| ∂μ) atTop (𝓝 0) :=
      ht.comp h1
    have h3 : Tendsto (fun n => q y * (∫ x, |f (x - δ n • y) - f x| ∂μ))
        atTop (𝓝 (q y * 0)) := h2.const_mul (q y)
    rw [mul_zero] at h3
    exact h3
  have h := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n y => q y * (∫ x, |f (x - δ n • y) - f x| ∂μ))
    (f := fun _ => (0 : ℝ)) (fun y => q y * (2 * ∫ x, |f x| ∂μ))
    hmeas hb hbound hlim
  rw [integral_zero] at h
  exact h

theorem approximate_by_rescaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f q : E → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) (hq : Integrable q μ)
    (hmq : Measurable q) (h0 : ∀ x, 0 ≤ q x) (hu : (∫ x, q x ∂μ) = 1)
    (ht : Tendsto (fun a : E => ∫ x, |f (x-a) - f x| ∂μ) (𝓝 0) (𝓝 0))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |(∫ y, q y * f (x-δ n • y) ∂μ) - f x| ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_)
    (rescale_limit hf hm hq hmq h0 ht hd)
  · exact integral_nonneg fun x => abs_nonneg _
  · exact rescale_estimate hf hm hq hmq h0 hu (δ n)

end Kinetic
end
