module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AbelInterval

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma abel_kernel_mul {t q p : ℝ} (hq0 : 0 < q) (hqt : q < t) :
    2 / Real.pi * Real.sqrt (q / (t - q)) * (1 / (2 * Real.sqrt (q * (q - p)))) =
      1 / Real.pi * (1 / Real.sqrt ((t - q) * (q - p))) := by
  rw [Real.sqrt_div hq0.le, Real.sqrt_mul hq0.le, Real.sqrt_mul (sub_nonneg.mpr hqt.le)]
  have h2 : (2 : ℝ) * 2⁻¹ = 1 := mul_inv_cancel₀ two_pos.ne'
  have hu : Real.sqrt q * (Real.sqrt q)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hq0).ne'
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  calc
    _ = (2 * 2⁻¹) * (Real.sqrt q * (Real.sqrt q)⁻¹) *
          (Real.pi⁻¹ * (Real.sqrt (t - q))⁻¹ * (Real.sqrt (q - p))⁻¹) := by ring
    _ = Real.pi⁻¹ * (Real.sqrt (t - q))⁻¹ * (Real.sqrt (q - p))⁻¹ := by
          rw [h2, hu, one_mul, one_mul]
    _ = _ := by ring

theorem abel_layer (hone : ∀ q : ℝ, 0 < q → ∀ g : ℝ → ℝ≥0∞, Measurable g →
    ((∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2))) / 2) =
      ∫⁻ p in Ioo (0:ℝ) q, ENNReal.ofReal (1 / (2 * Real.sqrt (q*(q-p)))) * g p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p in Ioo (0:ℝ) t, g p) = ∫⁻ q in Ioo (0:ℝ) t,
        ENNReal.ofReal (2/Real.pi * Real.sqrt (q/(t-q))) *
          ((∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2))) / 2) := by
  let F : ℝ × ℝ → ℝ≥0∞ :=
    ({z : ℝ × ℝ | z.2 < z.1}.indicator fun z : ℝ × ℝ =>
      ENNReal.ofReal (1 / Real.pi * (1 / Real.sqrt ((t - z.1) * (z.1 - z.2)))) * g z.2)
  have hF : Measurable F := by
    have h1 : Continuous (fun z : ℝ × ℝ => (t - z.1) * (z.1 - z.2)) :=
      (continuous_const.sub continuous_fst).mul (continuous_fst.sub continuous_snd)
    have h2 : Measurable (fun z : ℝ × ℝ => Real.sqrt ((t - z.1) * (z.1 - z.2))) :=
      (Real.continuous_sqrt.comp h1).measurable
    have h3 : Measurable (fun z : ℝ × ℝ => 1 / Real.sqrt ((t - z.1) * (z.1 - z.2))) :=
      measurable_const.div h2
    have h4 : Measurable (fun z : ℝ × ℝ =>
        1 / Real.pi * (1 / Real.sqrt ((t - z.1) * (z.1 - z.2)))) :=
      measurable_const.mul h3
    have h5 : Measurable (fun z : ℝ × ℝ =>
        ENNReal.ofReal (1 / Real.pi * (1 / Real.sqrt ((t - z.1) * (z.1 - z.2))))) :=
      ENNReal.continuous_ofReal.measurable.comp h4
    exact (h5.mul (hg.comp measurable_snd)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hF_uncurry : Measurable (Function.uncurry fun q p => F (q, p)) := by
    have heq : (Function.uncurry fun q p => F (q, p)) = F := by
      ext ⟨q, p⟩
      rfl
    rw [heq]
    exact hF
  symm
  calc
    (∫⁻ q in Ioo (0:ℝ) t,
        ENNReal.ofReal (2 / Real.pi * Real.sqrt (q / (t - q))) *
          ((∫⁻ u in Ioo (-1:ℝ) 1, g (q * (1 - u ^ 2))) / 2))
      = ∫⁻ q in Ioo (0:ℝ) t, ∫⁻ p in Ioo (0:ℝ) t, F (q, p) := by
          refine lintegral_congr_ae
            ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) t))).mono
              fun q hq => ?_)
          dsimp only
          rw [hone q hq.1 g hg]
          have hmeas_inner : Measurable (fun p : ℝ =>
              ENNReal.ofReal (1 / (2 * Real.sqrt (q * (q - p)))) * g p) := by
            have h1 : Continuous (fun p : ℝ => q * (q - p)) :=
              continuous_const.mul (continuous_const.sub continuous_id)
            have h2 : Measurable (fun p : ℝ => Real.sqrt (q * (q - p))) :=
              (Real.continuous_sqrt.comp h1).measurable
            have h3 : Measurable (fun p : ℝ => 1 / (2 * Real.sqrt (q * (q - p)))) :=
              measurable_const.div (measurable_const.mul h2)
            exact (ENNReal.continuous_ofReal.measurable.comp h3).mul hg
          rw [← lintegral_const_mul _ hmeas_inner]
          have hprod : ∀ p : ℝ,
              ENNReal.ofReal (2 / Real.pi * Real.sqrt (q / (t - q))) *
                  (ENNReal.ofReal (1 / (2 * Real.sqrt (q * (q - p)))) * g p) =
                ENNReal.ofReal (1 / Real.pi * (1 / Real.sqrt ((t - q) * (q - p)))) * g p := by
            intro p
            rw [← mul_assoc,
              ← ENNReal.ofReal_mul
                (mul_nonneg (div_pos two_pos Real.pi_pos).le (Real.sqrt_nonneg (q / (t - q)))),
              abel_kernel_mul hq.1 hq.2]
          simp_rw [hprod]
          have hset : Iio q ∩ Ioo (0:ℝ) t = Ioo (0:ℝ) q := by
            ext p
            simp only [mem_inter_iff, mem_Iio, mem_Ioo]
            exact ⟨fun ⟨hpq, h0, _⟩ => ⟨h0, hpq⟩, fun ⟨h0, hpq⟩ => ⟨hpq, h0, hpq.trans hq.2⟩⟩
          rw [← hset, ← Measure.restrict_restrict (measurableSet_Iio : MeasurableSet (Iio q)),
            ← lintegral_indicator (measurableSet_Iio : MeasurableSet (Iio q))]
          refine lintegral_congr fun p => ?_
          by_cases hpq : p < q <;> simp [F, Set.indicator_apply, hpq]
    _ = ∫⁻ p in Ioo (0:ℝ) t, ∫⁻ q in Ioo (0:ℝ) t, F (q, p) :=
          lintegral_lintegral_swap hF_uncurry.aemeasurable
    _ = ∫⁻ p in Ioo (0:ℝ) t, g p := by
          refine lintegral_congr_ae
            ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) t))).mono
              fun p hp => ?_)
          dsimp only
          have hinner :
              (∫⁻ q in Ioo (0:ℝ) t, F (q, p)) =
                ∫⁻ q in Ioo (0:ℝ) t, (Ioi p).indicator (fun q =>
                  ENNReal.ofReal (1 / Real.pi * (1 / Real.sqrt ((t - q) * (q - p)))) * g p) q := by
            refine lintegral_congr fun q => ?_
            by_cases hpq : p < q <;> simp [F, Set.indicator_apply, hpq]
          rw [hinner, lintegral_indicator (measurableSet_Ioi : MeasurableSet (Ioi p)),
            Measure.restrict_restrict (measurableSet_Ioi : MeasurableSet (Ioi p))]
          have hset : Ioi p ∩ Ioo (0:ℝ) t = Ioo p t := by
            ext q
            simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
            exact ⟨fun ⟨hpq, _, hqt⟩ => ⟨hpq, hqt⟩,
              fun ⟨hpq, hqt⟩ => ⟨hpq, hp.1.trans hpq, hqt⟩⟩
          rw [hset]
          have hmeas_k : Measurable (fun q : ℝ =>
              ENNReal.ofReal (1 / Real.pi * (1 / Real.sqrt ((t - q) * (q - p))))) := by
            have h1 : Continuous (fun q : ℝ => (t - q) * (q - p)) :=
              (continuous_const.sub continuous_id).mul (continuous_id.sub continuous_const)
            have h2 : Measurable (fun q : ℝ => Real.sqrt ((t - q) * (q - p))) :=
              (Real.continuous_sqrt.comp h1).measurable
            have h3 : Measurable (fun q : ℝ => 1 / Real.sqrt ((t - q) * (q - p))) :=
              measurable_const.div h2
            exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul h3)
          rw [lintegral_mul_const _ hmeas_k]
          have hmeas_a : Measurable (fun q : ℝ =>
              ENNReal.ofReal (1 / Real.sqrt ((t - q) * (q - p)))) := by
            have h1 : Continuous (fun q : ℝ => (t - q) * (q - p)) :=
              (continuous_const.sub continuous_id).mul (continuous_id.sub continuous_const)
            have h2 : Measurable (fun q : ℝ => Real.sqrt ((t - q) * (q - p))) :=
              (Real.continuous_sqrt.comp h1).measurable
            exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.div h2)
          have hpi0 : (0 : ℝ) ≤ 1 / Real.pi := div_nonneg zero_le_one Real.pi_pos.le
          simp_rw [ENNReal.ofReal_mul hpi0]
          rw [lintegral_const_mul _ hmeas_a, abel_interval hp.2, ← ENNReal.ofReal_mul hpi0,
            one_div, inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]

end Kinetic
end
