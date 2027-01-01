module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.OuterFlux
public import Kinetic.WeightedCS
public import Kinetic.QuadraticCost
public import Kinetic.ActionFactor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mass_floor {F : Pair → ℝ} (hf : Integrable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) {δ : ℝ} (hd : 0 < δ) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) :
    0 ≤ localMass δ c F ∧
    gRel δ k * localMass δ c F ≤ localMean R (pairSmoothed δ F) (c,k) := by
  refine ⟨integral_nonneg (fun z =>
    mul_nonneg (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le) (hp z)), ?_⟩
  change _ ≤ logMean (smoothPair δ F c k) (smoothPair δ F c (R k))
  by_cases hn : F =ᵐ[volume] 0
  · have hl : localMass δ c F = 0 := by
      rw [localMass, integral_eq_zero_of_ae]
      filter_upwards [hn] with z hz
      simp [hz]
    simp [hl, smoothPair_zero hn, logMean]
  have h := smoothPair_lower hf he hp hd c (R k)
  rw [show gRel δ (R k) = gRel δ k by simp [gRel]] at h
  exact (le_min (smoothPair_lower hf he hp hd c k) h).trans (mean_ge_min
    (positive_smoothing hf hp he hn hd c k) (positive_smoothing hf hp he hn hd c (R k)))

theorem far_cs {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hu : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c k : Vel) :
    Integrable (fun z => smoothWeight δ c k z * outerFlux δ U z) ∧
    (smoothPair δ (outerFlux δ U) c k)^2 ≤
      localMean R (pairSmoothed δ F) (c,k) *
        smoothPair δ (outerDensity δ w (actionDensity R w F U)) c k := by
  obtain ⟨ht, hi⟩ := real_action hm hu hw.measurable hfin
  obtain ⟨hm', hj⟩ := mean_smoothing hd hf hm hp he R c k
  let A := actionDensity R w F U
  have hd' : Integrable (fun z => smoothWeight δ c k z * outerDensity δ w A z) :=
    pair_integrable (integrable_outer_density hw ha hd hi) hd c k false
  have hu' : Measurable (outerFlux δ U) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) hu measurable_const
  refine weighted_cs hm' hd' ?_ ?_
    ((measurable_smoothWeight δ c k).mul hu').aestronglyMeasurable ?_ hj
  · filter_upwards with z
    exact mul_nonneg (smoothWeight_pos hd c k z).le (mean_nonneg (hp _) (hp _))
  · filter_upwards with z
    exact mul_nonneg (smoothWeight_pos hd c k z).le (nonneg_outer_density hw hd A z)
  · filter_upwards [ht, pair_norm_pos] with z hz hk
    by_cases hh : δ ≤ ‖z.2‖
    · simp only [outerFlux, outerDensity, if_pos hh]
      rw [← mul_assoc _ (w z.2) _]
      exact (action_factor (p := smoothWeight δ c k z) (hw.pos hk).le (hp z) (hp (turn R z)) hz).le
    · simp [outerFlux, outerDensity, hh]

theorem far_action {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c k : Vel) (hk : 0 < ‖k‖) :
    quadratic (smoothPair δ (outerFlux δ U) c k)
      (w k * localMean R (pairSmoothed δ F) (c,k)) ≤
      ∫⁻ z, gaussianKernel δ (2*δ) Prod.snd (c,k) z *
        (ENNReal.ofReal (8 * B^2 * Real.exp 24) * actionDensity R w F U z) := by
  let A := actionDensity R w F U
  let d := fun z => smoothWeight δ c k z * outerDensity δ w A z
  have hi : Integrable d := pair_integrable
    (integrable_outer_density hw ha hd (real_action hm hU hw.measurable hfin).2) hd c k false
  have h0 (z) : 0 ≤ d z :=
    mul_nonneg (smoothWeight_pos hd c k z).le (nonneg_outer_density hw hd A z)
  have hf' := mass_floor hf hp he hd R c k
  have hm0 := (mul_nonneg (rel_bound hd k).1.le hf'.1).trans hf'.2
  have hw' := hw.pos hk
  refine le_trans (quadratic_of_square (mul_nonneg hw'.le hm0)
    (mul_nonneg (inv_nonneg.mpr hw'.le) (integral_nonneg (μ := volume) h0)) ?_) ?_
  · rw [mul_mul_mul_comm, mul_inv_cancel₀ hw'.ne', one_mul]
    exact (far_cs hw ha hd hf hm hp he hU hfin c k).2
  · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (ae_of_all _ fun z => mul_nonneg (inv_nonneg.mpr hw'.le) (h0 z))]
    exact lintegral_mono (outer_action_column hw ha hu hd A c k hk)

end Kinetic
end
