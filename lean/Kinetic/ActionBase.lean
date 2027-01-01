module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationDissipation
public import Kinetic.LinearMean
public import Kinetic.MeanSupport
public import Kinetic.MeanUpper
public import Kinetic.MobilityMeas
public import Kinetic.QuadSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def localMean (R : Vel ≃ₗᵢ[ℝ] Vel) (F : Pair → ℝ) (z : Pair) : ℝ :=
  logMean (F z) (F (turn R z))

def actionDensity (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) (F U : Pair → ℝ) (z : Pair) : ℝ≥0∞ :=
  quadratic (U z) (w z.2 * localMean R F z)

theorem mean_measurable {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => logMean (f x) (g x)) := by
  simpa only [one_mul] using measurable_mobility
    (b := fun _ : α => (1 : ℝ)) measurable_const hf hg

theorem measurable_actionDensity {F U : Pair → ℝ} {w : Vel → ℝ}
    (hm : Measurable F) (hu : Measurable U) (hw : Measurable w)
    (R : Vel ≃ₗᵢ[ℝ] Vel) : Measurable (actionDensity R w F U) :=
  measurable_action_density hu (measurable_mobility (hw.comp measurable_snd) hm
    (hm.comp (turn_preserves R).measurable))

theorem real_action {F U : Pair → ℝ} {w : Vel → ℝ}
    (hm : Measurable F) (hu : Measurable U) (hw : Measurable w)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (ha : rotA R w F U < ⊤) :
    (∀ᵐ z, actionDensity R w F U z < ⊤) ∧
    Integrable (fun z => (actionDensity R w F U z).toReal) := by
  have h := measurable_actionDensity hm hu hw R
  have ht : (∫⁻ z, actionDensity R w F U z) < ⊤ := ha
  exact ⟨ae_lt_top h ht.ne, integrable_toReal_of_lintegral_ne_top h.aemeasurable ht.ne⟩

theorem logMean_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hm : Measurable F) (hn : Measurable G)
    (hp : ∀ᵐ z ∂μ, 0 ≤ F z) (hq : ∀ᵐ z ∂μ, 0 ≤ G z)
    (hF : 0 < ∫ z, F z ∂μ) (hG : 0 < ∫ z, G z ∂μ) :
    Integrable (fun z => logMean (F z) (G z)) μ ∧
    (∫ z, logMean (F z) (G z) ∂μ) ≤ logMean (∫ z, F z ∂μ) (∫ z, G z ∂μ) := by
  obtain ⟨_, _, he, hu⟩ := mean_support hF hG
  exact integrate_support (m := logMean) hf hg hp hq
    (mean_measurable hm hn).aestronglyMeasurable
    (fun _ _ hx hy => mean_nonneg hx hy) hu he

def smoothWeight (δ : ℝ) (c k : Vel) (z : Pair) : ℝ :=
  gCenter δ (c-z.1) * gRel δ (k-z.2)

theorem smoothWeight_pos {δ : ℝ} (hd : 0 < δ) (c k : Vel) (z : Pair) :
    0 < smoothWeight δ c k z := mul_pos (center_bound hd _).1 (rel_bound hd _).1

theorem measurable_smoothWeight (δ : ℝ) (c k : Vel) :
    Measurable (smoothWeight δ c k) := by
  unfold smoothWeight gCenter gRel
  fun_prop

theorem mean_smoothing {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ}
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) :
    Integrable (fun z => smoothWeight δ c k z * localMean R F z) ∧
    (∫ z, smoothWeight δ c k z * localMean R F z) ≤ localMean R (pairSmoothed δ F) (c,k) := by
  by_cases hn : F =ᵐ[volume] 0
  · have hz : (fun z => smoothWeight δ c k z * localMean R F z) =ᵐ[volume] 0 := by
      filter_upwards [hn] with z hz
      simp [localMean, hz, logMean]
    refine ⟨(integrable_zero _ _ _).congr hz.symm, ?_⟩
    rw [integral_congr_ae hz]
    simp [localMean, pairSmoothed, smoothPair_zero hn, logMean]
  let G : Pair → ℝ := fun z => F (turn R z)
  have hg : Integrable G := (turn_preserves R).integrable_comp_of_integrable hf
  have hm' : Measurable G := hm.comp (turn_preserves R).measurable
  let p := smoothWeight δ c k
  have hm₀ : Measurable p := measurable_smoothWeight δ c k
  have hp₀ (z) : 0 ≤ p z := (smoothWeight_pos hd c k z).le
  have hi : Integrable (fun z => p z * F z) := pair_integrable hf hd c k false
  have hj : Integrable (fun z => p z * G z) := pair_integrable hg hd c k false
  have hx := positive_smoothing hf hp he hn hd c k
  have hy := positive_smoothing hf hp he hn hd c (R k)
  rw [smoothing_turn R δ c k F] at hy
  have hjensen := logMean_jensen hi hj (hm₀.mul hm) (hm₀.mul hm')
    (ae_of_all _ fun z => mul_nonneg (hp₀ z) (hp z))
    (ae_of_all _ fun z => mul_nonneg (hp₀ z) (hp _)) hx hy
  simp only [mean_scale (hp₀ _)] at hjensen
  change _ ∧ _ ≤ logMean (smoothPair δ F c k) (smoothPair δ F c (R k))
  rw [smoothing_turn R δ c k F]
  exact hjensen

end Kinetic
end
