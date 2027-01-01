module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def heavyTail (v : Vel) : ℝ := (1 + ‖v‖^2)⁻¹ ^ 5

private lemma tail_real_bounds (a : ℝ) (ha : 0 ≤ a) :
    ((1 + a)⁻¹) ^ 5 ≤ ((1 + a)⁻¹) ^ 4 ∧ a * ((1 + a)⁻¹) ^ 5 ≤ ((1 + a)⁻¹) ^ 4 := by
  have hp : 0 < 1 + a := by linarith
  have h1 : (1 + a) * (1 + a)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hs0 : 0 < (1 + a)⁻¹ := inv_pos.mpr hp
  generalize (1 + a)⁻¹ = s at h1 hs0 ⊢
  have has : 0 ≤ a * s := mul_nonneg ha hs0.le
  have h2 : s + a * s = 1 := by
    rw [← h1]
    ring
  have h4 : 0 ≤ s ^ 4 := pow_nonneg hs0.le 4
  constructor
  · calc s ^ 5 = s ^ 4 * s := by ring
      _ ≤ s ^ 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) h4
      _ = s ^ 4 := by ring
  · calc a * s ^ 5 = s ^ 4 * (a * s) := by ring
      _ ≤ s ^ 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) h4
      _ = s ^ 4 := by ring

private lemma heavyTail_pos (v : Vel) : 0 < heavyTail v := by
  unfold heavyTail
  positivity

private lemma heavyTail_continuous : Continuous heavyTail := by
  have h : ∀ v : Vel, (1 : ℝ) + ‖v‖ ^ 2 ≠ 0 := fun v => by positivity
  have hc : Continuous (fun v : Vel => (1 : ℝ) + ‖v‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  exact (hc.inv₀ h).pow 5

private lemma integrable_inv_four :
    Integrable (fun v : Vel => (((1 : ℝ) + ‖v‖ ^ 2)⁻¹) ^ 4) := by
  have hf : Module.finrank ℝ Vel = 3 := finrank_euclideanSpace_fin
  have hr : (Module.finrank ℝ Vel : ℝ) < 8 := by
    rw [hf]
    norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (E := Vel)
    (μ := (volume : Measure Vel)) (r := 8) hr
  have e : ∀ x : Vel, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(8 : ℝ) / 2) =
      (((1 : ℝ) + ‖x‖ ^ 2)⁻¹) ^ 4 := by
    intro x
    have hp : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
    rw [show (-(8 : ℝ) / 2) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp,
      Real.rpow_natCast, inv_pow]
  exact h.congr (Filter.Eventually.of_forall e)

private lemma heavyTail_integrable : Integrable heavyTail := by
  refine integrable_inv_four.mono' heavyTail_continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (heavyTail_pos v).le]
  exact (tail_real_bounds (‖v‖ ^ 2) (by positivity)).1

theorem heavyTail_admissible : Admissible heavyTail := by
  unfold Admissible
  refine ⟨heavyTail_continuous.measurable, fun v => (heavyTail_pos v).le,
    heavyTail_integrable, ?_⟩
  refine integrable_inv_four.mono'
    ((continuous_norm.pow 2).mul heavyTail_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  have h0 : 0 ≤ ‖v‖ ^ 2 * heavyTail v :=
    mul_nonneg (by positivity) (heavyTail_pos v).le
  rw [Real.norm_of_nonneg h0]
  exact (tail_real_bounds (‖v‖ ^ 2) (by positivity)).2

private lemma gVel_const_pos {δ : ℝ} (hd : 0 < δ) :
    0 < (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma gVel_nonneg' {δ : ℝ} (hd : 0 < δ) (u : Vel) : 0 ≤ gVel δ u := by
  unfold gVel
  exact mul_nonneg (gVel_const_pos hd).le (Real.exp_pos _).le

private lemma gVel_continuous (δ : ℝ) : Continuous (gVel δ) := by
  have h : Continuous (fun u : Vel => -‖u‖ ^ 2 / (2 * δ ^ 2)) :=
    ((continuous_norm.pow 2).neg).div_const _
  exact continuous_const.mul (Real.continuous_exp.comp h)

private lemma gVel_upper {δ : ℝ} (hd : 0 < δ) (u : Vel) :
    gVel δ u ≤ (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) := by
  have h0 : 0 ≤ ‖u‖ ^ 2 / (2 * δ ^ 2) := by positivity
  have h1 : -‖u‖ ^ 2 / (2 * δ ^ 2) ≤ 0 := by
    rw [neg_div]
    linarith
  have h2 : Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr h1
  unfold gVel
  calc (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) * Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))
      ≤ (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h2 (gVel_const_pos hd).le
    _ = (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) := mul_one _

private lemma gVel_lower {δ : ℝ} (hd : 0 < δ) (u : Vel) (hu : ‖u‖ ≤ 1) :
    (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) * Real.exp (-1 / (2 * δ ^ 2)) ≤ gVel δ u := by
  have h0 : 0 ≤ ‖u‖ := norm_nonneg u
  have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith
  have h2 : -1 ≤ -‖u‖ ^ 2 := by linarith
  have h3 : -1 / (2 * δ ^ 2) ≤ -‖u‖ ^ 2 / (2 * δ ^ 2) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  unfold gVel
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (gVel_const_pos hd).le

private lemma heavyTail_compare (v w : Vel) (h : ‖v - w‖ ≤ 1) :
    ((4 : ℝ)⁻¹) ^ 5 * heavyTail v ≤ heavyTail w := by
  have h1 : ‖w‖ ≤ ‖v‖ + ‖v - w‖ := by
    have h2 := norm_sub_le v (v - w)
    rwa [sub_sub_cancel] at h2
  have h2 : ‖w‖ ≤ ‖v‖ + 1 := by linarith
  have h3 : ‖w‖ ^ 2 ≤ (‖v‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h2 2
  have h4 : 1 + ‖w‖ ^ 2 ≤ 4 * (1 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg ‖v‖]
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h5 : (4 * (1 + ‖v‖ ^ 2))⁻¹ ≤ (1 + ‖w‖ ^ 2)⁻¹ := inv_anti₀ hw h4
  have h6 : ((4 * (1 + ‖v‖ ^ 2))⁻¹) ^ 5 ≤ ((1 + ‖w‖ ^ 2)⁻¹) ^ 5 :=
    pow_le_pow_left₀ (by positivity) h5 5
  rw [mul_inv, mul_pow] at h6
  exact h6

private lemma smooth_integrand_integrable {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    Integrable (fun w : Vel => gVel δ (v - w) * heavyTail w) := by
  have hc : Continuous (fun w : Vel => gVel δ (v - w) * heavyTail w) :=
    ((gVel_continuous δ).comp (continuous_const.sub continuous_id)).mul
      heavyTail_continuous
  refine (heavyTail_integrable.const_mul
    ((2 * Real.pi * δ^2) ^ (-3/2 : ℝ))).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  have h0 : 0 ≤ gVel δ (v - w) * heavyTail w :=
    mul_nonneg (gVel_nonneg' hd _) (heavyTail_pos w).le
  rw [Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (gVel_upper hd _) (heavyTail_pos w).le

theorem smooth_heavyTail_lower {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Vel, c * heavyTail v ≤ smooth δ heavyTail v := by
  obtain ⟨K, hK, hKle⟩ : ∃ K : ℝ, 0 < K ∧ ∀ v w : Vel, ‖v - w‖ ≤ 1 →
      K * heavyTail v ≤ gVel δ (v - w) * heavyTail w := by
    refine ⟨((2 * Real.pi * δ^2) ^ (-3/2 : ℝ) * Real.exp (-1 / (2 * δ ^ 2))) *
      ((4 : ℝ)⁻¹) ^ 5, ?_, ?_⟩
    · exact mul_pos (mul_pos (gVel_const_pos hd) (Real.exp_pos _)) (by positivity)
    · intro v w hvw
      rw [mul_assoc]
      exact mul_le_mul (gVel_lower hd _ hvw) (heavyTail_compare v w hvw)
        (mul_nonneg (by positivity) (heavyTail_pos v).le) (gVel_nonneg' hd _)
  have hV : 0 < (volume : Measure Vel).real (Metric.ball (0 : Vel) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos (volume : Measure Vel) (0 : Vel) one_pos).ne'
      measure_ball_lt_top.ne
  refine ⟨(volume : Measure Vel).real (Metric.ball (0 : Vel) 1) * K,
    mul_pos hV hK, fun v => ?_⟩
  have hnn : ∀ w : Vel,
      0 ≤ (Metric.ball v 1).indicator (fun _ : Vel => K * heavyTail v) w := by
    intro w
    exact Set.indicator_nonneg (fun _ _ => (mul_pos hK (heavyTail_pos v)).le) w
  have hpt : ∀ w : Vel,
      (Metric.ball v 1).indicator (fun _ : Vel => K * heavyTail v) w ≤
        gVel δ (v - w) * heavyTail w := by
    intro w
    by_cases hw : w ∈ Metric.ball v 1
    · rw [Set.indicator_of_mem hw]
      apply hKle
      have h1 : dist w v < 1 := Metric.mem_ball.mp hw
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.le
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (gVel_nonneg' hd _) (heavyTail_pos w).le
  have hg := smooth_integrand_integrable hd v
  have hm : Measurable
      ((Metric.ball v 1).indicator (fun _ : Vel => K * heavyTail v)) :=
    measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hi : Integrable
      ((Metric.ball v 1).indicator (fun _ : Vel => K * heavyTail v)) := by
    refine hg.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hnn w)]
    exact hpt w
  have hI : (∫ w : Vel, (Metric.ball v 1).indicator (fun _ : Vel => K * heavyTail v) w) ≤
      ∫ w : Vel, gVel δ (v - w) * heavyTail w := integral_mono hi hg hpt
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul,
    Measure.addHaar_real_ball_center] at hI
  calc (volume : Measure Vel).real (Metric.ball (0 : Vel) 1) * K * heavyTail v
      = (volume : Measure Vel).real (Metric.ball (0 : Vel) 1) * (K * heavyTail v) := by
        ring
    _ ≤ ∫ w : Vel, gVel δ (v - w) * heavyTail w := hI
    _ = smooth δ heavyTail v := rfl

end Kinetic
end
