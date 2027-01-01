module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GaussianApproximation
public import Kinetic.WeightedGaussian
public import Kinetic.SmoothPositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_admissible : Admissible (gVel 1) := by
  have hx : maxwellian 1 0 1 = gVel 1 := by
    funext v
    simp [maxwellian, gVel]
  rw [← hx]
  exact gaussian_weighted (fun _ hb => gaussian_space hb) _ _ zero_lt_one zero_lt_one

def weightedShift (δ : ℝ) (f : Density) (z : Pair) : ℝ :=
  ‖z.2 + δ • z.1‖^2 * (gVel 1 z.1 * f z.2)

def shiftMajor (f : Density) (z : Pair) : ℝ :=
  2 * (gVel 1 z.1 * (‖z.2‖^2 * f z.2) + (‖z.1‖^2 * gVel 1 z.1) * f z.2)

theorem energy_dominator {f : Density} (hf : Admissible f) : Integrable (shiftMajor f) := by
  have hg := gaussian_admissible
  exact ((hg.2.2.1.mul_prod hf.2.2.2).add (hg.2.2.2.mul_prod hf.2.2.1)).const_mul 2

theorem weightedShift_bound {f : Density} (hf : Admissible f)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (z : Pair) :
    ‖weightedShift δ f z‖ ≤ shiftMajor f z := by
  have hg := gaussian_admissible.2.1 z.1
  have hp := hf.2.1 z.2
  have h : ‖z.2 + δ • z.1‖ ≤ ‖z.2‖+‖z.1‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_left (norm_nonneg _) hd'
  have he : ‖z.2 + δ • z.1‖^2 ≤ 2 * (‖z.2‖^2 + ‖z.1‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖z.2‖-‖z.1‖)]
  rw [weightedShift, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg hg hp)).trans_eq ?_
  unfold shiftMajor
  ring

theorem weightedShift_measurable {f : Density} (hf : Measurable f) (δ : ℝ) :
    Measurable (weightedShift δ f) := by
  unfold weightedShift
  exact ((measurable_snd.add (measurable_fst.const_smul δ)).norm.pow_const (2:ℕ)).mul
    ((gaussian_admissible.1.comp measurable_fst).mul (hf.comp measurable_snd))

theorem energy_smooth {f : Density} (hf : Admissible f)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    Integrable (fun x => ‖x‖^2 * smooth δ f x) ∧
    energy (smooth δ f) = ∫ z, weightedShift δ f z := by
  have hi : Integrable (weightedShift δ f) :=
    (energy_dominator hf).mono' (weightedShift_measurable hf.1 δ).aestronglyMeasurable
      (ae_of_all _ (weightedShift_bound hf hd.le hd'))
  let μ : Measure Vel := volume
  have hid : MeasurePreserving id μ μ := ⟨measurable_id, by simp⟩
  have hg : Measurable (fun p : Pair => p.2 - δ • p.1) := by fun_prop
  have ht := hid.skew_product (μc := μ) (μd := μ) (g := fun y x => x-δ • y)
    hg (ae_of_all μ fun y => (measurePreserving_sub_right μ (δ • y)).map_eq)
  let p := fun z : Pair => ‖z.2‖^2 * (gVel 1 z.1 * f (z.2 - δ • z.1))
  have hh : Integrable p (μ.prod μ) := by
    simpa only [Function.comp_def, id, weightedShift, sub_add_cancel, p]
      using ht.integrable_comp_of_integrable hi
  have he : (fun x => ‖x‖^2 * smooth δ f x) = fun x => ∫ y, p (y,x) := by
    funext x
    rw [rescale_smooth hd, ← integral_const_mul]
  have he' : (∫ z, p z ∂μ.prod μ) = ∫ z, weightedShift δ f z := by
    rw [integral_prod p hh, Measure.volume_eq_prod Vel Vel, integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with y
    simpa only [weightedShift, p, sub_add_cancel] using
      integral_sub_right_eq_self (μ := μ) (fun v => weightedShift δ f (y,v)) (δ • y)
  unfold energy
  rw [he]
  exact ⟨hh.integral_prod_right, (integral_prod_symm p hh).symm.trans he'⟩

theorem smooth_energy_limit {f : Density} (hf : Admissible f) {δ : ℕ → ℝ}
    (hd : ∀ n, 0 < δ n) (hu : ∀ n, δ n ≤ 1) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => energy (smooth (δ n) f)) atTop (𝓝 (energy f)) := by
  have h := tendsto_integral_of_dominated_convergence (F := fun n => weightedShift (δ n) f)
    (f := fun z : Pair => gVel 1 z.1 * (‖z.2‖^2 * f z.2)) (shiftMajor f)
    (fun n => (weightedShift_measurable hf.1 _).aestronglyMeasurable) (energy_dominator hf)
    (fun n => ae_of_all _ (weightedShift_bound hf (hd n).le (hu n)))
  have he : (∫ z : Pair, gVel 1 z.1 * (‖z.2‖^2 * f z.2)) = energy f := by
    have he' := integral_prod_mul (μ := volume) (ν := volume) (gVel 1) (fun v => ‖v‖^2 * f v)
    rw [(vel_normalized zero_lt_one).2, one_mul] at he'
    exact he'
  rw [he] at h
  simp_rw [(energy_smooth hf (hd _) (hu _)).2]
  apply h
  filter_upwards with z
  have hl := (((ht.smul_const z.1).const_add z.2).norm.pow 2).mul_const (gVel 1 z.1 * f z.2)
  simpa only [zero_smul, add_zero, weightedShift, mul_left_comm] using hl

end Kinetic
end
