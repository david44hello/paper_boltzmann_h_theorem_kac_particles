module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SmoothBounded

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def thetaDens (f : Density) (v : Vel) : ℝ := f v * Real.log (f v) - f v

def perturb (η : ℝ) (f m : Density) : Density := fun v => f v + η * m v

theorem perturb_admissible {f m : Density} (hf : Admissible f) (hm : Admissible m)
    {η : ℝ} (hη : 0 ≤ η) : Admissible (perturb η f m) := by
  refine ⟨hf.1.add (hm.1.const_mul _), fun x =>
    add_nonneg (hf.2.1 x) (mul_nonneg hη (hm.2.1 x)),
    hf.2.2.1.add (hm.2.2.1.const_mul _), ?_⟩
  refine (hf.2.2.2.add (hm.2.2.2.const_mul η)).congr ?_
  filter_upwards with v
  simp only [Pi.add_apply, perturb]
  ring

theorem perturb_measures {f m : Density} (hf : Admissible f) (hm : Admissible m)
    (η : ℝ) :
    mass (perturb η f m) = mass f + η * mass m ∧
    energy (perturb η f m) = energy f + η * energy m := by
  constructor
  · unfold perturb mass
    rw [integral_add hf.2.2.1 (hm.2.2.1.const_mul η), integral_const_mul]
  · unfold energy
    rw [← integral_const_mul, ← integral_add hf.2.2.2 (hm.2.2.2.const_mul η)]
    apply integral_congr_ae
    filter_upwards with v
    unfold perturb
    ring

theorem smooth_perturb {f m : Density} (hf : Admissible f) (hm : Admissible m)
    (η : ℝ) {δ : ℝ} (hd : 0 < δ) :
    smooth δ (perturb η f m) = perturb η (smooth δ f) (smooth δ m) := by
  funext v
  simp only [perturb, smooth]
  rw [← integral_const_mul, ← integral_add (smooth_point_integrable hf.2.2.1 hd v)
    ((smooth_point_integrable hm.2.2.1 hd v).const_mul η)]
  apply integral_congr_ae
  filter_upwards with w
  ring

theorem theta_measurable {f : Density} (hf : Measurable f) :
    Measurable (thetaDens f) := (hf.mul hf.log).sub hf

def thetaDom (C : ℝ) (f : Density) (v : Vel) : ℝ :=
  (|C| + 1) * f v + ‖v‖^2 * f v + gaussianFloor v

theorem thetaDom_integrable (C : ℝ) {f : Density} (hf : Admissible f) :
    Integrable (thetaDom C f) :=
  ((hf.2.2.1.const_mul _).add hf.2.2.2).add floor_integrable

theorem theta_control {f g : Density} {C : ℝ} (hf : ∀ v, 0 ≤ f v)
    (hle : ∀ v, f v ≤ g v) (hub : ∀ v, f v ≤ C) (v : Vel) :
    ‖thetaDens f v‖ ≤ thetaDom C g v := by
  have hx := hf v
  have hg := hx.trans (hle v)
  have hu := mul_le_mul (hle v) (le_abs_self C)
    (hx.trans (hub v)) hg
  have hp := mul_le_mul_of_nonneg_left (hle v) (sq_nonneg ‖v‖)
  have hlog : f v * Real.log (f v) ≤ f v * C := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos h).trans
      (by linarith only [hub v])) h.le
  have hn := negative_entropy_bound (f v) (‖v‖^2) hx
  have he := (Real.exp_pos (-‖v‖^2)).le
  rw [Real.norm_eq_abs, abs_le]
  unfold thetaDens thetaDom gaussianFloor
  constructor <;> nlinarith [hle v, mul_nonneg (abs_nonneg C) hg, mul_nonneg (sq_nonneg ‖v‖) hg]

theorem theta_integrable {f : Density} {C : ℝ} (hf : Admissible f) (hu : ∀ v, f v ≤ C) :
    Integrable (thetaDens f) :=
  (thetaDom_integrable C hf).mono' (theta_measurable hf.1).aestronglyMeasurable
    (ae_of_all _ (theta_control hf.2.1 (fun _ => le_rfl) hu))

theorem theta_perturb_limit {f m : Density} {C : ℝ} (hf : Admissible f) (hm : Admissible m)
    (hub : ∀ v, f v + m v ≤ C) {η : ℕ → ℝ} (hp : ∀ n, 0 ≤ η n)
    (hu : ∀ n, η n ≤ 1) (ht : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => ∫ v, thetaDens (perturb (η n) f m) v) atTop (𝓝 (entropy f - mass f)) := by
  have hb : ∀ v, f v ≤ C := fun v => (le_add_of_nonneg_right (hm.2.1 v)).trans (hub v)
  have he : EntropyFinite f := by
    refine ((theta_integrable hf hb).add hf.2.2.1).congr ?_
    filter_upwards with v
    simp [thetaDens]
  have eq : entropy f - mass f = ∫ v, thetaDens f v := (integral_sub he hf.2.2.1).symm
  rw [eq]
  refine tendsto_integral_of_dominated_convergence (thetaDom C (perturb 1 f m))
    (fun n => (theta_measurable (perturb_admissible hf hm (hp n)).1).aestronglyMeasurable)
    (thetaDom_integrable _ (perturb_admissible hf hm zero_le_one)) ?_ ?_
  · intro n
    have hl (v) : perturb (η n) f m v ≤ perturb 1 f m v :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu n) (hm.2.1 v))
    exact ae_of_all _ (theta_control (perturb_admissible hf hm (hp n)).2.1 hl
      (fun v => (hl v).trans (by simpa only [perturb, one_mul] using hub v)))
  · filter_upwards with v
    have ht' : Tendsto (fun n => perturb (η n) f m v) atTop (𝓝 (f v)) := by
      simpa only [perturb, zero_mul, add_zero] using (ht.mul_const (m v)).const_add (f v)
    exact (Real.continuous_mul_log.continuousAt.tendsto.comp ht').sub ht'

end Kinetic
end
