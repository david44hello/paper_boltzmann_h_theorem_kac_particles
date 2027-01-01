module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.SymmetryKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma gaussian_integral_vel (b : ℝ) (hb : 0 < b) :
    (∫ v : Vel, Real.exp (-b * ‖v‖ ^ 2)) =
      (Real.pi / b) ^ (3 / 2 : ℝ) := by
  have hbc : 0 < (b : ℂ).re := by simpa using hb
  apply Complex.ofReal_injective
  rw [Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
  first
  | rw [← integral_complex_ofReal]
  | rw [← integral_ofReal]
  simpa [Vel, finrank_euclideanSpace, Complex.ofReal_exp] using
    (GaussianFourier.integral_cexp_neg_mul_sq_norm_add hbc (0 : ℂ) (0 : Vel))

private lemma gaussian_unit (a : ℝ) (ha : 0 < a) (x : Vel) :
    (∫⁻ v : Vel, ENNReal.ofReal
      ((Real.pi * a) ^ (-3 / 2 : ℝ) * Real.exp (-‖v - x‖ ^ 2 / a))) = 1 := by
  let f : Vel → ℝ := fun v =>
    (Real.pi * a) ^ (-3 / 2 : ℝ) * Real.exp (-‖v‖ ^ 2 / a)
  have he (v : Vel) : -‖v‖ ^ 2 / a = -a⁻¹ * ‖v‖ ^ 2 := by
    rw [div_eq_mul_inv]
    ring
  have hf : (∫ v : Vel, f (v - x)) = 1 := by
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self]
    dsimp [f]
    rw [integral_const_mul]
    simp_rw [he]
    rw [gaussian_integral_vel a⁻¹ (inv_pos.mpr ha), div_inv_eq_mul,
      ← Real.rpow_add (mul_pos Real.pi_pos ha),
      show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero]
  have hint : Integrable (fun v : Vel => f (v - x)) := by
    by_contra hn
    rw [integral_undef hn] at hf
    exact zero_ne_one hf
  have hnonneg : ∀ᵐ v : Vel, 0 ≤ f (v - x) := by
    filter_upwards with v
    dsimp [f]
    positivity
  change (∫⁻ v : Vel, ENNReal.ofReal (f (v - x))) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hf,
    ENNReal.ofReal_one]

theorem center_unit {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    (∫⁻ c : Vel, ENNReal.ofReal (gCenter δ (c-x))) = 1 := by
  exact gaussian_unit (δ ^ 2) (by positivity) x

theorem relative_unit {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    (∫⁻ k : Vel, ENNReal.ofReal (gRel δ (k-x))) = 1 := by
  have h : 4 * Real.pi * δ ^ 2 = Real.pi * (4 * δ ^ 2) := by ring
  simpa only [gRel, h] using gaussian_unit (4 * δ ^ 2) (by positivity) x

end Kinetic
end
