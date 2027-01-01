module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GvelRegular
public import Kinetic.GaussianTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem gaussian_scale {δ a b : ℝ} (hd : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (v : Vel) :
    ((a*δ^2)^(-3/2:ℝ) * Real.exp (-‖δ • v‖^2/(b*δ^2))) =
      (δ^3)⁻¹ * (a^(-3/2:ℝ) * Real.exp (-‖v‖^2/b)) := by
  have hs : (δ^2)^(-3/2:ℝ) = (δ^3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le,
      show ((2 : ℕ) : ℝ) * (-3/2:ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hd.le, Real.rpow_natCast]
  have hq : -‖δ • v‖^2/(b*δ^2) = -‖v‖^2/b := by
    rw [norm_smul, Real.norm_of_nonneg hd.le, mul_pow]
    field_simp
  rw [Real.mul_rpow ha.le (sq_nonneg _), hs, hq, mul_comm (a ^ _), mul_assoc]

theorem velocity_scaling {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    gVel δ (δ • v) = (δ^3)⁻¹ * gVel 1 v := by
  simpa [gVel] using gaussian_scale hd (a := 2*Real.pi) (b := 2)
    (by positivity) (by positivity) v

theorem center_scaling {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    gCenter δ (δ • v) = (δ^3)⁻¹ * gCenter 1 v := by
  simpa [gCenter] using gaussian_scale hd (a := Real.pi) (b := 1)
    (by positivity) (by positivity) v

theorem relative_scaling {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) (v : Vel) :
    gRel (s*δ) (δ • v) = (δ^3)⁻¹ * gRel s v := by
  simpa only [gRel, mul_pow s δ, ← mul_assoc] using
    gaussian_scale hd (a := 4*Real.pi*s^2) (b := 4*s^2) (by positivity) (by positivity) v

def scaledPair (δ s : ℝ) (z : Pair) : ℝ := gCenter δ z.1 * gRel (s*δ) z.2

theorem pair_scaling {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) (z : Pair) :
    scaledPair δ s (δ • z) = (δ^6)⁻¹ * scaledPair 1 s z := by
  simp only [scaledPair, Prod.smul_fst, Prod.smul_snd, center_scaling hd, relative_scaling hd hs,
    mul_one, ← inv_pow]
  ring

theorem rescale_convolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {q r : E → ℝ} (f : E → ℝ)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ y, r (δ • y) = (δ ^ Module.finrank ℝ E)⁻¹ * q y)
    (x : E) :
    (∫ z, r (x-z) * f z ∂μ) = ∫ y, q y * f (x-δ • y) ∂μ := by
  let g := fun y => r y * f (x-y)
  have ht : (∫ z, r (x-z) * f z ∂μ) = ∫ y, g y ∂μ := by
    simpa only [g, sub_sub_cancel] using integral_sub_left_eq_self g x (μ := μ)
  rw [ht]
  have e := μ.integral_comp_smul_of_nonneg g δ (hR := hd.le)
  simp only [g, hs, smul_eq_mul, mul_assoc, integral_const_mul] at e
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hd.ne')) e).symm

end Kinetic
end
