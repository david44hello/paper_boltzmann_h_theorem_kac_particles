module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NearMoment
public import Kinetic.CenterAbsolute
public import Kinetic.CenterWeight
public import Kinetic.SphericalBound
public import Kinetic.SpherePolar

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def smallIntegrand (δ : ℝ) (U : Pair → ℝ) (c k : Vel) (z : Pair) : ℝ :=
  damping δ c z * (Real.cosh (crossArg δ k z.2) - 1) * centeredSmall δ U z

def smallFlux (δ : ℝ) (U : Pair → ℝ) (c k : Vel) : ℝ :=
  gRel δ k * ∫ z, smallIntegrand δ U c k z

def gain (δ : ℝ) (k : Vel) : ℝ := ‖k‖^2 / δ^4 * Real.exp (‖k‖/(2*δ))

theorem gain_nonneg (δ : ℝ) (k : Vel) : 0 ≤ gain δ k := by unfold gain; positivity

theorem smallIntegrand_bound {δ : ℝ} (hd : 0 < δ) (U : Pair → ℝ) (c k : Vel) (z : Pair) :
    |smallIntegrand δ U c k z| ≤
      gain δ k * (nearWeight δ c z * |U z-radialMean U z|) := by
  by_cases hz : ‖z.2‖ < δ
  · have hc := (center_bound hd (c-z.1)).1.le
    have h := mul_le_mul_of_nonneg_left (center_flux_gain hd k z.2 hz.le)
      (mul_nonneg hc (abs_nonneg (U z-radialMean U z)))
    simp only [smallIntegrand, damping, centeredSmall, gain, nearWeight, if_pos hz, abs_mul,
      abs_of_nonneg hc]
    rw [abs_mul] at h
    convert h using 1 <;> ring
  · simp [smallIntegrand, centeredSmall, nearWeight, hz]

theorem centered_gain {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hu : Measurable U)
    (hmu : Measurable (centeredSmall δ U)) (c k : Vel)
    (hi : Integrable (fun z => nearWeight δ c z * |U z|)) :
    Integrable (smallIntegrand δ U c k) ∧
    |smallFlux δ U c k| ≤ gRel δ k *
      (gain δ k * (2 * ∫ z, nearWeight δ c z * |U z|)) := by
  have hmean := spherical_weight_bound hu (nearWeight_measurable δ c) (nearWeight_nonneg hd c)
    (nearWeight_radial δ c) (fun f hf => spherical_bound f hf sphere_polar)
  obtain ⟨hi', hb⟩ := weighted_center hu (nearWeight_measurable δ c)
    (nearWeight_nonneg hd c) hi hmean
  have hm : Measurable (smallIntegrand δ U c k) := by
    unfold smallIntegrand
    refine Measurable.mul ?_ hmu
    unfold damping gCenter radialFactor crossArg
    fun_prop
  have hx := hi'.const_mul (gain δ k)
  have ha : Integrable (smallIntegrand δ U c k) := by
    apply hx.mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact smallIntegrand_bound hd U c k z
  refine ⟨ha, ?_⟩
  rw [smallFlux, abs_mul, abs_of_pos (rel_bound hd _).1]
  apply mul_le_mul_of_nonneg_left _ (rel_bound hd _).1.le
  refine le_trans abs_integral_le_integral_abs ?_
  refine (integral_mono ha.abs hx (smallIntegrand_bound hd U c k)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (gain_nonneg δ k)

end Kinetic
end
