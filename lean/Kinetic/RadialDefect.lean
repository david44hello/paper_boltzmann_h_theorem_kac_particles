module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationCutLimit
public import Kinetic.CoshFactor
public import Kinetic.InvariantDrop

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def reflectedWeight (δ : ℝ) (c k : Vel) (z : Pair) :=
  (smoothWeight δ c k z + smoothWeight δ c (-k) z) / 2

def radialDefect (δ : ℝ) (U : Pair → ℝ) (c k : Vel) (z : Pair) :=
  gRel δ k * smallIntegrand δ U c k z -
    (reflectedWeight δ c k z - gRel δ k * damping δ c z) * innerFlux δ U z

theorem reflectedWeight_cosh {δ : ℝ} (hd : 0 < δ) (c k : Vel) (z : Pair) :
    reflectedWeight δ c k z =
      gRel δ k * damping δ c z * Real.cosh (crossArg δ k z.2) := by
  have eq : gRel δ (-k-z.2) = gRel δ (k+z.2) := by
    rw [show -k-z.2 = -(k+z.2) by abel]
    simp only [gRel,norm_neg]
  unfold reflectedWeight smoothWeight damping
  rw [eq, ← mul_add, mul_div_assoc, gaussian_even hd]
  ring

theorem defect_expression {δ : ℝ} (hd : 0 < δ) (c k : Vel) (U : Pair → ℝ) (z : Pair) :
    radialDefect δ U c k z =
      if ‖z.2‖ < δ then
        -(gRel δ k * damping δ c z * (Real.cosh (crossArg δ k z.2) - 1) * radialMean U z)
      else 0 := by
  rw [radialDefect,reflectedWeight_cosh hd]
  by_cases h : ‖z.2‖ < δ
  · simp only [smallIntegrand, centeredSmall, innerFlux, outerFlux, if_pos h, if_neg h.not_ge]
    ring
  · simp [smallIntegrand,centeredSmall,innerFlux,outerFlux,h,le_of_not_gt h]

theorem radialDefect_invariant {δ : ℝ} (hd : 0 < δ) (U : Pair → ℝ)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) :
    (∫ z, radialDefect δ U c (R k) z) = ∫ z, radialDefect δ U c k z := by
  rw [← rotate_integral R (radialDefect δ U c (R k))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [defect_expression hd,turn, R.norm_map, radialMean, gRel, damping, radialFactor,
    crossArg,R.inner_map_map]

theorem inner_integrable {U : Pair → ℝ} (hi : Integrable U) (δ : ℝ) :
    Integrable (innerFlux δ U) := by
  have h : Integrable (outerFlux δ U) :=
    hi.indicator (measurableSet_le measurable_const measurable_snd.norm)
  exact hi.sub h

theorem weighted_inner {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hi : Integrable U) (c : Vel) :
    Integrable (fun z => damping δ c z * innerFlux δ U z) := by
  have hm : Measurable (damping δ c) := by unfold damping gCenter radialFactor; fun_prop
  refine (inner_integrable hi δ).bdd_mul (c := (Real.pi*δ^2)^(-3/2:ℝ))
    hm.aestronglyMeasurable ?_
  filter_upwards with z
  have hp := (center_bound hd (c-z.1)).1.le
  have hq : radialFactor δ z.2 ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [damping, Real.norm_of_nonneg (mul_nonneg hp (show 0 ≤ radialFactor δ z.2 from (Real.exp_pos _).le))]
  exact (mul_le_of_le_one_right hp hq).trans (center_bound hd _).2

def reflectedSmooth (δ : ℝ) (U : Pair → ℝ) (c k : Vel) :=
  (smoothPair δ U c k + smoothPair δ U c (-k)) / 2

theorem reflected_integral {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hi : Integrable U)
    (c k : Vel) :
    Integrable (fun z => reflectedWeight δ c k z * U z) ∧
    (∫ z, reflectedWeight δ c k z * U z) = reflectedSmooth δ U c k := by
  have hh (l) : Integrable (fun z => smoothWeight δ c l z * U z) := pair_integrable hi hd c l false
  have he : (fun z => reflectedWeight δ c k z * U z) = fun z =>
      (smoothWeight δ c k z * U z + smoothWeight δ c (-k) z * U z) / 2 := by
    funext z
    unfold reflectedWeight
    ring
  rw [he]
  refine ⟨((hh k).add (hh (-k))).div_const _,?_⟩
  rw [integral_div,integral_add (hh _) (hh _)]
  rfl

theorem defect_integral {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hi : Integrable U)
    (c k : Vel) (hs : Integrable (smallIntegrand δ U c k)) :
    (∫ z, radialDefect δ U c k z) = smallFlux δ U c k -
      (reflectedSmooth δ (innerFlux δ U) c k - gRel δ k *
        ∫ z, damping δ c z * innerFlux δ U z) := by
  obtain ⟨hr,he⟩ := reflected_integral hd (inner_integrable hi δ) c k
  have hv := (weighted_inner hd hi c).const_mul (gRel δ k)
  have h : Integrable (fun z => (reflectedWeight δ c k z - gRel δ k * damping δ c z)
      * innerFlux δ U z) := by
    refine (hr.sub hv).congr ?_
    filter_upwards with z
    simp only [Pi.sub_apply]
    ring
  unfold radialDefect smallFlux
  rw [integral_sub (hs.const_mul _) h, integral_const_mul]
  congr 1
  rw [← he, ← integral_const_mul, ← integral_sub hr hv]
  apply integral_congr_ae
  filter_upwards with z
  ring

end Kinetic
end
