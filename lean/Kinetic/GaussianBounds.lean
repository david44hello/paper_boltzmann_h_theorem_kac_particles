module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Smoothing
public import Kinetic.CoshFactor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem center_bound {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    0 < gCenter δ x ∧ gCenter δ x ≤ (Real.pi * δ^2) ^ (-3/2 : ℝ) := by
  unfold gCenter
  constructor
  · positivity
  · exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))

theorem rel_bound {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    0 < gRel δ x ∧ gRel δ x ≤ (4 * Real.pi * δ^2) ^ (-3/2 : ℝ) := by
  unfold gRel
  constructor
  · positivity
  · exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))

theorem damping_integrable {F : Pair → ℝ} (hf : Integrable F) {δ : ℝ} (hd : 0 < δ)
    (c : Vel) :
    Integrable (fun z => damping δ c z * F z) := by
  have hb (z : Pair) : ‖damping δ c z‖ ≤ (Real.pi * δ^2) ^ (-3/2 : ℝ) := by
    unfold damping radialFactor
    have hp := center_bound hd (c-z.1)
    rw [Real.norm_of_nonneg (mul_nonneg hp.1.le (Real.exp_pos _).le)]
    exact le_trans (mul_le_of_le_one_right hp.1.le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))) hp.2
  have hm : Measurable (damping δ c) := by
    unfold damping radialFactor gCenter
    fun_prop
  exact hf.bdd_mul hm.aestronglyMeasurable (ae_of_all volume hb)

theorem pair_integrable {F : Pair → ℝ} (hf : Integrable F) {δ : ℝ} (hd : 0 < δ)
    (c k : Vel) (sign : Bool) :
    Integrable (fun z : Pair => gCenter δ (c-z.1) *
      gRel δ (if sign then k+z.2 else k-z.2) * F z) := by
  let m := fun z : Pair => gCenter δ (c-z.1) * gRel δ (if sign then k+z.2 else k-z.2)
  have hb (z : Pair) : ‖m z‖ ≤
      (Real.pi * δ^2) ^ (-3/2 : ℝ) * (4 * Real.pi * δ^2) ^ (-3/2 : ℝ) := by
    have hc := center_bound hd (c-z.1)
    have hk := rel_bound hd (if sign then k+z.2 else k-z.2)
    rw [Real.norm_of_nonneg (mul_nonneg hc.1.le hk.1.le)]
    exact mul_le_mul hc.2 hk.2 hk.1.le (by positivity)
  have hm : Measurable m := by
    unfold m gCenter gRel
    cases sign <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop
  exact hf.bdd_mul hm.aestronglyMeasurable (ae_of_all volume hb)
end Kinetic
end
