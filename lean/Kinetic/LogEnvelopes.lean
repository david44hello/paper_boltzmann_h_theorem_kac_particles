module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.VelocityLog
public import Kinetic.ArcWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem log_translate_bound {x u c k : Vel} (hu : ‖u‖ ≤ ‖c‖ + ‖k‖) :
    1 + Real.log (1+‖x‖^2) ≤
      10 * (1 + Real.log (1+4*‖c‖^2+‖k‖^2)) * (1+‖x-u‖^2) := by
  have h₀ : ‖x‖ ≤ ‖x-u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-u) u
  have hq : ‖x‖^2 ≤ 2*‖x-u‖^2 + 2*‖u‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₀ 2, sq_nonneg (‖x-u‖-‖u‖)]
  have hp : ‖u‖^2 ≤ 2*‖c‖^2 + 2*‖k‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (‖c‖-‖k‖)]
  let A := 1 + 4*‖c‖^2 + ‖k‖^2
  let L := 1 + ‖x-u‖^2
  have hA : 1 ≤ A := by unfold A; linarith [sq_nonneg ‖c‖,sq_nonneg ‖k‖]
  have hL : 1 ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  have hA' := zero_lt_one.trans_le hA
  have hL' := zero_lt_one.trans_le hL
  have hb : 1 + ‖x‖^2 ≤ 4 * A * L := by
    have hh : 0 ≤ (A-1)*(L-1) := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hL)
    unfold A L at *
    nlinarith only [hh,hq,hp,sq_nonneg ‖c‖,sq_nonneg ‖x-u‖]
  have hx := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hL'.ne', Real.log_mul (by norm_num) hA'.ne'] at hx
  change _ ≤ 10 * (1 + Real.log A) * L
  nlinarith only [hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Real.log_le_sub_one_of_pos hL',Real.log_nonneg hA,hL,
    mul_nonneg (Real.log_nonneg hA) (sub_nonneg.mpr hL)]

theorem gaussian_at_width {δ : ℝ} (hd : 0 < δ) : Admissible (gVel δ) := by
  have h : maxwellian 1 0 (δ^2) = gVel δ := by
    funext v
    simp [maxwellian,gVel]
  rw [← h]
  exact gaussian_weighted (fun _ hb => gaussian_space hb) _ _ zero_lt_one (by positivity)

def wideMoment (δ : ℝ) (v : Vel) := (1 + ‖v‖^2) * gVel δ v

theorem wideMoment_integrable {δ : ℝ} (hd : 0 < δ) : Integrable (wideMoment δ) := by
  have h := gaussian_at_width hd
  refine (h.2.2.1.add h.2.2.2).congr ?_
  filter_upwards with v
  simp [wideMoment,add_mul]

theorem wideMoment_nonneg {δ : ℝ} (hd : 0 < δ) (v : Vel) : 0 ≤ wideMoment δ v :=
  mul_nonneg (by positivity) ((gaussian_at_width hd).2.1 v)

theorem wideMoment_translate {δ : ℝ} (hd : 0 < δ) (u : Vel) :
    Integrable (fun x => wideMoment δ (x-u)) ∧
    (∫ x, wideMoment δ (x-u)) = ∫ x, wideMoment δ x :=
  ⟨(wideMoment_integrable hd).comp_sub_right u,
    integral_sub_right_eq_self (μ := volume) _ u⟩

theorem vel_weight_shift {δ : ℝ} (hd : 0 < δ) {u : Vel} {z : Pair}
    (hu : ‖u‖ ≤ ‖z.1‖ + ‖z.2‖) (x : Vel) :
    velocityLog x * gVel δ (x-u) ≤ 10 * arcLog z * wideMoment δ (x-u) := by
  unfold wideMoment
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_translate_bound hu) ((gaussian_at_width hd).2.1 _)

end Kinetic
end
