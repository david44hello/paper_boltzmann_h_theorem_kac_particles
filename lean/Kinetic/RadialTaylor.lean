module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialFullWeight
public import Kinetic.MomentRecovery

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

open scoped ContDiff

def remainder (φ : Density) (v : Vel) := φ v - φ 0 - fderiv ℝ φ 0 v

theorem remainder_smooth {φ : Density} (h : IsTest φ) :
    ContDiff ℝ ∞ (remainder φ) :=
  (h.1.sub contDiff_const).sub (fderiv ℝ φ 0).contDiff

theorem remainder_quadratic {φ : Density} (h : IsTest φ) :
    QuadraticTest (remainder φ) := by
  obtain ⟨M,hM,_,hl⟩ := compact_test_bound h
  refine ⟨(remainder_smooth h).continuous.measurable,M,hM,?_⟩
  intro v
  have hd := h.1.differentiable (by simp)
  have he : ‖φ v - φ 0 - fderiv ℝ φ 0 (v-0)‖ ≤ M * ‖v-0‖ * ‖v-0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (s := Metric.closedBall (0:Vel) ‖v-0‖)
      (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) ?_ (convex_closedBall _ _)
      (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall,dist_eq_norm])
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    exact (hl x 0).trans (mul_le_mul_of_nonneg_left hx hM)
  simpa only [sub_zero,remainder,sq,mul_assoc] using he

theorem jump_rem (φ : Density) (z : Collision) : jump (remainder φ) z = jump φ z := by
  simp only [jump,pairTest,remainder,map_add,map_sub]
  ring

theorem odd_vanish {u : Density} (hr : Matter.radial u) (L : Vel →L[ℝ] ℝ) :
    (∫ v, L v * u v) = 0 := by
  let R : Vel ≃ₗᵢ[ℝ] Vel := LinearIsometryEquiv.neg ℝ
  have hn : ∀ᵐ v, u (-v) = u v := rotate_ae hr R
  have he : (∫ v, L v * u v) = -(∫ v, L v * u v) := by
    rw [← integral_neg]
    refine (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun v => L v * u v)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hn] with v hv
    change L (-v) * u (-v) = _
    rw [map_neg,hv,neg_mul]
  linarith only [he]

theorem remainder_int {φ u : Density} (h : IsTest φ) (hu : Admissible u)
    (hr : Matter.radial u) :
    Integrable (fun v => φ v * u v) ∧ Integrable (fun v => remainder φ v * u v) ∧
    (∫ v, remainder φ v * u v) = (∫ v, φ v * u v) - φ 0 * mass u := by
  obtain ⟨C,hC⟩ := h.2.exists_bound_of_continuous h.1.continuous
  have hi : Integrable (fun v => φ v * u v) :=
    hu.2.2.1.bdd_mul h.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hc := hu.2.2.1.const_mul (φ 0)
  have hj := (linear_moment hu (fderiv ℝ φ 0)).1
  have hk : Integrable (fun v => φ v * u v - φ 0 * u v) := hi.sub hc
  simp only [remainder,sub_mul]
  refine ⟨hi,hk.sub hj,?_⟩
  rw [integral_sub hk hj,integral_sub hi hc,odd_vanish hr,sub_zero,integral_const_mul]
  rfl

end Radial

end Kinetic
end
