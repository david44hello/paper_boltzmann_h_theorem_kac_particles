module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SmallCollision
public import Kinetic.ImpactGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

def pairSlope (φ : Density) (c k : Vel) := (1/2:ℝ) • gradientDifference φ c k

theorem pairSlope_derivative {φ : Density} (h : IsTest φ) (c k : Vel) :
    HasFDerivAt (pairTest φ c) (pairSlope φ c k) k := by
  let L : Vel →L[ℝ] Vel := (1/2:ℝ) • ContinuousLinearMap.id ℝ Vel
  have hp := (L.hasFDerivAt (x := k)).const_add c
  have hm := (L.hasFDerivAt (x := k)).const_sub c
  have hd := h.1.differentiable (by simp)
  have ha := (hd (c+L k)).hasFDerivAt.comp k hp
  have hb := (hd (c-L k)).hasFDerivAt.comp k hm
  refine (ha.add hb).congr_fderiv ?_
  ext x
  simp [L,pairSlope,gradientDifference]
  ring

theorem pairSlope_norm {φ : Density} {M : ℝ} (h : GradientBound φ M) (c k : Vel) :
    ‖pairSlope φ c k‖ ≤ M * ‖k‖ := by
  rw [pairSlope,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (gradientDifference_norm h _ _)

theorem pairSlope_lip {φ : Density} {M : ℝ} (h : GradientBound φ M) (c k l : Vel) :
    ‖pairSlope φ c l - pairSlope φ c k‖ ≤ M * ‖l-k‖ := by
  rw [pairSlope,pairSlope,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (gradientDifference_lip h _ _ _)

theorem pair_remainder {φ : Density} {M : ℝ} (h : IsTest φ) (hM : 0 ≤ M)
    (hb : GradientBound φ M) (c k l : Vel) :
    |pairTest φ c l - pairTest φ c k - pairSlope φ c k (l-k)| ≤ M * ‖l-k‖^2 := by
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (s := Metric.closedBall k ‖l-k‖) (fun x _ => (pairSlope_derivative h c x).hasFDerivWithinAt)
    ?_ (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall,dist_eq_norm])
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  exact (pairSlope_lip hb c k x).trans (mul_le_mul_of_nonneg_left hx hM)

theorem impact_jump_bound {φ : Density} {M : ℝ} (h : IsTest φ) (hM : 0 ≤ M)
    (hb : GradientBound φ M) (z : Collision) :
    |jump φ z| ≤ M * (impact z * ‖z.1.2‖^2) := by
  let k := z.1.2
  let l := ‖k‖ • z.2.val
  have he : ‖l‖ = ‖k‖ := norm_direction_scaled k z.2
  have hx : |jump φ z| ≤ (M * ‖k‖) * ‖l-k‖ := by
    rw [← Real.norm_eq_abs]
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (s := Metric.closedBall (0:Vel) ‖k‖) (f := pairTest φ z.1.1) (x := k) (y := l)
      (fun x _ => (pairSlope_derivative h _ x).hasFDerivWithinAt) ?_ (convex_closedBall _ _)
      (mem_closedBall_zero_iff.mpr le_rfl) (mem_closedBall_zero_iff.mpr he.le)
    intro x hx
    exact (pairSlope_norm hb _ x).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) hM)
  exact hx.trans ((mul_le_mul_of_nonneg_left (impact_chord k z.2)
    (by positivity : 0 ≤ M * ‖k‖)).trans_eq (by unfold k impact; ring))

end Kinetic
end
