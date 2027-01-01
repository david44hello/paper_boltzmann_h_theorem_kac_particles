module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeSphere
public import Kinetic.AxialCancellation
public import Kinetic.VelocityBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

/-- Smooth functions with bounded first and second derivatives. No decay is required. -/
structure Mild (φ : Density) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nn : 0 ≤ B
  der : ∀ v, ‖fderiv ℝ φ v‖ ≤ B
  lip : GradientBound φ B

namespace Mild

variable {φ : Density} {B : ℝ}

theorem mono (h : Mild φ B) {A : ℝ} (hA : B ≤ A) : Mild φ A :=
  ⟨h.smooth,h.nn.trans hA,fun v => (h.der v).trans hA,fun v w => (h.lip v w).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))⟩

theorem of_test (h : IsTest φ) : ∃ B, Mild φ B := by
  obtain ⟨B,hB,hd,hg⟩ := compact_test_bound h
  exact ⟨B,h.1,hB,hd,hg⟩

theorem jump_meas (h : Mild φ B) : Measurable (jump φ) := by
  have hm := h.smooth.continuous.measurable
  unfold jump pairTest
  exact ((hm.comp (by fun_prop)).add (hm.comp (by fun_prop))).sub
    ((hm.comp (by fun_prop)).add (hm.comp (by fun_prop)))

theorem slope_derivative (h : Mild φ B) (c k : Vel) : HasFDerivAt (pairTest φ c) (pairSlope φ c k) k := by
  let L : Vel →L[ℝ] Vel := (1/2:ℝ) • ContinuousLinearMap.id ℝ Vel
  have hp := (L.hasFDerivAt (x := k)).const_add c
  have hm := (L.hasFDerivAt (x := k)).const_sub c
  have hd := h.smooth.differentiable (by simp)
  have ha := (hd (c+L k)).hasFDerivAt.comp k hp
  have hb := (hd (c-L k)).hasFDerivAt.comp k hm
  refine (ha.add hb).congr_fderiv ?_
  ext x
  simp [L,pairSlope,gradientDifference]
  ring

theorem first (h : Mild φ B) (z : Collision) : |jump φ z| ≤ B * (impact z * ‖z.1.2‖) := by
  have hb (u : Vel) : ‖pairSlope φ z.1.1 u‖ ≤ B := by
    unfold pairSlope gradientDifference
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (h.der _) (h.der _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    ring
  rw [← Real.norm_eq_abs]
  exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := univ) (f := pairTest φ z.1.1) (x := z.1.2) (y := ‖z.1.2‖ • z.2.val)
    (fun x _ => (h.slope_derivative _ x).hasFDerivWithinAt) (fun x _ => hb x)
    convex_univ (mem_univ _) (mem_univ _)).trans
    (mul_le_mul_of_nonneg_left (impact_chord _ _) h.nn)

theorem second (h : Mild φ B) (z : Collision) : |jump φ z| ≤ B * (impact z * ‖z.1.2‖^2) := by
  let k := z.1.2
  let l := ‖k‖ • z.2.val
  have he : ‖l‖ = ‖k‖ := norm_direction_scaled k z.2
  have hx : |jump φ z| ≤ (B * ‖k‖) * ‖l-k‖ := by
    rw [← Real.norm_eq_abs]
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (s := Metric.closedBall (0:Vel) ‖k‖) (f := pairTest φ z.1.1) (x := k) (y := l)
      (fun x _ => (h.slope_derivative _ x).hasFDerivWithinAt) ?_ (convex_closedBall _ _)
      (mem_closedBall_zero_iff.mpr le_rfl) (mem_closedBall_zero_iff.mpr he.le)
    intro x hx
    exact (pairSlope_norm h.lip _ x).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) h.nn)
  exact hx.trans ((mul_le_mul_of_nonneg_left (impact_chord k z.2)
    (mul_nonneg h.nn (norm_nonneg k))).trans_eq (by unfold k impact; ring))

theorem remainder (h : Mild φ B) (c k l : Vel) :
    |pairTest φ c l - pairTest φ c k - pairSlope φ c k (l-k)| ≤ B * ‖l-k‖^2 := by
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (s := Metric.closedBall k ‖l-k‖) (fun x _ => (h.slope_derivative c x).hasFDerivWithinAt)
    ?_ (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall,dist_eq_norm])
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  exact (pairSlope_lip h.lip c k x).trans (mul_le_mul_of_nonneg_left hx h.nn)

/-- Two symmetric collisions cancel to second order. -/
theorem axial (h : Mild φ B) (z : Collision) : |axialJump φ z| ≤ 3 * B * ‖Graze.step z.1.2 z.2‖^2 := by
  obtain ⟨⟨c,k⟩,σ⟩ := z
  by_cases hk : k = 0
  · subst hk
    have : axialJump φ (((c,0),σ) : Collision) = 0 := by simp [axialJump,jump]
    rw [this,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) h.nn) (sq_nonneg _)
  let τ := dirMap (axialTurn k) σ
  have hτ : ‖Graze.step k τ‖^2 = ‖Graze.step k σ‖^2 := by
    rw [Graze.step_square hk,Graze.step_square hk,show angle k τ = angle k σ from axialTurn_angle k σ]
  have h₁ := h.remainder c k (‖k‖ • σ.val)
  have h₂ := h.remainder c k (‖k‖ • τ.val)
  change |jump φ ((c,k),σ) - pairSlope φ c k (Graze.step k σ)| ≤ B * ‖Graze.step k σ‖^2 at h₁
  change |jump φ ((c,k),τ) - pairSlope φ c k (Graze.step k τ)| ≤ B * ‖Graze.step k τ‖^2 at h₂
  rw [hτ] at h₂
  have hsum : Graze.step k σ + Graze.step k τ = (-2 * (1 - Real.cos (angle k σ))) • k := Graze.step_flip hk σ
  have h₃ : |pairSlope φ c k (Graze.step k σ + Graze.step k τ)| ≤ B * ‖Graze.step k σ‖^2 := by
    rw [hsum]
    refine ((pairSlope φ c k).le_opNorm _).trans ?_
    rw [norm_smul,Graze.step_square hk,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Graze.drop_nn _)]
    have := mul_le_mul_of_nonneg_right (pairSlope_norm h.lip c k)
      (show 0 ≤ |(-2:ℝ)| * (1 - Real.cos (angle k σ)) * ‖k‖ by
        have := Graze.drop_nn (angle k σ); positivity)
    refine this.trans (le_of_eq ?_)
    norm_num
    ring
  have he : axialJump φ ((c,k),σ) = (jump φ ((c,k),σ) - pairSlope φ c k (Graze.step k σ)) +
      (jump φ ((c,k),τ) - pairSlope φ c k (Graze.step k τ)) +
      pairSlope φ c k (Graze.step k σ + Graze.step k τ) := by
    rw [map_add]
    change jump φ ((c,k),σ) + jump φ ((c,k),τ) = _
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    (le_of_eq ?_))
  ring

end Mild

end Kinetic
end
