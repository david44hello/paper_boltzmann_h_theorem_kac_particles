module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TestWeights

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def weightTotal (δ : ℝ) (z : Pair) (R : Vel ≃ₗᵢ[ℝ] Vel) (v : Vel) : ℝ :=
  translatedG δ (z.1+(1/2:ℝ) • R z.2) v + translatedG δ (z.1+(1/2:ℝ) • z.2) v +
  (translatedG δ (z.1-(1/2:ℝ) • R z.2) v + translatedG δ (z.1-(1/2:ℝ) • z.2) v)

theorem weightTotal_bound {δ : ℝ} (hd : 0 < δ) (z : Pair) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    Integrable (weightTotal δ z R) ∧
    (∫ v, weightTotal δ z R v) ≤ 4 * (arcLog z * scaleMoment δ) := by
  obtain ⟨h₁,h₂⟩ := shifted_velocities_le z (R.norm_map z.2)
  obtain ⟨h₃,h₄⟩ := shifted_velocities_le z (l := z.2) rfl
  obtain ⟨h₁',h₁''⟩ := translatedG_bound (z := z) hd h₁
  obtain ⟨h₂',h₂''⟩ := translatedG_bound (z := z) hd h₂
  obtain ⟨h₃',h₃''⟩ := translatedG_bound (z := z) hd h₃
  obtain ⟨h₄',h₄''⟩ := translatedG_bound (z := z) hd h₄
  refine ⟨(h₁'.add h₃').add (h₂'.add h₄'), ?_⟩
  unfold weightTotal
  rw [integral_add (f := fun v => translatedG δ _ v + translatedG δ _ v)
    (g := fun v => translatedG δ _ v + translatedG δ _ v) (h₁'.add h₃') (h₂'.add h₄'),
    integral_add h₁' h₃', integral_add h₂' h₄']
  linarith only [h₁'',h₂'',h₃'',h₄'']

private lemma weighted_difference {δ C d : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    (hs : ∀ x y, |gVel δ x - gVel δ y| ≤ C*‖x-y‖*(gVel (2*δ) x + gVel (2*δ) y))
    {u w : Vel} (h : ‖u-w‖ ≤ d) (v : Vel) :
    velocityLog v * |gVel δ (v-u) - gVel δ (v-w)| ≤
      C * d * (translatedG (2*δ) u v + translatedG (2*δ) w v) := by
  have ha := (gaussian_at_width (show 0 < 2*δ by positivity)).2.1
  have hh : ‖(v-u)-(v-w)‖ ≤ d := by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact h
  refine (mul_le_mul_of_nonneg_left ((hs _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC)
      (add_nonneg (ha _) (ha _)))) (zero_le_one.trans (velocityLog_one v))).trans_eq ?_
  unfold translatedG
  ring

theorem testWeight_large {δ C ψ : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    (hs : ∀ x y, |gVel δ x - gVel δ y| ≤ C*‖x-y‖*(gVel (2*δ) x + gVel (2*δ) y))
    {R : Vel ≃ₗᵢ[ℝ] Vel} {z : Pair} (hR : ‖z.2-R z.2‖ ≤ ψ*‖z.2‖) (v : Vel) :
    testWeight δ R z v ≤ C*(ψ*‖z.2‖) * weightTotal (2*δ) z R v := by
  have hv : ‖(1/2:ℝ) • R z.2 - (1/2:ℝ) • z.2‖ ≤ ψ*‖z.2‖ := by
    rw [← smul_sub, norm_smul, norm_sub_rev, Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hR
  have h₁ := weighted_difference hd hC hs (u := z.1+(1/2:ℝ) • R z.2)
    (w := z.1+(1/2:ℝ) • z.2) (d := ψ*‖z.2‖) (by simpa using hv) v
  have h₂ := weighted_difference hd hC hs (u := z.1-(1/2:ℝ) • R z.2)
    (w := z.1-(1/2:ℝ) • z.2) (d := ψ*‖z.2‖)
    (by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact hv) v
  unfold weightTotal
  rw [mul_add (C*_)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold testWeight testDifference pairTest gaussianTest
  rw [← mul_add, add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (zero_le_one.trans (velocityLog_one _))

end Kinetic
end
