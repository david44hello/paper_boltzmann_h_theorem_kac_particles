module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WideTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem testWeight_small {δ C ψ : ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} {z : Pair}
    (hs : ∀ x : Vel,
      |gVel δ (x - (1/2:ℝ) • R z.2) + gVel δ (x + (1/2:ℝ) • R z.2) -
        (gVel δ (x - (1/2:ℝ) • z.2) + gVel δ (x + (1/2:ℝ) • z.2))| ≤
        C * ψ * ‖z.2‖^2 * gVel (2*δ) x) (v : Vel) :
    testWeight δ R z v ≤ C*ψ*‖z.2‖^2 * translatedG (2*δ) z.1 v := by
  have eq (l : Vel) : pairTest (gaussianTest δ v) z.1 l =
      gVel δ (v-z.1-(1/2:ℝ) • l) + gVel δ (v-z.1+(1/2:ℝ) • l) := by
    unfold pairTest gaussianTest
    rw [← sub_sub, sub_sub_eq_add_sub, add_sub_right_comm]
  unfold testWeight testDifference
  rw [eq,eq]
  exact (mul_le_mul_of_nonneg_left (hs (v-z.1)) (zero_le_one.trans (velocityLog_one _))).trans_eq
    (by unfold translatedG; ring)

theorem estimate_testWeight {δ C D ψ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 ≤ ψ)
    (hshift : ∀ x y, |gVel δ x - gVel δ y| ≤ C*‖x-y‖*(gVel (2*δ) x + gVel (2*δ) y))
    {R : Vel ≃ₗᵢ[ℝ] Vel} {z : Pair} (hR : ‖z.2-R z.2‖ ≤ ψ*‖z.2‖)
    (heven : ‖z.2‖ ≤ δ → ∀ x : Vel,
      |gVel δ (x - (1/2:ℝ) • R z.2) + gVel δ (x + (1/2:ℝ) • R z.2) -
        (gVel δ (x - (1/2:ℝ) • z.2) + gVel δ (x + (1/2:ℝ) • z.2))| ≤
        D * ψ * ‖z.2‖^2 * gVel (2*δ) x) :
    Integrable (testWeight δ R z) ∧ (∫ v, testWeight δ R z v) ≤
      ((D + 4*C/δ) * scaleMoment (2*δ)) * (ψ * arcWeight z) := by
  have h₂ : 0 < 2 * δ := by positivity
  have hm := scaleMoment_nonneg h₂
  have hl := zero_le_one.trans (arcLog_one z)
  have hq := mul_nonneg hp (arcWeight_nonneg z)
  have aux {u : Density} {c L : ℝ}
      (hu : Integrable u) (hb : ∀ v, testWeight δ R z v ≤ c*u v)
      (hc : 0 ≤ c) (hi : (∫ v, u v) ≤ L) :
      Integrable (testWeight δ R z) ∧ (∫ v, testWeight δ R z v) ≤ c*L := by
    have hi' := hu.const_mul c
    have h := hi'.mono' (testWeight_meas δ R z).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_of_nonneg (testWeight_nonneg _ _ _ _)).trans_le (hb v))
    refine ⟨h,(integral_mono h hi' hb).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi hc
  rcases le_total ‖z.2‖ δ with hk | hk
  · obtain ⟨hi,hb⟩ := translatedG_bound h₂ (z := z) (u := z.1)
      (le_add_of_nonneg_right (norm_nonneg _))
    obtain ⟨hj,he⟩ := aux hi (testWeight_small (heven hk)) (by positivity) hb
    refine ⟨hj,he.trans ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (show 0 ≤ 4*C/δ by positivity)) hm) hq)
    rw [arcWeight,min_eq_left (hk.trans hd')]
    exact le_of_eq (by ring)
  · obtain ⟨hi,hb⟩ := weightTotal_bound h₂ z R
    obtain ⟨hj,he⟩ := aux hi (testWeight_large hd hC hshift hR) (by positivity) hb
    refine ⟨hj,he.trans ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hm) hq)
    have hb' : 4*C ≤ 4*C/δ * min ‖z.2‖ 1 :=
      (div_mul_cancel₀ (4*C) hd.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (le_min hk hd') (by positivity))
    have hh := mul_le_mul_of_nonneg_right hb' (show
      0 ≤ ψ*‖z.2‖ * arcLog z * scaleMoment (2*δ) by positivity)
    unfold arcWeight
    convert hh using 1 <;> ring

end Kinetic
end
