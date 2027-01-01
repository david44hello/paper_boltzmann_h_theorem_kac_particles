module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauAdjoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem bounded_translate_majorant {δ : ℝ} (hd : 0 < δ) (z : Pair) :
    ∃ g : Vel → ℝ, Integrable g ∧ ∀ u : Vel, ‖u‖ ≤ ‖z.1‖ + ‖z.2‖ →
      ∀ v, translatedG δ u v ≤ g v := by
  let M := ‖z.1‖ + ‖z.2‖
  let A (d : ℝ) := (2 * Real.pi * d^2) ^ (-3/2 : ℝ)
  have hA (d) (h : 0 < d) : 0 < A d := Real.rpow_pos_of_pos (by positivity) _
  have hd' : 0 < 2*δ := by positivity
  let K := A δ / A (2*δ) * Real.exp (M^2 / (2*δ^2))
  have hi := (translatedG_bound (z := z) hd'
    (u := 0) (by rw [norm_zero]; positivity)).1
  refine ⟨fun v => K * translatedG (2*δ) 0 v,hi.const_mul K,?_⟩
  intro u hu v
  have hn : ‖v‖ ≤ ‖v-u‖ + M := (norm_le_norm_sub_add v u).trans (add_le_add le_rfl hu)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have he : -‖v-u‖^2 / (2*δ^2) ≤ M^2 / (2*δ^2) + -‖v‖^2 / (2*(2*δ)^2) := by
    field_simp
    nlinarith only [hs, sq_nonneg (‖v-u‖ - M),sq_nonneg ‖v‖]
  simp only [translatedG, sub_zero]
  rw [mul_left_comm K]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (velocityLog_one v))
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (hA δ hd).le).trans_eq ?_
  rw [Real.exp_add]
  change _ = K * (A (2*δ) * _)
  unfold K
  have hnz := (hA _ hd').ne'
  field_simp

theorem testWeight_quotient_majorant {δ : ℝ} (hd : 0 < δ) (z : Pair) :
    ∃ g : Vel → ℝ, Integrable g ∧ ∀ t : ℝ, 0 < t → ∀ R : Vel ≃ₗᵢ[ℝ] Vel,
      ‖z.2 - R z.2‖ ≤ t * ‖z.2‖ → ∀ v, testWeight δ R z v / t ≤ g v := by
  obtain ⟨C,hC,hs⟩ := gaussian_shift_wide hd
  obtain ⟨g,hi,hg⟩ := bounded_translate_majorant (show 0 < 2*δ by positivity) z
  refine ⟨fun v => C * ‖z.2‖ * (4 * g v),(hi.const_mul 4).const_mul _,?_⟩
  intro t ht R hR v
  obtain ⟨p,q⟩ := shifted_velocities_le z (R.norm_map _)
  obtain ⟨r,s⟩ := shifted_velocities_le z (l := z.2) rfl
  have hb : weightTotal (2*δ) z R v ≤ 4 * g v :=
    (add_le_add (add_le_add (hg _ p v) (hg _ r v))
      (add_le_add (hg _ q v) (hg _ s v))).trans_eq (by ring)
  rw [div_le_iff₀ ht]
  exact (testWeight_large hd hC hs hR v).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*(t*‖z.2‖))).trans_eq (by ring))

theorem angularAdjoint_limit {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    {H : Density} (hH : Measurable H) (hb : ∀ v, |H v| ≤ C * velocityLog v)
    (i : Fin 3) (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hr : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t)
    (hm : ∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖) (z : Pair) :
    Tendsto (fun n => (∫ v, H v * testDifference (R (reciprocalWidth n))
      (gaussianTest δ v) z) / reciprocalWidth n) atTop (𝓝 (angularAdjoint δ H i z)) := by
  obtain ⟨g,hi,hg⟩ := testWeight_quotient_majorant hd z
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence _ ?_ (hi.const_mul C) ?_ ?_
  · intro n
    exact ((hH.mul (by unfold testDifference pairTest gaussianTest gVel; fun_prop)).div_const
      _).aestronglyMeasurable
  · intro n
    have h := hm (reciprocalWidth n) z.2
    rw [abs_of_pos (reciprocalWidth_pos n)] at h
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (reciprocalWidth_pos n),abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg _ (reciprocalWidth_pos n) _ h v) hC)
    rw [← mul_div_assoc,testWeight,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _))
      (reciprocalWidth_pos n).le
  · filter_upwards with v
    simp_rw [mul_div_assoc]
    exact ((rotation_test_derivative (gaussian_approx hd v).1 i R hR hr z).comp
      width_right).const_mul (H v)

end Kinetic
end
