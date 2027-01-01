module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauDerivative
public import Kinetic.ScalarSlope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem diss_rate_limit {g : ℝ → ℝ} {x d b : ℝ} (hx : 0 < x) (hb : 0 ≤ b)
    (hp : ∀ t, 0 < g t) (he : g 0 = x) (hd : HasDerivAt g d 0) :
    Tendsto (fun t : ℝ => ENNReal.ofReal (t^2)⁻¹ * diss b x (g t)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal b * quadratic d x)) := by
  rw [quadratic_pos_formula hx, ← ENNReal.ofReal_mul hb]
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (slope_squared_limit hx he hd b)).congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply,positive_diss_eq hx (hp t)]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
  congr 1
  ring

def factorL (a δ : ℝ) := (Real.exp 81 + 1) * δ^(-a-2)

theorem motion_of_rotation_derivative {δ a : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hd' : δ ≤ 1) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hmv : ∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖) {G : Pair → ℝ}
    (hg : ∀ x, HasDerivAt (fun t => pairSmoothed δ F (turn (R t) x)) (G x) 0) :
    scalarAction (-a) (pairSmoothed δ F) G ≤ ENNReal.ofReal (factorL a δ) * pairMoment F := by
  by_cases hn : F =ᵐ[volume] 0
  · have hz (x : Pair) : G x = 0 := by
      have hd₀ := hg x
      simp only [pairSmoothed,smoothPair_zero hn] at hd₀
      exact hd₀.unique (hasDerivAt_const _ _)
    simp only [scalarAction_formula,hz,quadratic,ite_true,mul_zero,lintegral_zero]
    exact zero_le
  let H := pairSmoothed δ F
  let w := radialPower a
  have hw := radialPower_weight a
  have hmH : Measurable H := smoothPair_meas hm δ
  have hpH (x : Pair) : 0 < H x := positive_smoothing hf hp he hn hd _ _
  let d (t : ℝ) (x : Pair) := diss (w x.2) (H x) (H (turn (R t) x))
  have hmd (t) : Measurable (d t) := measurable_diss (hw.1.comp measurable_snd) hmH
    (hmH.comp (turn_preserves _).measurable)
  let q (n : ℕ) := reciprocalWidth n
  rw [scalarAction_formula]
  refine uniform_fatou (F := fun n x => ENNReal.ofReal ((q n)^2)⁻¹ * d (q n) x)
    (fun n => (hmd _).const_mul _) ?_ ?_
  · filter_upwards [pair_norm_pos] with x hx
    have he₀ : H (turn (R 0) x) = H x := by simp [turn,hR]
    exact (diss_rate_limit (g := fun t => H (turn (R t) x)) (hpH x) (hw.pos hx).le
      (fun t => hpH _) he₀ (hg x)).comp width_right
  · intro n
    have hq := reciprocalWidth_pos n
    have hq' : 0 < q n := hq
    have hm' := hmv (q n)
    rw [abs_of_pos hq'] at hm'
    have hb := rotation_motion hw ha hu hd hd' hq'.le hf hm hp he hm'
    simp only [one_mul] at hb
    rw [lintegral_const_mul _ (hmd _)]
    refine (mul_le_mul_right hb _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
    congr 2
    unfold factorL
    field_simp

end Kinetic
end
