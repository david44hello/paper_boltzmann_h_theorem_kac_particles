module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CutExchange
public import Kinetic.WeightedTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


section
variable {δ a B C : ℝ} {w : Vel → ℝ} {F G U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}
  (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
  (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
  (hg : Measurable G) (hq : ∀ z, 0 < G z) (hle : ∀ z, pairSmoothed δ F z ≤ G z)
  (hD : rotD R w G < ⊤) (hU : Measurable U) (hA : rotA R w F U < ⊤)
  {H : Density} (hC : 0 ≤ C) (hH : Measurable H) (hb : ∀ v, |H v| ≤ C * velocityLog v)
  (hlog : ∀ z, Real.log (G z) = pairProfile H z)
include hw ha hu hd hf hm hp he hg hq hle hD hU hA hC hH hb hlog

theorem exchange_integrable (hi : Integrable U) (hj : Integrable (fun z => U z * arcLog z)) :
    (∫ z, testAgainst δ H R U z) =
      rotationWork R G (Function.uncurry (smoothFlux δ U)) := by
  have ho := rotation_outer_integrable hw ha hd hf hm hp hU hA
  have hs := rotation_inner_integrable hw ha hu hd hf hm hp hU hA
  have h₁ := (regular_work_bound hw ha hu hd hf hm hp he hg hq hle hD hU hA).1
  have hl : rotationPairing R G (Function.uncurry (smoothFlux δ U)) =
      fun z => smoothFlux δ U z.1 z.2 * (pairProfile H (turn R z) - pairProfile H z) := by
    funext z
    rw [rotationPairing,Real.log_div (hq _).ne' (hq _).ne',hlog,hlog]
    rfl
  rw [hl] at h₁
  obtain ⟨h₂,heq⟩ := difference_exchange hd hC hH hb R hU hj
  rw [rotationWork, hl]
  exact heq.trans (rotation_pairing_correction hd hU hi ho hs R
    (pairProfile_meas hH) (pairProfile_even H) h₁ h₂).symm

theorem exchange_finite_action (hi : Integrable (fun z => U z * arcWeight z))
    (hj : Integrable (testAgainst δ H R U)) :
    (∫ z, testAgainst δ H R U z) =
      rotationWork R G (Function.uncurry (smoothFlux δ U)) := by
  let r (n : ℕ) := δ * reciprocalWidth n
  have hr (n) : 0 < r n := mul_pos hd (reciprocalWidth_pos _)
  have hr' (n) : r n ≤ δ := mul_le_of_le_one_right hd.le (reciprocalWidth_le _)
  have ht : Tendsto r atTop (𝓝 0) := by simpa [r] using reciprocalWidth_limit.const_mul δ
  have heq (n) : (∫ z, testAgainst δ H R (outerFlux (r n) U) z) =
      rotationWork R G (Function.uncurry (smoothFlux δ (outerFlux (r n) U))) :=
    exchange_integrable hw ha hu hd hf hm hp he hg hq hle hD (outerFlux_measurable hU _)
      ((cut_action (r n) U F w R).2.trans_lt hA) hC hH hb hlog
      (rotation_outer_integrable hw ha (hr n) hf hm hp hU hA) (outer_log_integrable (hr n) hU hi)
  have ht₁ := cut_test_limit hj ht
  simp_rw [heq] at ht₁
  refine tendsto_nhds_unique ht₁ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha₀ := innerFlux_action_limit hm hU hw.measurable hA ht
  have ht₂ := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp ha₀
  have hzero := ((ht₂.const_mul (actionConstant B)).mul_const (rotD R w G).toReal).sqrt
  simp only [ENNReal.toReal_zero,mul_zero,zero_mul,Real.sqrt_zero] at hzero
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
  rw [norm_sub_rev,Real.norm_eq_abs]
  exact regular_cut_bound hw ha hu hd hf hm hp he hg hq hle hD hU hA (hr' n)

end

end Kinetic
end
