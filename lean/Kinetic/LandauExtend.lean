module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauRestriction
public import Kinetic.LandauDualBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem baseRestrict_scalar_limit {a δ : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    {B F H G U : Pair → ℝ} (hb : ∀ z, 0 < B z) (hmB : Measurable B)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hH : Measurable H) (hG : Measurable G) (hle : ∀ z, pairSmoothed δ F z ≤ H z)
    (hD : scalarAction (-a) H G < ⊤) (hU : Measurable U) (hA : scalarAction a F U < ⊤) :
    Tendsto (fun n => scalarIntegral H G
      (Function.uncurry (smoothFlux δ (baseRestrict n B F U)))) atTop
        (𝓝 (scalarIntegral H G (Function.uncurry (smoothFlux δ U)))) := by
  have hc {W : Pair → ℝ} (hw : Measurable W) := controlled_work ha hu hd hf hm hp he hH hG hle hD hw
  have hlim := baseRestrict_action_limit hb hmB hm hU hA
  have ht := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hlim
  have hzero := ((ht.const_mul (actionConstant 1)).mul_const (scalarAction (-a) H G).toReal).sqrt
  simp only [ENNReal.toReal_zero,mul_zero,zero_mul,Real.sqrt_zero] at hzero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
  let V := baseRestrict n B F U
  have hV := baseRestrict_measurable hmB hm hU n
  have hV' := (baseRestrict_action_le a B F U n).1.trans_lt hA
  have hsub := (baseRestrict_action_le a B F U n).2.trans_lt hA
  have eq : scalarIntegral H G (Function.uncurry (smoothFlux δ U)) -
      scalarIntegral H G (Function.uncurry (smoothFlux δ V)) =
      scalarIntegral H G (Function.uncurry (smoothFlux δ (U-V))) := by
    unfold scalarIntegral
    rw [← integral_sub (hc hU hA).1 (hc hV hV').1]
    apply integral_congr_ae
    filter_upwards with z
    simp only [scalarWork,Function.uncurry,smoothFlux_sub ha hu hd hf hm hp hU hV hA hV',sub_mul,V]
  rw [norm_sub_rev,Real.norm_eq_abs,eq]
  exact (hc (hU.sub hV) hsub).2

theorem baseRestrict_adjoint_limit {δ : ℝ} {B F U : Pair → ℝ}
    (hb : ∀ z, 0 < B z) (hm : Measurable B) (hf : Measurable F)
    {L : Density} {i : Fin 3} (hi : Integrable (fun z => U z * angularAdjoint δ L i z)) :
    Tendsto (fun n => pairAdjoint δ L (baseRestrict n B F U) i) atTop
      (𝓝 (pairAdjoint δ L U i)) := by
  let D := fun z => U z * angularAdjoint δ L i z
  let S (n : ℕ) := {z | F z ≤ (n:ℝ) * B z}
  have he (n : ℕ) : (fun z => baseRestrict n B F U z * angularAdjoint δ L i z) =
      (S n).indicator D := by
    funext z
    by_cases h : F z ≤ (n:ℝ)*B z <;> simp [D,S,indicator,baseRestrict,h]
  unfold pairAdjoint
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖D z‖)
    (fun n => (hi.indicator (measurableSet_le hf (hm.const_mul (n:ℝ)))).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ (fun z => ?_)) ?_
  · by_cases h : z ∈ S n <;> simp [Set.indicator,h]
  · filter_upwards with z
    simp_rw [← he]
    exact tendsto_const_nhds.congr' ((baseRestrict_eq hb F U z).mono
      fun n hn => by simp only [hn])

end Kinetic
end
