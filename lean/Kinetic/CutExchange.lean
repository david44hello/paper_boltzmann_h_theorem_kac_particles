module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KernelExchange
public import Kinetic.InnerCut
public import Kinetic.PerturbationBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem outer_log_integrable {r : ℝ} (hr : 0 < r) {U : Pair → ℝ} (hm : Measurable U)
    (hi : Integrable (fun z => U z * arcWeight z)) :
    Integrable (fun z => outerFlux r U z * arcLog z) := by
  have hd : 0 < r * min r 1 := mul_pos hr (lt_min hr zero_lt_one)
  have hl : Measurable arcLog := by unfold arcLog arcScale; fun_prop
  refine (hi.norm.div_const (r * min r 1)).mono'
    ((outerFlux_measurable hm r).mul hl).aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : r ≤ ‖z.2‖
  · have hle : r * min r 1 ≤ ‖z.2‖ * min ‖z.2‖ 1 :=
      mul_le_mul hz (min_le_min hz le_rfl) (le_min hr.le zero_le_one) (norm_nonneg _)
    rw [le_div_iff₀ hd,outerFlux,if_pos hz,norm_mul,norm_mul,
      Real.norm_of_nonneg (arcWeight_nonneg _),Real.norm_of_nonneg (zero_le_one.trans (arcLog_one _))]
    exact (mul_le_mul_of_nonneg_left hle
      (mul_nonneg (norm_nonneg _) (zero_le_one.trans (arcLog_one z)))).trans_eq
        (by unfold arcWeight; ring)
  · rw [outerFlux,if_neg hz, zero_mul,norm_zero]
    exact div_nonneg (norm_nonneg _) hd.le

theorem cut_test_limit {δ : ℝ} {H : Density} {R : Vel ≃ₗᵢ[ℝ] Vel} {U : Pair → ℝ}
    (hi : Integrable (testAgainst δ H R U)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, testAgainst δ H R (outerFlux (r n) U) z)
      atTop (𝓝 (∫ z, testAgainst δ H R U z)) := by
  let F := testAgainst δ H R U
  have he (n) : testAgainst δ H R (outerFlux (r n) U) =
      {z : Pair | r n ≤ ‖z.2‖}.indicator F := by
    funext z
    by_cases h : r n ≤ ‖z.2‖ <;> simp [against_eq,Set.indicator,F,outerFlux,h]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
    (fun n => (hi.indicator (measurableSet_le measurable_const measurable_snd.norm)).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ (fun z => ?_)) ?_
  · by_cases h : r n ≤ ‖z.2‖ <;> simp [Set.indicator,h]
  · filter_upwards [pair_norm_pos] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually (gt_mem_nhds hz)] with n hn
    exact (indicator_of_mem (show z ∈ {z : Pair | r n ≤ ‖z.2‖} from hn.le) F).symm

section
variable {δ a B C : ℝ} {w : Vel → ℝ} {F G U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}
  (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
  (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
  (hg : Measurable G) (hq : ∀ z, 0 < G z) (hle : ∀ z, pairSmoothed δ F z ≤ G z)
  (hD : rotD R w G < ⊤) (hU : Measurable U) (hA : rotA R w F U < ⊤)
include hw ha hu hd hf hm hp he hg hq hle hD hU hA

theorem regular_work_bound :
    Integrable (rotationPairing R G (Function.uncurry (smoothFlux δ U))) ∧
    |rotationWork R G (Function.uncurry (smoothFlux δ U))| ≤
      Real.sqrt (actionConstant B * (rotA R w F U).toReal * (rotD R w G).toReal) := by
  have hb := rotation_action hw ha hu hd hf hm hp he hU hA
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := actionConstant B)) hA
  have hi := work_perturb_bound hw (smoothPair_meas hm δ) hg (smoothFlux_meas hU δ)
    (smoothPair_nonneg hp hd) hq hle (hb.trans_lt ht) hD
  refine ⟨hi.2.1, (sqrt_work_bound hi.2.2).trans (Real.sqrt_le_sqrt ?_)⟩
  have h := ENNReal.toReal_mono ht.ne hb
  have hnn : 0 ≤ actionConstant B := by unfold actionConstant nearConstant; positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at h
  exact mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg

theorem regular_cut_bound {r : ℝ} (hr : r ≤ δ) :
    |rotationWork R G (Function.uncurry (smoothFlux δ U)) -
      rotationWork R G (Function.uncurry (smoothFlux δ (outerFlux r U)))| ≤
      Real.sqrt (actionConstant B * (rotA R w F (innerFlux r U)).toReal * (rotD R w G).toReal) := by
  have hb {V : Pair → ℝ} (hv : Measurable V) := regular_work_bound hw ha hu hd hf hm hp he hg hq hle hD hv
  have hc := cut_action r U F w R
  have h₁ := hb hU hA
  have h₂ := hb (outerFlux_measurable hU r) (hc.2.trans_lt hA)
  have h₃ := hb (innerFlux_measurable hU r) (hc.1.trans_lt hA)
  have hi := rotation_inner_integrable hw ha hu hd hf hm hp hU hA
  have ho := rotation_inner_integrable hw ha hu hd hf hm hp (outerFlux_measurable hU r)
    (hc.2.trans_lt hA)
  have eq : rotationWork R G (Function.uncurry (smoothFlux δ U)) -
      rotationWork R G (Function.uncurry (smoothFlux δ (outerFlux r U))) =
      rotationWork R G (Function.uncurry (smoothFlux δ (innerFlux r U))) := by
    unfold rotationWork
    rw [← integral_sub h₁.1 h₂.1]
    apply integral_congr_ae
    filter_upwards with z
    simp only [rotationPairing,Function.uncurry,
      cut_smoothing_near hr (hi z.1 z.2) (ho z.1 z.2),sub_mul]
  rw [eq]
  exact h₃.2

end

end Kinetic
end
