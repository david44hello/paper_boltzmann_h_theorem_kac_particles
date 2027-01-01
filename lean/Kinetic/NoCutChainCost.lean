module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnSpec
public import Kinetic.TurnDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Link

/-! The facts about one rotation that the entropy identity for hard potentials uses. The weight of a test
function in a collision has the power `ρ < 1` of the displacement, and so a logarithm costs nothing. -/

/-- The moment of a pair that belongs to the order `2+γ`. -/
def arcMom (γ : ℝ) (z : Pair) : ℝ := arcScale z ^ ((2+γ)/2)
def wideEnv (γ : ℝ) (f : Density) (z : Pair) : ℝ := arcMom γ z * binaryDensity f z
def rhoWeight (ρ : ℝ) (z : Pair) : ℝ := ‖z.2‖ ^ ρ * arcLog z
def rhoConst (ρ : ℝ) : ℝ := (1 + 4/(2-2*ρ))^2

theorem arcMom_pos (γ : ℝ) (z : Pair) : 0 < arcMom γ z :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (arcScale_one z)) _

theorem arcMom_meas (γ : ℝ) : Measurable (arcMom γ) := by
  unfold arcMom arcScale
  fun_prop

theorem rhoWeight_nn (ρ : ℝ) (z : Pair) : 0 ≤ rhoWeight ρ z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (zero_le_one.trans (arcLog_one z))

theorem rhoWeight_meas (ρ : ℝ) : Measurable (rhoWeight ρ) := by
  unfold rhoWeight arcLog arcScale
  fun_prop

theorem arcMom_turn (γ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) : arcMom γ (turn R z) = arcMom γ z := by
  simp [arcMom,arcScale,turn]

section
variable {γ B K ρ : ℝ} {w : Vel → ℝ}

theorem rho_control (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {z : Pair} (hz : 0 < ‖z.2‖) :
    w z.2 * (rhoWeight ρ z)^2 ≤ B * rhoConst ρ * arcMom γ z := by
  have hB := zero_le_one.trans hw.one_le
  have hs := arcScale_one z
  have hs0 := zero_lt_one.trans_le hs
  have hy : ‖z.2‖^2 ≤ arcScale z := by unfold arcScale; linarith [sq_nonneg ‖z.1‖]
  have hu := hw.upper z.2 hz
  rw [neg_neg] at hu
  have hl := log_growth_moment hs (show 0 < 2-2*ρ by linarith)
  have hp : ‖z.2‖^γ * (‖z.2‖^ρ)^2 ≤ arcScale z ^ ((γ+2*ρ)/2) := by
    have e : ‖z.2‖^γ * (‖z.2‖^ρ)^2 = (‖z.2‖^2) ^ ((γ+2*ρ)/2) := by
      rw [← Real.rpow_natCast (‖z.2‖^ρ),← Real.rpow_mul hz.le,← Real.rpow_add hz,← Real.rpow_natCast ‖z.2‖,
        ← Real.rpow_mul hz.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (sq_nonneg _) hy (by positivity)
  have hL : 0 ≤ (1 + Real.log (arcScale z))^2 := sq_nonneg _
  calc w z.2 * (rhoWeight ρ z)^2 = w z.2 * (‖z.2‖^ρ)^2 * (1 + Real.log (arcScale z))^2 := by
        unfold rhoWeight arcLog; ring
    _ ≤ (B * ‖z.2‖^γ) * (‖z.2‖^ρ)^2 * (1 + Real.log (arcScale z))^2 := by gcongr
    _ = B * (‖z.2‖^γ * (‖z.2‖^ρ)^2) * (1 + Real.log (arcScale z))^2 := by ring
    _ ≤ B * arcScale z ^ ((γ+2*ρ)/2) * (rhoConst ρ * arcScale z ^ ((2-2*ρ)/2)) := by
        unfold rhoConst
        gcongr
    _ = B * rhoConst ρ * (arcScale z ^ ((γ+2*ρ)/2) * arcScale z ^ ((2-2*ρ)/2)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hs0]
        unfold arcMom
        congr 2
        ring

theorem rho_cs (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {f : Density} (hf : Admissible f)
    (hE : Integrable (wideEnv γ f)) {R : Vel ≃ₗᵢ[ℝ] Vel} {U : Pair → ℝ}
    (hU : Measurable U) (hfin : rotA R w (binaryDensity f) U < ⊤) :
    Integrable (fun z => U z * rhoWeight ρ z) ∧
    (∫ z, |U z * rhoWeight ρ z|)^2 ≤
      (rotA R w (binaryDensity f) U).toReal * (B * rhoConst ρ * (2 * ∫ z, wideEnv γ f z)) := by
  obtain ⟨ht,hi⟩ := real_action (binary_measurable hf.1) hU hw.measurable hfin
  have hr : Integrable (fun z => wideEnv γ f (turn R z)) := (turn_preserves R).integrable_comp_of_integrable hE
  have hb : 0 ≤ B * rhoConst ρ := mul_nonneg (zero_le_one.trans hw.one_le) (sq_nonneg _)
  have hn (z) : 0 ≤ wideEnv γ f z := mul_nonneg (arcMom_pos _ _).le (binary_nonneg hf.2.1 z)
  have hj : Integrable (fun z => B * rhoConst ρ * (wideEnv γ f z + wideEnv γ f (turn R z))) := (hE.add hr).const_mul _
  obtain ⟨h₁,h₂⟩ := weak_change_integrable hi hj (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (ae_of_all _ fun z => mul_nonneg hb (add_nonneg (hn _) (hn _)))
    (hU.mul (rhoWeight_meas ρ)).aestronglyMeasurable (by
      filter_upwards [ht,pair_norm_pos] with z h hz
      have hx := binary_nonneg hf.2.1 z
      have hy := binary_nonneg hf.2.1 (turn R z)
      have hm := mean_nonneg hx hy
      have hm' : localMean R (binaryDensity f) z ≤ binaryDensity f z + binaryDensity f (turn R z) :=
        (mean_upper hx hy).trans (by linarith)
      have he := quadratic_finite_sq (u := U z) (mul_nonneg (hw.pos hz).le hm) h
      have hc := rho_control hw h0 hρ hρ' hz
      rw [Pi.mul_apply,mul_pow,he]
      calc w z.2 * logMean (binaryDensity f z) (binaryDensity f (turn R z)) * (actionDensity R w (binaryDensity f) U z).toReal *
            (rhoWeight ρ z)^2 = (actionDensity R w (binaryDensity f) U z).toReal *
              ((w z.2 * (rhoWeight ρ z)^2) * localMean R (binaryDensity f) z) := by unfold localMean; ring
        _ ≤ (actionDensity R w (binaryDensity f) U z).toReal *
              ((B * rhoConst ρ * arcMom γ z) * (binaryDensity f z + binaryDensity f (turn R z))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hc hm' hm (mul_nonneg hb (arcMom_pos _ _).le)) ENNReal.toReal_nonneg
        _ = _ := by unfold wideEnv; rw [arcMom_turn]; ring)
  refine ⟨h₁,h₂.trans ?_⟩
  have he' : (∫ z, (actionDensity R w (binaryDensity f) U z).toReal) = (rotA R w (binaryDensity f) U).toReal :=
    integral_toReal (measurable_actionDensity (binary_measurable hf.1) hU hw.measurable R).aemeasurable ht
  rw [he',integral_const_mul,integral_add hE hr,rotate_integral R (wideEnv γ f)]
  exact le_of_eq (by ring)

/-! ### Integrability from the weight -/

section
variable {U : Pair → ℝ}

theorem outer_log (hU : Measurable U) (hρ : 0 ≤ ρ) (hi : Integrable (fun z => U z * rhoWeight ρ z)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => outerFlux r U z * arcLog z) := by
  have hm : Measurable arcLog := by unfold arcLog arcScale; fun_prop
  have hp : 0 < r^ρ := Real.rpow_pos_of_pos hr _
  refine (hi.norm.div_const (r^ρ)).mono' ((outerFlux_measurable hU r).mul hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hl := zero_le_one.trans (arcLog_one z)
  by_cases hz : r ≤ ‖z.2‖
  · rw [le_div_iff₀ hp,outerFlux,if_pos hz,norm_mul,norm_mul,Real.norm_of_nonneg hl,Real.norm_of_nonneg (rhoWeight_nn ρ z)]
    have h := Real.rpow_le_rpow hr.le hz hρ
    calc ‖U z‖ * arcLog z * r^ρ = ‖U z‖ * (r^ρ * arcLog z) := by ring
      _ ≤ _ := by unfold rhoWeight; gcongr
  · rw [outerFlux,if_neg hz,zero_mul,norm_zero]
    positivity

theorem outer_int (hU : Measurable U) (hρ : 0 ≤ ρ) (hi : Integrable (fun z => U z * rhoWeight ρ z)) {r : ℝ} (hr : 0 < r) :
    Integrable (outerFlux r U) := by
  refine (outer_log hU hρ hi hr).norm.mono' (outerFlux_measurable hU r).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_mul,Real.norm_of_nonneg (zero_le_one.trans (arcLog_one z))]
  exact le_mul_of_one_le_right (norm_nonneg _) (arcLog_one z)

theorem inner_int (hU : Measurable U) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hi : Integrable (fun z => U z * rhoWeight ρ z))
    {δ : ℝ} (hd : 0 < δ) (c k : Vel) : Integrable (smallIntegrand δ U c k) := by
  refine (centered_gain hd hU (centeredSmall_measurable hU δ) c k ?_).1
  let C := (Real.pi * δ^2) ^ (-3/2 : ℝ)
  have hC : 0 ≤ C := by simp only [C]; positivity
  refine (hi.norm.const_mul (C * δ^(2-ρ))).mono' ((nearWeight_measurable δ c).mul hU.abs).aestronglyMeasurable ?_
  filter_upwards [pair_norm_pos] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (nearWeight_nonneg hd c z) (abs_nonneg _)),norm_mul,Real.norm_eq_abs,
    Real.norm_of_nonneg (rhoWeight_nn ρ z)]
  have h : nearWeight δ c z ≤ C * δ^(2-ρ) * rhoWeight ρ z := by
    unfold nearWeight
    split
    next hh =>
      have h₁ : ‖z.2‖^2 ≤ δ^(2-ρ) * ‖z.2‖^ρ := by
        have e : ‖z.2‖^2 = ‖z.2‖^(2-ρ) * ‖z.2‖^ρ := by
          rw [← Real.rpow_add hz,← Real.rpow_natCast]; congr 1; push_cast; ring
        rw [e]
        gcongr
        linarith
      have h₂ := (center_bound hd (c-z.1)).2
      calc gCenter δ (c-z.1) * ‖z.2‖^2 ≤ C * (δ^(2-ρ) * ‖z.2‖^ρ) := by gcongr
        _ = C * δ^(2-ρ) * ‖z.2‖^ρ * 1 := by ring
        _ ≤ C * δ^(2-ρ) * ‖z.2‖^ρ * arcLog z := by gcongr; exact arcLog_one z
        _ = _ := by unfold rhoWeight; ring
    next => exact mul_nonneg (by positivity) (rhoWeight_nn _ _)
  calc nearWeight δ c z * |U z| ≤ (C * δ^(2-ρ) * rhoWeight ρ z) * |U z| := by gcongr
    _ = _ := by ring

theorem rho_mono {V : Pair → ℝ} (hV : Measurable V) (hle : ∀ z, |V z| ≤ |U z|)
    (hi : Integrable (fun z => U z * rhoWeight ρ z)) : Integrable (fun z => V z * rhoWeight ρ z) := by
  refine hi.norm.mono' (hV.mul (rhoWeight_meas ρ)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hle z) (norm_nonneg _)

theorem outer_le (r : ℝ) (U : Pair → ℝ) (z : Pair) : |outerFlux r U z| ≤ |U z| := by
  unfold outerFlux
  split_ifs <;> simp
theorem innerF_le (r : ℝ) (U : Pair → ℝ) (z : Pair) : |innerFlux r U z| ≤ |U z| := by
  unfold innerFlux outerFlux
  split_ifs <;> simp
end

/-! ### The exchange for one rotation -/

/-- The smoothed action is controlled for all fluxes. -/
def Acts (K δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) (F : Pair → ℝ) : Prop :=
  ∀ V, Measurable V → rotA R w F V < ⊤ →
    rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ V)) ≤ ENNReal.ofReal K * rotA R w F V

section
variable {δ C : ℝ} {F G U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}
  (hw : PowerWeight (-γ) B w) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : 0 ≤ K) (hact : Acts K δ R w F) (hd : 0 < δ)
  (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
  (hg : Measurable G) (hq : ∀ z, 0 < G z) (hle : ∀ z, pairSmoothed δ F z ≤ G z)
  (hD : rotD R w G < ⊤) (hU : Measurable U) (hA : rotA R w F U < ⊤)
  (hi : Integrable (fun z => U z * rhoWeight ρ z))
include hw hK hact hd hm hp hg hq hle hD

include hU hA in
theorem regular_bound :
    Integrable (rotationPairing R G (Function.uncurry (smoothFlux δ U))) ∧
    |rotationWork R G (Function.uncurry (smoothFlux δ U))| ≤
      Real.sqrt (K * (rotA R w F U).toReal * (rotD R w G).toReal) := by
  have hb := hact U hU hA
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := K)) hA
  have hi := work_perturb_bound hw (smoothPair_meas hm δ) hg (smoothFlux_meas hU δ)
    (smoothPair_nonneg hp hd) hq hle (hb.trans_lt ht) hD
  refine ⟨hi.2.1,(sqrt_work_bound hi.2.2).trans (Real.sqrt_le_sqrt ?_)⟩
  have h := ENNReal.toReal_mono ht.ne hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at h
  exact mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg

include hρ hρ' hU hA hi in
theorem regular_cut {r : ℝ} (hr : r ≤ δ) :
    |rotationWork R G (Function.uncurry (smoothFlux δ U)) -
      rotationWork R G (Function.uncurry (smoothFlux δ (outerFlux r U)))| ≤
      Real.sqrt (K * (rotA R w F (innerFlux r U)).toReal * (rotD R w G).toReal) := by
  have hb {V : Pair → ℝ} (hv : Measurable V) := regular_bound hw hK hact hd hm hp hg hq hle hD hv
  have hc := cut_action r U F w R
  have h₁ := hb hU hA
  have h₂ := hb (outerFlux_measurable hU r) (hc.2.trans_lt hA)
  have h₃ := hb (innerFlux_measurable hU r) (hc.1.trans_lt hA)
  have hi' := inner_int hU hρ hρ' hi hd
  have ho := inner_int (outerFlux_measurable hU r) hρ hρ' (rho_mono (outerFlux_measurable hU r) (outer_le r U) hi) hd
  have eq : rotationWork R G (Function.uncurry (smoothFlux δ U)) -
      rotationWork R G (Function.uncurry (smoothFlux δ (outerFlux r U))) =
      rotationWork R G (Function.uncurry (smoothFlux δ (innerFlux r U))) := by
    unfold rotationWork
    rw [← integral_sub h₁.1 h₂.1]
    apply integral_congr_ae
    filter_upwards with z
    simp only [rotationPairing,Function.uncurry,cut_smoothing_near hr (hi' z.1 z.2) (ho z.1 z.2),sub_mul]
  rw [eq]
  exact h₃.2

variable {H : Density} (hC : 0 ≤ C) (hH : Measurable H) (hb : ∀ v, |H v| ≤ C * velocityLog v)
  (hlog : ∀ z, Real.log (G z) = pairProfile H z)
include hρ hρ' hU hA hi hC hH hb hlog

theorem exchange_base (hi₀ : Integrable U) (hj : Integrable (fun z => U z * arcLog z)) :
    (∫ z, testAgainst δ H R U z) = rotationWork R G (Function.uncurry (smoothFlux δ U)) := by
  have ho := outer_int hU hρ hi hd
  have hs := inner_int hU hρ hρ' hi hd
  have h₁ := (regular_bound hw hK hact hd hm hp hg hq hle hD hU hA).1
  have hl : rotationPairing R G (Function.uncurry (smoothFlux δ U)) =
      fun z => smoothFlux δ U z.1 z.2 * (pairProfile H (turn R z) - pairProfile H z) := by
    funext z
    rw [rotationPairing,Real.log_div (hq _).ne' (hq _).ne',hlog,hlog]
    rfl
  rw [hl] at h₁
  obtain ⟨h₂,heq⟩ := difference_exchange hd hC hH hb R hU hj
  rw [rotationWork,hl]
  exact heq.trans (rotation_pairing_correction hd hU hi₀ ho hs R
    (pairProfile_meas hH) (pairProfile_even H) h₁ h₂).symm

theorem exchange_hard (hj : Integrable (testAgainst δ H R U)) :
    (∫ z, testAgainst δ H R U z) = rotationWork R G (Function.uncurry (smoothFlux δ U)) := by
  let r (n : ℕ) := δ * reciprocalWidth n
  have hr (n) : 0 < r n := mul_pos hd (reciprocalWidth_pos _)
  have hr' (n) : r n ≤ δ := mul_le_of_le_one_right hd.le (reciprocalWidth_le _)
  have ht : Tendsto r atTop (𝓝 0) := by simpa [r] using reciprocalWidth_limit.const_mul δ
  have heq (n) : (∫ z, testAgainst δ H R (outerFlux (r n) U) z) =
      rotationWork R G (Function.uncurry (smoothFlux δ (outerFlux (r n) U))) :=
    exchange_base hw hρ hρ' hK hact hd hm hp hg hq hle hD (outerFlux_measurable hU _)
      ((cut_action (r n) U F w R).2.trans_lt hA)
      (rho_mono (outerFlux_measurable hU _) (outer_le _ U) hi) hC hH hb hlog
      (outer_int hU hρ hi (hr n)) (outer_log hU hρ hi (hr n))
  have ht₁ := cut_test_limit hj ht
  simp_rw [heq] at ht₁
  refine tendsto_nhds_unique ht₁ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha₀ := innerFlux_action_limit hm hU hw.measurable hA ht
  have ht₂ := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp ha₀
  have hzero := ((ht₂.const_mul K).mul_const (rotD R w G).toReal).sqrt
  simp only [ENNReal.toReal_zero,mul_zero,zero_mul,Real.sqrt_zero] at hzero
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
  rw [norm_sub_rev,Real.norm_eq_abs]
  exact regular_cut hw hρ hρ' hK hact hd hm hp hg hq hle hD hU hA hi (hr' n)

end

end

end Kinetic.NoCut.Link
end
