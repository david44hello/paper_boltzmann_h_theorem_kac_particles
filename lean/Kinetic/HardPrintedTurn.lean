module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedTurnWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
namespace Turn
open NoCut.Turn (bump weight_low weight_high norm_split gain_square dim_three diss_add outer_int inner_int outer_meas inner_meas outer_nn
  inner_nn outer_even inner_even outer_turn inner_turn innerPart smooth_parts nearCost nearCost_nn near_transfer farKernel farKernel_meas
  small_weight near_square)

variable {γ B δ : ℝ} {w : Vel → ℝ} {F U : Pair → ℝ}

theorem far_diss (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : 0 < ‖k‖)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) :
    diss (w k) (smoothPair δ (outerFlux δ F) c k) (smoothPair δ (outerFlux δ F) c (R k)) ≤
      ∫⁻ z : Pair, gaussianKernel δ (2*δ) Prod.snd (c,k) z *
        (ENNReal.ofReal (8 * B^2 * Real.exp 110) * diss (w z.2) (F z) (F (turn R z))) := by
  by_cases hn : outerFlux δ F =ᵐ[volume] 0
  · simp [smoothPair_zero hn,diss]
  refine (outer_extended hd (outer_int hf hm) (outer_meas hm) (outer_nn hp) (outer_even he) hn R c k (hw.pos hk) ?_).trans
    (lintegral_mono_ae ?_)
  · filter_upwards [hfin] with z hz
    rw [outer_turn]
    unfold outerFlux
    split_ifs
    · exact hz
    · simp [diss]
  · filter_upwards with z
    have hc := (center_bound hd (c-z.1)).1.le
    have hq := (rel_bound (δ := 2*δ) (by positivity) (k-z.2)).1.le
    by_cases hz : δ ≤ ‖z.2‖
    · refine lift_weight_bound hc hq (by positivity) ?_
      have h := mul_le_mul_of_nonneg_left (far_weight h0 h1 hw hd hk hz) (mul_nonneg hc (localJ_nonneg hp R z))
      have e : localJ (outerFlux δ F) R z = localJ F R z := by
        have e₁ : outerFlux δ F z = F z := if_pos hz
        unfold localJ; rw [outer_turn,e₁,if_pos hz]
      rw [e]
      unfold localJ at *
      convert h using 1 <;> ring
    · have e : localJ (outerFlux δ F) R z = 0 := by simp only [localJ,outer_turn,outerFlux,if_neg hz]; simp
      rw [e]; simp

theorem near_diss (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : 0 < ‖k‖)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) :
    diss (w k) (smoothPair δ (innerPart δ F) c k) (smoothPair δ (innerPart δ F) c (R k)) ≤
      ∫⁻ z : Pair, gaussianKernel δ (2*δ) (fun _ => 0) (c,k) z *
        (ENNReal.ofReal (Real.exp 1 * (8 * B^2 * Real.exp 110)) * diss (w z.2) (F z) (F (turn R z))) := by
  by_cases hn : innerPart δ F =ᵐ[volume] 0
  · simp [smoothPair_zero hn,diss]
  have hx := positive_smoothing (inner_int hf hm) (inner_nn hp) (inner_even he) hn hd c k
  have hy := positive_smoothing (inner_int hf hm) (inner_nn hp) (inner_even he) hn hd c (R k)
  have hb := hw.pos hk
  have hq := (rel_bound hd k).1
  have h₁ : diss (w k) (smoothPair δ (innerPart δ F) c k) (smoothPair δ (innerPart δ F) c (R k)) ≤
      ∫⁻ z, ENNReal.ofReal ((w k * gRel δ k) * nearCost δ c k F R z) := by
    rw [positive_diss_eq hx hy]
    refine bound_of_finite_cost (mul_pos hb hq) ?_ (ae_of_all _ (nearCost_nn hd hp R c k)) fun hi => ?_
    · unfold nearCost
      refine Measurable.mul ?_ (localJ_measurable (inner_meas hm) R)
      unfold gCenter
      fun_prop
    · rw [mul_assoc (w k)]
      exact mul_le_mul_of_nonneg_left (near_transfer hd hf hm hp he hn R c k hfin hi) hb.le
  refine h₁.trans (lintegral_mono_ae ?_)
  filter_upwards [pair_norm_pos] with z hz
  have hc := (center_bound hd (c-z.1)).1.le
  have hq' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  simp only [gaussianKernel,sub_zero]
  by_cases hh : δ ≤ ‖z.2‖
  · have e : localJ (innerPart δ F) R z = 0 := by simp only [localJ,inner_turn,innerPart,if_pos hh]; simp
    unfold nearCost
    rw [e]; simp
  · refine lift_weight_bound hc hq' (by positivity) ?_
    have h := mul_le_mul_of_nonneg_left (near_weight h0 h1 hw hd hk hz (not_le.mp hh).le)
      (mul_nonneg (mul_nonneg hc (Real.exp_pos 1).le) (localJ_nonneg hp R z))
    have e : localJ (innerPart δ F) R z = localJ F R z := by
      have e₁ : innerPart δ F z = F z := if_neg hh
      unfold localJ; rw [inner_turn,e₁,if_neg hh]
    unfold nearCost
    rw [e]
    unfold localJ at *
    convert h using 1 <;> ring

/-- The constant of the first estimate. -/
def dissConst (B : ℝ) : ℝ := 8 * B^2 * Real.exp 110 + Real.exp 1 * (8 * B^2 * Real.exp 110)

/-- Proposition 13.2(a). -/
theorem hard_dissipation (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal (dissConst B) * rotD R w F := by
  have hB : 0 < B := zero_lt_one.trans_le hw.one_le
  by_cases ht : rotD R w F = ⊤
  · have hpos : 0 < dissConst B := by unfold dissConst; positivity
    rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hfin := finite_input hw hm (lt_top_iff_ne_top.mpr ht)
  let Q : Pair → ℝ≥0∞ := fun z => diss (w z.2) (F z) (F (turn R z))
  have hq : Measurable Q := measurable_diss (hw.measurable.comp measurable_snd) hm (hm.comp (turn_preserves R).measurable)
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  unfold dissConst
  rw [ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  calc rotD R w (pairSmoothed δ F)
      ≤ ∫⁻ x : Pair, ((∫⁻ z, gaussianKernel δ (2*δ) Prod.snd x z * (ENNReal.ofReal (8 * B^2 * Real.exp 110) * Q z)) +
          ∫⁻ z, gaussianKernel δ (2*δ) (fun _ => 0) x z * (ENNReal.ofReal (Real.exp 1 * (8 * B^2 * Real.exp 110)) * Q z)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [pair_norm_pos] with x hx
        have e₁ : pairSmoothed δ F x = _ := smooth_parts hd hf hm x.1 x.2
        have e₂ : pairSmoothed δ F (turn R x) = _ := smooth_parts hd hf hm x.1 (R x.2)
        rw [e₁,e₂]
        have pos (G : Pair → ℝ) (hG : ∀ z, 0 ≤ G z) (c k : Vel) : 0 ≤ smoothPair δ G c k :=
          integral_nonneg fun z => mul_nonneg (mul_nonneg (center_bound hd _).1.le (rel_bound hd _).1.le) (hG z)
        exact (diss_add (hw.pos hx) (pos _ (outer_nn hp) _ _) (pos _ (outer_nn hp) _ _) (pos _ (inner_nn hp) _ _)
          (pos _ (inner_nn hp) _ _)).trans (add_le_add (far_diss h0 h1 hw hd hf hm hp he R x.1 x.2 hx hfin)
            (near_diss h0 h1 hw hd hf hm hp he R x.1 x.2 hx hfin))
    _ ≤ _ := by
        rw [lintegral_add_left (cost_measurable hq (measurable_gaussianKernel measurable_snd))]
        exact add_le_add (gaussian_transfer hd (by positivity) measurable_snd hq _) (gaussian_transfer hd (by positivity) hy hq _)

theorem far_cost_int (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {A : Pair → ℝ≥0∞}
    (hi : Integrable (fun z => (A z).toReal)) (c k : Vel) :
    Integrable (fun z => smoothWeight δ c k z * outerDensity δ w A z) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  let g : Pair → ℝ := fun z => smoothWeight δ c k z * (if δ ≤ ‖z.2‖ then w z.2 else 0)
  have hm : Measurable g := (measurable_smoothWeight δ c k).mul
    (Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) (hw.measurable.comp measurable_snd) measurable_const)
  obtain ⟨M₀,hM₀,hab⟩ := rel_absorb h0 h1 hd k
  let M := (Real.pi * δ^2) ^ (-3/2:ℝ) * (B * M₀)
  have hg : ∀ z, ‖g z‖ ≤ M := by
    intro z
    have hc := center_bound hd (c-z.1)
    have hq := (rel_bound hd (k-z.2)).1.le
    have hM : 0 ≤ M := by simp only [M]; positivity
    by_cases hz : δ ≤ ‖z.2‖
    · have hz0 := hd.trans_le hz
      simp only [g,if_pos hz]
      rw [Real.norm_of_nonneg (mul_nonneg (smoothWeight_pos hd c k z).le (hw.pos hz0).le)]
      unfold smoothWeight
      calc gCenter δ (c-z.1) * gRel δ (k-z.2) * w z.2 ≤ gCenter δ (c-z.1) * gRel δ (k-z.2) * (B * ‖z.2‖ ^ γ) :=
            mul_le_mul_of_nonneg_left (weight_high hw hz0) (mul_nonneg hc.1.le hq)
        _ = gCenter δ (c-z.1) * (B * (gRel δ (k-z.2) * ‖z.2‖ ^ γ)) := by ring
        _ ≤ M := mul_le_mul hc.2 (mul_le_mul_of_nonneg_left (hab z.2) hB)
            (by positivity) (by positivity)
    · simp only [g,if_neg hz,mul_zero,norm_zero]; exact hM
  refine (hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hg)).congr (ae_of_all _ fun z => ?_)
  simp only [g,outerDensity]
  split_ifs <;> ring

theorem far_square (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hu : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c k : Vel) :
    (smoothPair δ (outerFlux δ U) c k)^2 ≤
      localMean R (pairSmoothed δ F) (c,k) * smoothPair δ (outerDensity δ w (actionDensity R w F U)) c k := by
  obtain ⟨ht, hi⟩ := real_action hm hu hw.measurable hfin
  obtain ⟨hm', hj⟩ := mean_smoothing hd hf hm hp he R c k
  let A := actionDensity R w F U
  have hd' : Integrable (fun z => smoothWeight δ c k z * outerDensity δ w A z) := far_cost_int h0 h1 hw hd hi c k
  have hu' : Measurable (outerFlux δ U) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) hu measurable_const
  refine (weighted_cs (u := fun z => smoothWeight δ c k z * outerFlux δ U z) hm' hd' ?_ ?_ ((measurable_smoothWeight δ c k).mul hu').aestronglyMeasurable ?_ hj).2
  · filter_upwards with z
    exact mul_nonneg (smoothWeight_pos hd c k z).le (mean_nonneg (hp _) (hp _))
  · filter_upwards with z
    exact mul_nonneg (smoothWeight_pos hd c k z).le (nonneg_outer_density hw hd A z)
  · filter_upwards [ht, pair_norm_pos] with z hz hk
    by_cases hh : δ ≤ ‖z.2‖
    · simp only [outerFlux, outerDensity, if_pos hh]
      rw [← mul_assoc _ (w z.2) _]
      exact (action_factor (p := smoothWeight δ c k z) (hw.pos hk).le (hp z) (hp (turn R z)) hz).le
    · simp [outerFlux, outerDensity, hh]

theorem far_point (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (x : Pair) (hk : 0 < ‖x.2‖) :
    quadratic (smoothPair δ (outerFlux δ U) x.1 x.2) (w x.2 * localMean R (pairSmoothed δ F) x) ≤
      ∫⁻ z, farKernel δ w (actionDensity R w F U) x z := by
  let A := actionDensity R w F U
  let d := fun z => smoothWeight δ x.1 x.2 z * outerDensity δ w A z
  have hi : Integrable d := far_cost_int h0 h1 hw hd (real_action hm hU hw.measurable hfin).2 x.1 x.2
  have hd0 (z) : 0 ≤ d z := mul_nonneg (smoothWeight_pos hd x.1 x.2 z).le (nonneg_outer_density hw hd A z)
  have hf' := mass_floor hf hp he hd R x.1 x.2
  have hm0 := (mul_nonneg (rel_bound hd x.2).1.le hf'.1).trans hf'.2
  have hw' := hw.pos hk
  refine le_trans (quadratic_of_square (mul_nonneg hw'.le hm0)
    (mul_nonneg (inv_nonneg.mpr hw'.le) (integral_nonneg (μ := volume) hd0)) ?_) ?_
  · rw [mul_mul_mul_comm, mul_inv_cancel₀ hw'.ne', one_mul]
    exact far_square h0 h1 hw hd hf hm hp he hU hfin x.1 x.2
  · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (ae_of_all _ fun z => mul_nonneg (inv_nonneg.mpr hw'.le) (hd0 z))]
    exact le_rfl

theorem far_column (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (A : Pair → ℝ≥0∞) (z : Pair) :
    (∫⁻ x, farKernel δ w A x z) ≤ ENNReal.ofReal (B^2 * (holeConst γ)) * A z := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  by_cases hz : δ ≤ ‖z.2‖
  swap
  · simp [farKernel,outerDensity,hz]
  have hh := hd.trans_le hz
  let p : Vel → ℝ≥0∞ := fun c => ENNReal.ofReal (gCenter δ (c-z.1))
  let q : Vel → ℝ≥0∞ := fun k => ENNReal.ofReal (B^2 * ((‖z.2‖/‖k‖) ^ γ * gRel δ (k-z.2)))
  have hp : Measurable p := by simp only [p]; unfold gCenter; fun_prop
  have hq : Measurable q := by simp only [q]; unfold gRel; fun_prop
  calc (∫⁻ x, farKernel δ w A x z) ≤ ∫⁻ x : Pair, p x.1 * q x.2 * A z := by
        refine lintegral_mono_ae ?_
        filter_upwards [pair_norm_pos] with x hx
        have hc := (center_bound hd (x.1-z.1)).1.le
        have hg := (rel_bound hd (x.2-z.2)).1.le
        have hwx := hw.pos hx
        have h₁ : (w x.2)⁻¹ * w z.2 ≤ B^2 * (‖z.2‖/‖x.2‖) ^ γ := by
          rw [inv_mul_le_iff₀ hwx,Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
          have h₂ := weight_low hw hx
          have h₃ := weight_high hw hh
          have h₄ : 0 < ‖x.2‖ ^ γ := by positivity
          calc w z.2 ≤ B * ‖z.2‖ ^ γ := h₃
            _ = B * (‖z.2‖ ^ γ / ‖x.2‖ ^ γ) * ‖x.2‖ ^ γ := by field_simp
            _ ≤ B * (‖z.2‖ ^ γ / ‖x.2‖ ^ γ) * (B * w x.2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
            _ = _ := by ring
        simp only [p,q,farKernel,outerDensity,if_pos hz]
        rw [← ENNReal.ofReal_mul hc]
        refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_toReal_le (a := A z)) _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold smoothWeight
        calc _ = gCenter δ (x.1-z.1) * gRel δ (x.2-z.2) * (A z).toReal * ((w x.2)⁻¹ * w z.2) := by ring
          _ ≤ gCenter δ (x.1-z.1) * gRel δ (x.2-z.2) * (A z).toReal * (B^2 * (‖z.2‖/‖x.2‖) ^ γ) :=
            mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg hc hg) ENNReal.toReal_nonneg)
          _ = _ := by ring
    _ = (∫⁻ k, q k) * A z := integrate_marginals hp hq (center_unit hd _) _
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        simp only [q]
        simp_rw [ENNReal.ofReal_mul (sq_nonneg B)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hole_mean h0 h1 hd hh) _

theorem near_point (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c k : Vel) (hk : 0 < ‖k‖) :
    quadratic (smallFlux δ U c k) (w k * localMean R (pairSmoothed δ F) (c,k)) ≤
      ∫⁻ z, gaussianKernel δ (2*δ) (fun _ => 0) (c,k) z *
        (ENNReal.ofReal (nearConstant B) * actionDensity R w F U z) := by
  let A := actionDensity R w F U
  have hd' : Integrable (centerCost δ c A) := centerCost_integrable hd c (real_action hm hU hw.measurable hfin).2
  have hD : 0 ≤ ∫ z, centerCost δ c A z :=
    integral_nonneg fun z => mul_nonneg (center_bound hd _).1.le ENNReal.toReal_nonneg
  obtain ⟨hN, hM⟩ := mass_floor hf hp he hd R c k
  obtain ⟨hi, hl⟩ := near_square h0 hw hd hf hm hp hU hfin c
  have hv := (centered_gain hd hU (centeredSmall_measurable hU δ) c k hi).2
  have hq := (rel_bound hd k).1.le
  have hq' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  have hm0 := (mul_nonneg hq hN).trans hM
  have hw' := (hw.pos hk).le
  have hs := centered_algebra hq (gain_nonneg δ k) hN hw' (zero_le_one.trans hw.one_le)
    hD (by positivity : 0 ≤ δ^4 * δ ^ γ) hq' hM hl hv (near_weight_action h0 h1 hw hd hk)
  have hb : 0 ≤ nearConstant B := by unfold nearConstant; positivity
  have hr := mul_nonneg hq' hb
  refine le_trans (quadratic_of_square (mul_nonneg hw' hm0) (mul_nonneg hr hD) hs) ?_
  have hbnd := weighted_ofReal_transfer (A := A) (p := fun z => gCenter δ (c-z.1))
    hr (fun z => (center_bound hd _).1.le) hd'
  refine le_trans hbnd (lintegral_mono ?_)
  intro z
  simp only [gaussianKernel, sub_zero, ENNReal.ofReal_mul hq', mul_assoc]
  exact le_rfl

/-- The constant of the second estimate. -/
def actConst (γ B : ℝ) : ℝ := 2 * (B^2 * holeConst γ + nearConstant B)

/-- Proposition 13.2(b). -/
theorem hard_action (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) :
    rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤ ENNReal.ofReal (actConst γ B) * rotA R w F U := by
  let u : Pair → ℝ := fun x => smoothPair δ (outerFlux δ U) x.1 x.2
  let v : Pair → ℝ := fun x => smallFlux δ U x.1 x.2
  let m : Pair → ℝ := fun x => w x.2 * localMean R (pairSmoothed δ F) x
  have hq := measurable_actionDensity hm hU hw.measurable R
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  have htwo : 0 < 2*δ := by positivity
  have hn : 0 ≤ nearConstant B := by unfold nearConstant; positivity
  have hh := holeConst_nn (γ := γ)
  rw [actConst, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) hn,
    ENNReal.ofReal_ofNat, mul_assoc, add_mul]
  refine sum_quadratic_integral (u := u) (v := v) (m := m)
    (f := fun x => ∫⁻ z, farKernel δ w (actionDensity R w F U) x z)
    (farKernel_meas hw.measurable hq).lintegral_prod_right' ?_ ?_ ?_
    (bounded_transfer hq (farKernel_meas hw.measurable hq) (far_column h0 h1 hw hd _)) (gaussian_transfer hd htwo hy hq _)
  · filter_upwards [pair_norm_pos] with z hz
    have h := mass_floor hf hp he hd R z.1 z.2
    exact mul_nonneg (hw.pos hz).le ((mul_nonneg (rel_bound hd _).1.le h.1).trans h.2)
  · filter_upwards [pair_norm_pos] with z hz
    exact far_point h0 h1 hw hd hf hm hp he hU hfin z hz
  · filter_upwards [pair_norm_pos] with z hz
    exact near_point h0 h1 hw hd hf hm hp he hU hfin z.1 z.2 hz

end Turn

/-- The rate on the relative velocities for one rotation: a power times a factor between `1/B` and `B` that the
rotation and the reflection do not change. -/
structure RotationRate (γ B : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) : Prop where
  meas : Measurable w
  lower : ∀ k, 0 < ‖k‖ → B⁻¹ * ‖k‖ ^ γ ≤ w k
  upper : ∀ k, 0 < ‖k‖ → w k ≤ B * ‖k‖ ^ γ
  turn : ∀ k, w (R k) = w k
  reflect : ∀ k, w (-k) = w k

/-- Proposition 13.2, one rotation for hard potentials. The constant depends only on the exponent and on the
constant of the class. -/
def OneRotation : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 3 → ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ), RotationRate γ B R w →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ F : Pair → ℝ, Measurable F → (∀ z, 0 ≤ F z) → evenPair F →
      Integrable (fun z => (1 + ‖z.2‖^2) * F z) →
        rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal C * rotD R w F ∧
        ∀ U : Pair → ℝ, Measurable U → evenPair U → rotA R w F U < ⊤ →
          rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤ ENNReal.ofReal C * rotA R w F U

theorem one_rotation : OneRotation := by
  intro γ h0 h1 B hB
  have hh := Turn.holeConst_nn (γ := γ)
  have k₁ : 0 ≤ Turn.dissConst B := by unfold Turn.dissConst; positivity
  refine ⟨max (Turn.dissConst B) (Turn.actConst γ B),le_max_of_le_left k₁,fun R w hw δ hd _ F hm hp he hi => ?_⟩
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hP : PowerWeight (-γ) B w := by
    refine ⟨hw.meas,hB,fun k hk => ?_,fun k hk => by rw [neg_neg]; exact hw.upper k hk⟩
    rw [neg_neg]
    have := mul_le_mul_of_nonneg_left (hw.lower k hk) hB0.le
    rwa [← mul_assoc,mul_inv_cancel₀ hB0.ne',one_mul] at this
  have hf : Integrable F := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hp z)]
    exact le_mul_of_one_le_left (hp z) (by linarith [sq_nonneg ‖z.2‖])
  exact ⟨(Turn.hard_dissipation h0 h1 hP hd hf hm hp he R).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _),fun U hU _ hfin =>
    (Turn.hard_action h0 h1 hP hd hf hm hp he hU hfin).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩

end Kinetic.Printed
end
