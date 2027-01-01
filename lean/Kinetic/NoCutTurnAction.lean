module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnHole

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Turn

variable {γ B δ : ℝ} {w : Vel → ℝ} {F U : Pair → ℝ}

/-! ### The action at large relative velocities before the convolution -/

theorem rel_absorb (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hd : 0 < δ) (k h : Vel) :
    gRel δ (k-h) * ‖h‖ ^ γ ≤ 8 * (4 * Real.pi * (2*δ)^2) ^ (-3/2:ℝ) * (1 + ‖k‖ + δ * Real.exp 110) := by
  let s := ‖k-h‖/δ
  have hs : 0 ≤ s := by positivity
  have hq := rel_bound (δ := 2*δ) (by positivity) (k-h)
  have h₁ : ‖h‖ ^ γ ≤ 1 + ‖h‖ := by
    rcases le_total ‖h‖ 1 with h' | h'
    · linarith [Real.rpow_le_one (norm_nonneg _) h' h0,norm_nonneg h]
    · have := Real.rpow_le_rpow_of_exponent_le h' h1
      rw [Real.rpow_one] at this
      linarith
  have h₂ : ‖h‖ ≤ ‖k‖ + δ * s := by
    have h₃ : δ * s = ‖k-h‖ := by simp only [s]; field_simp
    rw [h₃]
    simpa using norm_sub_le k (k-h)
  have h₄ : Real.exp (-(3:ℝ)/16 * s^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
  have h₅ : s * Real.exp (-(3:ℝ)/16 * s^2) ≤ Real.exp 110 := by
    calc s * Real.exp (-(3:ℝ)/16 * s^2) ≤ Real.exp s * Real.exp (-(3:ℝ)/16 * s^2) := by
          gcongr; linarith [Real.add_one_le_exp s]
      _ = Real.exp (s + -(3:ℝ)/16 * s^2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s-3)])
  have h₆ : Real.exp (-(3:ℝ)/16 * s^2) * ‖h‖ ^ γ ≤ 1 + ‖k‖ + δ * Real.exp 110 := by
    calc _ ≤ Real.exp (-(3:ℝ)/16 * s^2) * (1 + ‖k‖ + δ * s) := by gcongr; linarith
      _ = Real.exp (-(3:ℝ)/16 * s^2) * (1+‖k‖) + δ * (s * Real.exp (-(3:ℝ)/16 * s^2)) := by ring
      _ ≤ 1 * (1+‖k‖) + δ * Real.exp 110 := by gcongr
      _ = _ := by ring
  rw [relative_doubling hd (k-h)]
  change 8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h) * ‖h‖ ^ γ ≤ _
  calc _ = 8 * gRel (2*δ) (k-h) * (Real.exp (-(3:ℝ)/16 * s^2) * ‖h‖ ^ γ) := by ring
    _ ≤ _ := by gcongr; exact hq.2

theorem far_cost_int (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {A : Pair → ℝ≥0∞}
    (hi : Integrable (fun z => (A z).toReal)) (c k : Vel) :
    Integrable (fun z => smoothWeight δ c k z * outerDensity δ w A z) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  let g : Pair → ℝ := fun z => smoothWeight δ c k z * (if δ ≤ ‖z.2‖ then w z.2 else 0)
  have hm : Measurable g := (measurable_smoothWeight δ c k).mul
    (Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) (hw.measurable.comp measurable_snd) measurable_const)
  let M := (Real.pi * δ^2) ^ (-3/2:ℝ) * (B * (8 * (4 * Real.pi * (2*δ)^2) ^ (-3/2:ℝ) * (1 + ‖k‖ + δ * Real.exp 110)))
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
        _ ≤ M := mul_le_mul hc.2 (mul_le_mul_of_nonneg_left (rel_absorb h0 h1 hd k z.2) hB)
            (by positivity) (by positivity)
    · simp only [g,if_neg hz,mul_zero,norm_zero]; exact hM
  refine (hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hg)).congr (ae_of_all _ fun z => ?_)
  simp only [g,outerDensity]
  split_ifs <;> ring

theorem far_square (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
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

/-- The cost of the large relative velocities before the convolution, at one point after it. -/
def farKernel (δ : ℝ) (w : Vel → ℝ) (A : Pair → ℝ≥0∞) (x z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal ((w x.2)⁻¹ * (smoothWeight δ x.1 x.2 z * outerDensity δ w A z))

theorem farKernel_meas (hw : Measurable w) {A : Pair → ℝ≥0∞} (hA : Measurable A) :
    Measurable (Function.uncurry (farKernel δ w A)) := by
  have h₁ : Measurable (fun p : Pair × Pair => outerDensity δ w A p.2) := by
    have : Measurable (outerDensity δ w A) := Measurable.ite (measurableSet_le measurable_const measurable_snd.norm)
      ((hw.comp measurable_snd).mul hA.ennreal_toReal) measurable_const
    exact this.comp measurable_snd
  have h₂ : Measurable (fun p : Pair × Pair => smoothWeight δ p.1.1 p.1.2 p.2) := by
    unfold smoothWeight gCenter gRel; fun_prop
  have h₃ : Measurable (fun p : Pair × Pair => (w p.1.2)⁻¹) := (hw.comp (measurable_snd.comp measurable_fst)).inv
  exact (h₃.mul (h₂.mul h₁)).ennreal_ofReal

theorem far_point (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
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

theorem far_column (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (A : Pair → ℝ≥0∞) (z : Pair) :
    (∫⁻ x, farKernel δ w A x z) ≤ ENNReal.ofReal (B^2 * holeConst) * A z := by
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

/-! ### The action at small relative velocities before the convolution -/

theorem small_weight (h0 : 0 ≤ γ) (hw : PowerWeight (-γ) B w) {h : Vel} (hh : 0 < ‖h‖) (hi : ‖h‖ ≤ δ) :
    ‖h‖^4 * w h ≤ B * (δ^4 * δ ^ γ) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  calc ‖h‖^4 * w h ≤ δ^4 * (B * δ ^ γ) := by
        refine mul_le_mul (pow_le_pow_left₀ hh.le hi 4) ?_ (hw.pos hh).le (by positivity)
        exact (weight_high hw hh).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hi h0) hB)
    _ = _ := by ring

theorem near_square (h0 : 0 ≤ γ) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c : Vel) :
    Integrable (fun z => nearWeight δ c z * |U z|) ∧
    (∫ z, nearWeight δ c z * |U z|)^2 ≤ localMass δ c F *
      (Real.exp 1 * (B * (δ^4 * δ ^ γ)) * ∫ z, centerCost δ c (actionDensity R w F U) z) := by
  have hg : Integrable (fun z => F (turn R z)) := (turn_preserves R).integrable_comp_of_integrable hf
  obtain ⟨ht, hi⟩ := real_action hm hU hw.measurable hfin
  obtain ⟨hm', hmean⟩ := localMass_avg hf hg hd c (mass_turn R δ c F)
  let K := B * (δ^4 * δ ^ γ)
  have hb := zero_le_one.trans hw.one_le
  have hk : 0 ≤ Real.exp 1 * K := by unfold K; positivity
  let A := actionDensity R w F U
  have hd' := (centerCost_integrable hd c hi).const_mul (Real.exp 1 * K)
  have hmeas := ((nearWeight_measurable δ c).mul hU.abs).aestronglyMeasurable (μ := volume)
  have hm0 (z : Pair) : 0 ≤ damping δ c z * ((F z + F (turn R z))/2) :=
    mul_nonneg (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le)
      (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))
  have hd0 (z : Pair) : 0 ≤ Real.exp 1 * K * centerCost δ c A z :=
    mul_nonneg hk (mul_nonneg (center_bound hd _).1.le ENNReal.toReal_nonneg)
  rw [← integral_const_mul]
  refine weighted_cs hm' hd' (ae_of_all _ hm0) (ae_of_all _ hd0) hmeas ?_ hmean.le
  filter_upwards [pair_norm_pos, ht] with z hz ht'
  unfold nearWeight
  split
  next hh =>
    exact action_factor_small (p := gCenter δ (c-z.1)) (hw.pos hz).le
      (hp z) (hp (turn R z)) (radial_floor hd hh.le) (small_weight h0 hw hz hh.le) ht'
  next =>
    rw [zero_mul, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (hm0 z) (hd0 z)

theorem near_point (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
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
def actConst (B : ℝ) : ℝ := 2 * (B^2 * holeConst + nearConstant B)

/-- Proposition 13.2(b). -/
theorem hard_action (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) :
    rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤ ENNReal.ofReal (actConst B) * rotA R w F U := by
  let u : Pair → ℝ := fun x => smoothPair δ (outerFlux δ U) x.1 x.2
  let v : Pair → ℝ := fun x => smallFlux δ U x.1 x.2
  let m : Pair → ℝ := fun x => w x.2 * localMean R (pairSmoothed δ F) x
  have hq := measurable_actionDensity hm hU hw.measurable R
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  have htwo : 0 < 2*δ := by positivity
  have hn : 0 ≤ nearConstant B := by unfold nearConstant; positivity
  have hh := holeConst_nn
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

end Kinetic.NoCut.Turn
end
