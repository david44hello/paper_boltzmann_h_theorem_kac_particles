module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Turn

/-! ### Large and small relative velocities before the convolution -/

/-- The part of a function at small relative velocities. -/
def innerPart (δ : ℝ) (F : Pair → ℝ) (z : Pair) : ℝ := if δ ≤ ‖z.2‖ then 0 else F z

section parts
variable {δ : ℝ} {F : Pair → ℝ}

theorem large_set : MeasurableSet {z : Pair | δ ≤ ‖z.2‖} := measurableSet_le measurable_const measurable_snd.norm

theorem outer_meas (hm : Measurable F) : Measurable (outerFlux δ F) := Measurable.ite large_set hm measurable_const
theorem inner_meas (hm : Measurable F) : Measurable (innerPart δ F) := Measurable.ite large_set measurable_const hm

theorem outer_nn (hp : ∀ z, 0 ≤ F z) (z : Pair) : 0 ≤ outerFlux δ F z := by
  unfold outerFlux; split_ifs; exacts [hp z,le_rfl]
theorem inner_nn (hp : ∀ z, 0 ≤ F z) (z : Pair) : 0 ≤ innerPart δ F z := by
  unfold innerPart; split_ifs; exacts [le_rfl,hp z]

theorem outer_int (hf : Integrable F) (hm : Measurable F) : Integrable (outerFlux δ F) := by
  refine hf.norm.mono' (outer_meas hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  unfold outerFlux; split_ifs; exacts [le_rfl,by simp]
theorem inner_int (hf : Integrable F) (hm : Measurable F) : Integrable (innerPart δ F) := by
  refine hf.norm.mono' (inner_meas hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  unfold innerPart; split_ifs; exacts [by simp,le_rfl]

theorem outer_even (he : evenPair F) : evenPair (outerFlux δ F) := fun c k => by
  simp only [outerFlux,norm_neg,he c k]
theorem inner_even (he : evenPair F) : evenPair (innerPart δ F) := fun c k => by
  simp only [innerPart,norm_neg,he c k]

theorem outer_turn (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) : outerFlux δ F (turn R z) = if δ ≤ ‖z.2‖ then F (turn R z) else 0 := by
  simp only [outerFlux,turn,R.norm_map]
theorem inner_turn (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) : innerPart δ F (turn R z) = if δ ≤ ‖z.2‖ then 0 else F (turn R z) := by
  simp only [innerPart,turn,R.norm_map]

theorem smooth_parts (hd : 0 < δ) (hf : Integrable F) (hm : Measurable F) (c k : Vel) :
    smoothPair δ F c k = smoothPair δ (outerFlux δ F) c k + smoothPair δ (innerPart δ F) c k := by
  have h₁ := pair_integrable (outer_int (δ := δ) hf hm) hd c k false
  have h₂ := pair_integrable (inner_int (δ := δ) hf hm) hd c k false
  simp only [Bool.false_eq_true,ite_false] at h₁ h₂
  unfold smoothPair
  rw [← integral_add h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [outerFlux,innerPart]
  split_ifs <;> ring

end parts

variable {γ B δ : ℝ} {w : Vel → ℝ} {F : Pair → ℝ}

theorem far_diss (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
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

/-- The cost of the collisions at small relative velocities, seen at any relative velocity. -/
def nearCost (δ : ℝ) (c k : Vel) (F : Pair → ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) : ℝ :=
  gCenter δ (c-z.1) * (Real.exp 1 * gain δ k ^ 2 * ‖z.2‖^4) * localJ (innerPart δ F) R z

theorem nearCost_nn (hd : 0 < δ) (hp : ∀ z, 0 ≤ F z) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (z : Pair) :
    0 ≤ nearCost δ c k F R z :=
  mul_nonneg (mul_nonneg (center_bound hd _).1.le (by positivity)) (localJ_nonneg (inner_nn hp) R z)

theorem gap_square {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (x-y)^2 ≤ (x+y)/2 * ((x-y) * Real.log (x/y)) := by
  have h₁ := mean_times_log hx hy
  have h₂ := mul_le_mul_of_nonneg_right (mean_upper hx.le hy.le) (j_nonneg hx.le hy.le)
  calc (x-y)^2 = logMean x y * ((x-y) * Real.log (x/y)) := by rw [sq]; nth_rw 2 [← h₁]; ring
    _ ≤ _ := h₂

theorem near_control (hd : 0 < δ) (h k : Vel) (hh : ‖h‖ ≤ δ) {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hfin : diss 1 x y < ⊤) :
    (p * radialFactor δ h * (Real.cosh (crossArg δ k h) - 1) * (x-y))^2 ≤
      (p * radialFactor δ h * ((x+y)/2)) * (p * (Real.exp 1 * gain δ k ^ 2 * ‖h‖^4) * ((x-y) * Real.log (x/y))) := by
  rcases admissible_pair hx hy hfin with ⟨hx',hy'⟩ | ⟨rfl,rfl⟩
  swap
  · simp
  have h₁ : (radialFactor δ h * (Real.cosh (crossArg δ k h) - 1))^2 ≤ (gain δ k * ‖h‖^2)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (center_flux_gain hd k h hh) 2
  have h₂ : 1 ≤ radialFactor δ h * Real.exp 1 := by
    calc (1:ℝ) = Real.exp (-1) * Real.exp 1 := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (radial_floor hd hh) (Real.exp_pos _).le
  have h₃ := gap_square hx' hy'
  have h₄ : 0 ≤ (x+y)/2 * ((x-y) * Real.log (x/y)) := (sq_nonneg _).trans h₃
  calc _ = p^2 * ((radialFactor δ h * (Real.cosh (crossArg δ k h) - 1))^2 * (x-y)^2) := by ring
    _ ≤ p^2 * ((gain δ k * ‖h‖^2)^2 * ((x+y)/2 * ((x-y) * Real.log (x/y)))) := by gcongr
    _ ≤ (radialFactor δ h * Real.exp 1) * (p^2 * ((gain δ k * ‖h‖^2)^2 * ((x+y)/2 * ((x-y) * Real.log (x/y))))) :=
      le_mul_of_one_le_left (by positivity) h₂
    _ = _ := by ring

theorem near_transfer (hd : 0 < δ) (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hn : ¬ (innerPart δ F =ᵐ[volume] 0)) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) (hi : Integrable (nearCost δ c k F R)) :
    (smoothPair δ (innerPart δ F) c k - smoothPair δ (innerPart δ F) c (R k)) *
      Real.log (smoothPair δ (innerPart δ F) c k / smoothPair δ (innerPart δ F) c (R k)) ≤
      gRel δ k * ∫ z, nearCost δ c k F R z := by
  let E := innerPart δ F
  have hE : Integrable E := inner_int hf hm
  have hE0 : ∀ z, 0 ≤ E z := inner_nn hp
  have hEe : evenPair E := inner_even he
  let G : Pair → ℝ := fun z => E (turn R z)
  have hg : Integrable G := (turn_preserves R).integrable_comp_of_integrable hE
  have hg' : evenPair G := even_turn R hEe
  have hN : localMass δ c G = localMass δ c E := mass_turn R δ c E
  have hg0 : ∀ z, 0 ≤ G z := fun z => hE0 _
  obtain ⟨hm', hmean⟩ := localMass_avg hE hg hd c hN
  obtain ⟨hu, hdiff⟩ := smoothPair_residual hE hg hEe hg' hd c k hN
  change (smoothPair δ E c k - smoothPair δ E c (R k)) * Real.log (smoothPair δ E c k / smoothPair δ E c (R k)) ≤ _
  rw [smoothing_turn R δ c k E]
  apply gaussian_cancel_integral (rel_bound hd k).1 hm' hi _ _ _ hu.aestronglyMeasurable _ hdiff
  · rw [hmean]
    exact smoothPair_lower hE hEe hE0 hd c k
  · rw [hmean, ← hN]
    exact smoothPair_lower hg hg' hg0 hd c k
  · filter_upwards with z
    exact mul_nonneg (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le)
      (div_nonneg (add_nonneg (hE0 z) (hg0 z)) (by norm_num))
  · exact ae_of_all _ (nearCost_nn hd hp R c k)
  · rw [hmean]
    exact localMass_pos hE hE0 hn hd c
  · filter_upwards [hfin] with z hz
    by_cases hh : δ ≤ ‖z.2‖
    · have e₁ : E z = 0 := if_pos hh
      have e₂ : G z = 0 := by simp only [G,E,inner_turn,if_pos hh]
      rw [e₁,e₂,sub_zero,mul_zero,zero_pow two_ne_zero]
      refine mul_nonneg (by simp) (nearCost_nn hd hp R c k z)
    · have e₁ : E z = F z := if_neg hh
      have e₂ : G z = F (turn R z) := by simp only [G,E,inner_turn,if_neg hh]
      have e₃ : localJ (innerPart δ F) R z = localJ F R z := by
        change (E z - G z) * Real.log (E z / G z) = _; rw [e₁,e₂]; rfl
      rw [e₁,e₂]
      unfold nearCost
      rw [e₃]
      exact near_control hd z.2 k (not_le.mp hh).le (p := gCenter δ (c-z.1)) (hp z) (hp _) hz

theorem near_diss (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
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
theorem hard_dissipation (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hf : Integrable F)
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

end Kinetic.NoCut.Turn
end
