module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FarEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

section
variable {F U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} {a B r δ : ℝ} {w : Vel → ℝ}

theorem action_support (hw : PowerWeight a B w) (hp : ∀ z, 0 ≤ F z) (hm : Measurable F)
    (hU : Measurable U) (ha : rotA R w F U < ⊤) :
    ∀ᵐ z : Pair,
      (farConstant B * actionField R w F U z = 0 → rotationPairing R F U z = 0) ∧
      (farConstant B * actionField R w F U z ≠ 0 → 0 < F z ∧ 0 < F (turn R z)) := by
  have hb := zero_lt_one.trans_le hw.one_le
  have hc : 0 < farConstant B := by unfold farConstant; positivity
  filter_upwards [(real_action hm hU hw.measurable ha).1, pair_norm_pos] with z hz hk
  have hq : U z ^ 2 = w z.2 * localMean R F z * actionField R w F U z :=
    quadratic_finite_sq (mul_nonneg (hw.pos hk).le (mean_nonneg (hp _) (hp _))) hz
  have h (hx : F z = 0 ∨ F (turn R z) = 0) : U z = 0 := by
    have hmean : localMean R F z = 0 := by
      rcases hx with hx | hx <;> simp [localMean, logMean, hx]
    rw [hmean, mul_zero, zero_mul] at hq
    exact sq_eq_zero_iff.mp hq
  constructor
  · intro hx
    have hv := (mul_eq_zero.mp hx).resolve_left hc.ne'
    rw [hv, mul_zero] at hq
    unfold rotationPairing
    rw [sq_eq_zero_iff.mp hq, zero_mul]
  · intro hx
    have h0 : ¬(F z = 0 ∨ F (turn R z) = 0) := by
      intro hbad
      apply hx
      simp [actionField, actionDensity, quadratic, h hbad]
    exact ⟨lt_of_le_of_ne (hp _) (Ne.symm (not_or.mp h0).1),
      lt_of_le_of_ne (hp _) (Ne.symm (not_or.mp h0).2)⟩

theorem dissipField_bound (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hD : rotD R w F < ⊤) :
    Integrable (dissipField R w (pairSmoothed δ F)) ∧
    (∫ z, dissipField R w (pairSmoothed δ F) z) ≤
      preservationConstant B * (rotD R w F).toReal := by
  have h := rotation_dissipation hw ha hu hd hf hm hp he R
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := preservationConstant B)) hD
  have hfin := h.trans_lt ht
  have hmf := smoothPair_meas hm δ
  have hg := measurable_diss (hw.measurable.comp measurable_snd) hmf
    (hmf.comp (turn_preserves R).measurable)
  refine ⟨integrable_toReal_of_lintegral_ne_top hg.aemeasurable hfin.ne, ?_⟩
  have hv := ENNReal.toReal_mono ht.ne h
  have hc : 0 ≤ preservationConstant B := by unfold preservationConstant; positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hv
  exact (integral_toReal hg.aemeasurable (ae_lt_top hg hfin.ne)).le.trans hv

theorem smoothed_far_eq (hw : PowerWeight a B w) (ha : 0 < a)
    (hd : 0 < δ) (hr : δ ≤ r) (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) :
    smoothedPairing δ R F (outerFlux r U) =
      rotationPairing R (pairSmoothed δ F) (pairSmoothed δ (outerFlux r U)) := by
  have hi := rotation_outer_integrable hw ha hd hf hm hp hU hfin
  have hj := rotation_outer_integrable hw ha (hd.trans_le hr) hf hm hp hU hfin
  funext x
  simp only [smoothedPairing, rotationPairing, pairSmoothed, Function.uncurry,
    (cut_smoothing hr hd hi hj x.1 x.2).1]

theorem far_pointwise {f u : ℕ → Pair → ℝ} (hw : PowerWeight a B w)
    (hp : ∀ z, 0 ≤ F z) (hm : Measurable F)
    (hU : Measurable U) (ha : rotA R w F U < ⊤)
    (hf : ∀ᵐ z, Tendsto (fun n => f n z) atTop (𝓝 (F z)))
    (hu : ∀ᵐ z, Tendsto (fun n => u n z) atTop (𝓝 (U z))) :
    ∀ᵐ z, farConstant B * actionField R w F U z ≠ 0 →
      Tendsto (fun n => rotationPairing R (f n) (u n) z) atTop (𝓝 (rotationPairing R F U z)) := by
  have hr := (turn_preserves R).quasiMeasurePreserving.ae hf
  filter_upwards [action_support hw hp hm hU ha, hf, hr, hu] with z hz h1 h2 h3
  intro h
  obtain ⟨hx,hy⟩ := hz.2 h
  exact h3.mul ((h2.div h1 hx.ne').log (div_pos hy hx).ne')

end

end Kinetic
end
