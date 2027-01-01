module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortBase
public import Kinetic.GrazeSphere
public import Kinetic.UniqueRate
public import Kinetic.WeightedGaussian
public import Kinetic.MaxwellMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short
open Kinetic.Graze

/-- The power of the angle and the relative speed, with one exponent for slow and one for fast pairs. -/
def tilt (κ₁ κ : ℝ) (q : Vel × Direction) : ℝ :=
  4 * (angle q.1 q.2 * ‖q.1‖) ^ (if ‖q.1‖ ≤ 1 then κ₁ else κ)

theorem tilt_nn (κ₁ κ : ℝ) (q : Vel × Direction) : 0 ≤ tilt κ₁ κ q :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)) _)

theorem tilt_meas (κ₁ κ : ℝ) : Measurable (tilt κ₁ κ) := by
  have h₁ : Measurable (fun q : Vel × Direction => angle q.1 q.2 * ‖q.1‖) := Gas.angle_joint.mul measurable_fst.norm
  exact (h₁.pow (Measurable.ite (measurableSet_le measurable_fst.norm measurable_const) measurable_const measurable_const)).const_mul 4

/-- The angular part of the load. -/
theorem angular_part {b : ℝ → ℝ} (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) {κ e : ℝ} (hκ : 0 ≤ κ) (he : κ ≤ e) (he1 : e ≤ 1)
    {k : Vel} (hk : k ≠ 0) :
    (∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ)) * angle k σ ^ e) ∂sphereLaw) ≤ ENNReal.ofReal 4 * angularMoment b κ := by
  have hre (σ : Direction) : max 0 (b (angle k σ)) * angle k σ ^ e = max 0 (b (angle k σ)) * (max 0 (angle k σ)) ^ e := by
    have ha : 0 ≤ angle k σ := Real.arccos_nonneg _
    rw [max_eq_right ha]
  simp_rw [hre]
  rw [sphere_angle (g := fun θ => max 0 (b θ) * (max 0 θ)^e) ((measurable_const.max hb).mul ((measurable_const.max measurable_id).pow_const e)) ?_ hk]
  · unfold angularMoment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := (Real.sin_pos_of_mem_Ioo hθ).le
    have h₁ : θ^e ≤ 4 * θ^κ := by
      have h₂ : θ^e = θ^κ * θ^(e-κ) := by rw [← Real.rpow_add hθ.1]; congr 1; ring
      have h₃ : θ^(e-κ) ≤ 4 := by
        have h₄ : θ^(e-κ) ≤ 4^(e-κ) := Real.rpow_le_rpow hθ.1.le (by linarith [hθ.2,Real.pi_lt_four]) (by linarith)
        have h₅ : (4:ℝ)^(e-κ) ≤ 4^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at h₅
        exact h₄.trans h₅
      rw [h₂]
      have := mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hθ.1.le κ)
      linarith
    rw [max_eq_right (hp θ hθ),max_eq_right hθ.1.le]
    have h₆ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (hp θ hθ) hs)
    linarith
  · intro θ
    exact mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (le_max_left _ _) _)

/-- The load is bounded in both cases of the proposition. -/
theorem load_tilt (G : Gas) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) {κ₁ κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1)
    (h3 : -3 < G.γ + κ₁) (h4 : G.γ + κ ≤ 0) (ha : angularMoment G.b κ < ⊤) : ∃ W, Load G W (tilt κ₁ κ) := by
  have := Kinetic.Weak.sphere_prob
  have hMA : Admissible G.M := gaussian_weighted (fun b hb => Tail.gauss_int hb) _ _ G.hm G.hθ
  let Z := G.m * (2*Real.pi*G.θ) ^ (-3/2:ℝ)
  have hZ : 0 ≤ Z := by have := G.hm; have := G.hθ; simp only [Z]; positivity
  have hMZ (v : Vel) : G.M v ≤ Z := by
    unfold Gas.M maxwellian
    refine mul_le_of_le_one_right hZ (Real.exp_le_one_iff.mpr ?_)
    have := G.hθ
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  let P := ∫⁻ k in Metric.ball (0:Vel) 1, ENNReal.ofReal (‖k‖^(G.γ+κ₁))
  have hP : P < ⊤ := by
    have := (Unique.power_ball h3).2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun k => Real.rpow_nonneg (norm_nonneg _) _)] at this
    exact this
  let a := ENNReal.ofReal 4 * angularMoment G.b κ
  have haf : a < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
  let w (v : Vel) (q : Vel × Direction) : ℝ := G.rate q * G.M (v + -q.1) * tilt κ₁ κ q
  have hw0 (v q) : 0 ≤ w v q := mul_nonneg (mul_nonneg (G.rate_nn q) (G.M_pos _).le) (tilt_nn _ _ q)
  have hwm (v) : Measurable (w v) :=
    (G.rate_meas.mul (G.M_cont.measurable.comp (measurable_const.add measurable_fst.neg))).mul (tilt_meas _ _)
  have hslice (v : Vel) {k : Vel} (hk : k ≠ 0) : (∫⁻ σ, ENNReal.ofReal (w v (k,σ)) ∂sphereLaw) ≤
      ENNReal.ofReal 4 * a * ((Metric.ball (0:Vel) 1).indicator (fun k => ENNReal.ofReal (Z*‖k‖^(G.γ+κ₁))) k +
        ENNReal.ofReal (G.M (v + -k)) + ENNReal.ofReal Z * (Metric.sphere (0:Vel) 1).indicator (fun _ => 1) k) := by
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    let e := if ‖k‖ ≤ 1 then κ₁ else κ
    have he : κ ≤ e ∧ e ≤ 1 := by
      simp only [e]; split_ifs
      · exact ⟨h1,h2⟩
      · exact ⟨le_rfl,h1.trans h2⟩
    have hw (σ) : w v (k,σ) = 4 * (‖k‖^(G.γ+e) * G.M (v + -k)) * (max 0 (G.b (angle k σ)) * angle k σ ^ e) := by
      simp only [w,Gas.rate,power,tilt]
      have h₁ : (angle k σ * ‖k‖)^e = angle k σ^e * ‖k‖^e := Real.mul_rpow (Real.arccos_nonneg _) hkn.le
      change _ * (4 * (angle k σ * ‖k‖)^e) = _
      rw [h₁,Real.rpow_add hkn]
      ring
    have hM := (G.M_pos (v + -k)).le
    have hc : 0 ≤ 4 * (‖k‖^(G.γ+e) * G.M (v + -k)) := by positivity
    simp_rw [hw,ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h₁ := mul_le_mul_right (angular_part G.hb hp h0 he.1 he.2 hk) (ENNReal.ofReal (4 * (‖k‖^(G.γ+e) * G.M (v + -k))))
    refine h₁.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num),mul_assoc,mul_assoc,mul_comm _ (ENNReal.ofReal 4 * angularMoment G.b κ)]
    refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    rcases lt_trichotomy ‖k‖ 1 with h | h | h
    · have hin : k ∈ Metric.ball (0:Vel) 1 := by simpa using h
      rw [indicator_of_mem hin,show e = κ₁ from if_pos h.le]
      refine le_add_right (le_add_right (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_comm Z]
      exact mul_le_mul_of_nonneg_left (hMZ _) (by positivity)
    · rw [h,Real.one_rpow,one_mul]
      exact le_add_right le_add_self
    · rw [show e = κ from if_neg (not_le.mpr h)]
      refine le_add_right (le_add_left (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_of_le_one_left hM (Real.rpow_le_one_of_one_le_of_nonpos h.le h4)
  let m := ∫⁻ v, ENNReal.ofReal (G.M v)
  have hm : m < ⊤ := by
    have := hMA.2.2.1.2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => (G.M_pos v).le)] at this
  let S := volume (Metric.sphere (0:Vel) 1)
  have hS : S < ⊤ := (isCompact_sphere _ _).measure_lt_top
  let B := ENNReal.ofReal 4 * a * (ENNReal.ofReal Z * P + m + ENNReal.ofReal Z * S)
  have hB : B < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top haf)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP,hm⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS⟩)
  have hk0 : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff]
  have htot (v : Vel) : (∫⁻ q, ENNReal.ofReal (w v q) ∂((volume : Measure Vel).prod sphereLaw)) ≤ B := by
    rw [lintegral_prod _ (hwm v).ennreal_ofReal.aemeasurable]
    refine (lintegral_mono_ae (hk0.mono fun k hk => hslice v hk)).trans ?_
    have m₁ : Measurable ((Metric.ball (0:Vel) 1).indicator (fun k => ENNReal.ofReal (Z*‖k‖^(G.γ+κ₁)))) :=
      ((measurable_norm.pow_const _).const_mul Z).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
    have m₂ : Measurable (fun k : Vel => ENNReal.ofReal (G.M (v + -k))) :=
      (G.M_cont.measurable.comp (measurable_const.add measurable_neg)).ennreal_ofReal
    have m₃ : Measurable (fun k : Vel => ENNReal.ofReal Z * (Metric.sphere (0:Vel) 1).indicator (fun _ => (1:ℝ≥0∞)) k) :=
      (measurable_const.indicator Metric.isClosed_sphere.measurableSet).const_mul _
    refine (le_of_eq (lintegral_const_mul _ ((m₁.add m₂).add m₃))).trans ?_
    refine (mul_le_mul_right (le_of_eq ((lintegral_add_left (m₁.add m₂) _).trans
      (congrArg (· + _) (lintegral_add_left m₁ _)))) _).trans ?_
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet,lintegral_const_mul _ (measurable_const.indicator Metric.isClosed_sphere.measurableSet),
      lintegral_indicator_const Metric.isClosed_sphere.measurableSet,one_mul]
    have e₁ : (∫⁻ k in Metric.ball (0:Vel) 1, ENNReal.ofReal (Z*‖k‖^(G.γ+κ₁))) = ENNReal.ofReal Z * P := by
      simp_rw [ENNReal.ofReal_mul hZ]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have e₂ : (∫⁻ k : Vel, ENNReal.ofReal (G.M (v + -k))) = m := by
      have := lintegral_sub_left_eq_self (μ := (volume : Measure Vel)) (fun w => ENNReal.ofReal (G.M w)) v
      simpa only [sub_eq_add_neg] using this
    rw [e₁,e₂]
  refine ⟨B.toReal,tilt_meas _ _,tilt_nn _ _,fun v => ⟨(hwm v).aestronglyMeasurable,?_⟩,fun v => ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hw0 v))]
    exact (htot v).trans_lt hB
  · change (∫ q, w v q ∂((volume : Measure Vel).prod sphereLaw)) ≤ _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hw0 v)) (hwm v).aestronglyMeasurable]
    exact ENNReal.toReal_mono hB.ne (htot v)

/-- The distances of the translations. -/
theorem one_size (q : Vel × Direction) : ‖one q‖ ≤ angle q.1 q.2 * ‖q.1‖ ∧ ‖two q - -q.1‖ ≤ angle q.1 q.2 * ‖q.1‖ := by
  have h := impact_chord q.1 q.2
  have e₁ : one q = (1/2:ℝ) • (‖q.1‖ • q.2.val - q.1) := by unfold one; module
  have e₂ : two q - -q.1 = -((1/2:ℝ) • (‖q.1‖ • q.2.val - q.1)) := by unfold two; module
  rw [e₁,e₂,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have := norm_nonneg (‖q.1‖ • q.2.val - q.1)
  constructor <;> linarith

end Kinetic.Short
end
