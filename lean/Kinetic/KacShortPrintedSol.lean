module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortPrintedWeak
public import Kinetic.PerturbedEntropy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak Kinetic.Outside
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

variable {G : Gas} {K W T κ κ₁ : ℝ} {ρ : Density}

theorem raise_state (hR : Round K ρ) (hc : Continuous ρ) : Admissible (raise G ρ) ∧
    mass (raise G ρ) + energy (raise G ρ) ≤ Real.exp K * (mass G.M + energy G.M) ∧ EntropyFinite (raise G ρ) := by
  have hM := gas_state G
  have hm := raise_meas (G := G) hc
  have h0 (v) : 0 ≤ raise G ρ v := (mul_pos (G.M_pos _) (Real.exp_pos _)).le
  have hle (v) : raise G ρ v ≤ Real.exp K * G.M v := by
    unfold raise
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hR.bdd v)).2) (G.M_pos v).le
  have i₁ : Integrable (raise G ρ) := (hM.2.2.1.const_mul (Real.exp K)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (h0 v)]; exact hle v)
  have hle₂ (v : Vel) : ‖v‖^2 * raise G ρ v ≤ Real.exp K * (‖v‖^2 * G.M v) := by
    have := mul_le_mul_of_nonneg_left (hle v) (sq_nonneg ‖v‖)
    linarith
  have i₂ : Integrable (fun v => ‖v‖^2 * raise G ρ v) := (hM.2.2.2.const_mul (Real.exp K)).mono'
    ((measurable_norm.pow_const 2).mul hm).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h0 v))]; exact hle₂ v)
  have ha : Admissible (raise G ρ) := ⟨hm,h0,i₁,i₂⟩
  refine ⟨ha,?_,?_⟩
  · have a := integral_mono i₁ (hM.2.2.1.const_mul _) hle
    have b := integral_mono i₂ (hM.2.2.2.const_mul _) hle₂
    rw [integral_const_mul] at a b
    change mass (raise G ρ) ≤ _ * mass G.M at a
    change energy (raise G ρ) ≤ _ * energy G.M at b
    linarith
  · let Z := G.m * (2*Real.pi*G.θ) ^ (-3/2:ℝ)
    have hZ : 0 ≤ Z := by have := G.hm; have := G.hθ; simp only [Z]; positivity
    have hMZ (v : Vel) : G.M v ≤ Z := by
      unfold Gas.M maxwellian
      refine mul_le_of_le_one_right hZ (Real.exp_le_one_iff.mpr ?_)
      have := G.hθ
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have h₁ := theta_integrable (C := Real.exp K * Z) ha fun v => (hle v).trans (mul_le_mul_of_nonneg_left (hMZ v) (Real.exp_pos _).le)
    have h₂ := h₁.add i₁
    refine h₂.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply,thetaDens]
    ring

/-- The production is bounded. -/
theorem raise_production (hR : Round K ρ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) :
    productionB (power G.γ G.b) (raise G ρ) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (6*K)*K*(4*K) * heavy G κ₁ κ z) ∂collisionLaw := by
  unfold productionB
  refine (ENNReal.div_le_of_le_mul ?_ : _ ≤ _)
  rw [mul_comm]
  refine le_trans ?_ (le_mul_of_one_le_left bot_le (by norm_num))
  refine lintegral_mono fun z => ?_
  have hpos₁ : 0 < incoming (raise G ρ) z := mul_pos (mul_pos (G.M_pos _) (Real.exp_pos _)) (mul_pos (G.M_pos _) (Real.exp_pos _))
  have hpos₂ : 0 < outgoing (raise G ρ) z := by rw [raise_outgoing]; exact mul_pos hpos₁ (Real.exp_pos _)
  unfold diss
  split_ifs with a b
  · exact bot_le
  · exact absurd b (not_or.mpr ⟨hpos₁.ne',hpos₂.ne'⟩)
  · refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (incoming (raise G ρ) z / outgoing (raise G ρ) z) = -jump ρ z := by
      rw [raise_outgoing,div_mul_cancel_left₀ hpos₁.ne',Real.log_inv,Real.log_exp]
    rw [hlog]
    have hr := G.rate_nn (z.1.2,z.2)
    have hj := (round_jump hR h0 h1 h2 z).2
    have hf := raise_flow (G := G) hR h0 h1 h2 z
    have hK := hR.nn
    have hh := heavy_nn G κ₁ κ z
    change G.rate (z.1.2,z.2) * (incoming (raise G ρ) z - outgoing (raise G ρ) z) * -jump ρ z ≤ _
    calc G.rate (z.1.2,z.2) * (incoming (raise G ρ) z - outgoing (raise G ρ) z) * -jump ρ z
        = G.rate (z.1.2,z.2) * (outgoing (raise G ρ) z - incoming (raise G ρ) z) * jump ρ z := by ring
      _ ≤ |G.rate (z.1.2,z.2) * (outgoing (raise G ρ) z - incoming (raise G ρ) z) * jump ρ z| := le_abs_self _
      _ = G.rate (z.1.2,z.2) * |outgoing (raise G ρ) z - incoming (raise G ρ) z| * |jump ρ z| := by rw [abs_mul,abs_mul,abs_of_nonneg hr]
      _ ≤ Real.exp (6*K)*K * heavy G κ₁ κ z * (4*K) := mul_le_mul hf hj (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The exponential of a primitive. -/
theorem exp_primitive {φ g : ℝ → ℝ} (hac : AbsolutelyContinuousOnInterval φ 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T ∧ HasDerivAt φ (g t) t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Real.exp (φ t) - Real.exp (φ s) = ∫ τ in Ioc s t, Real.exp (φ τ) * g τ := by
  have hac' : AbsolutelyContinuousOnInterval φ s t := hac.mono (by
    rw [uIcc_of_le hst,uIcc_of_le (hs.trans (hst.trans ht))]; exact Icc_subset_Icc hs ht)
  obtain ⟨B,hB⟩ := hac'.exists_bound
  obtain ⟨L,hL⟩ : ∃ L, LipschitzOnWith L Real.exp (Icc (-B) B) :=
    (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have he : AbsolutelyContinuousOnInterval (Real.exp ∘ φ) s t :=
    hL.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.mp (hB x hx)) hac'
  have h₁ := he.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst] at h₁
  refine h₁.symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hd] with τ hτ
  exact hτ.2.exp.deriv

theorem comp_up {β : Type*} [MeasurableSpace β] {Ψ : ℝ × ComplexVel → β} (h : Measurable Ψ) :
    Measurable fun p : ℝ × Vel => Ψ (p.1,up p.2) := h.comp (measurable_fst.prodMk (up_cont.measurable.comp measurable_snd))

theorem rate_real (G : Gas) {r : ℝ × ComplexVel → ℂ} (hm : Measurable r) :
    Measurable (Function.uncurry fun (τ : ℝ) (v : Vel) => (G.N (fun z => r (τ,z)) (up v)).re) := by
  have h := comp_up (N_joint G hm)
  exact Complex.measurable_re.comp h

/-- The solution of the integrated equation is an H-solution. -/
theorem solved_hsol (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hl : Load G W (tilt κ₁ κ))
    (hT : 0 < T) {r : ℝ × ComplexVel → ℂ} (hm : Measurable r) {ρ : Path} (hc : Continuous (Function.uncurry ρ)) (hR : ∀ t, Round K (ρ t))
    {g : Vel → ℝ → ℝ} (hgm : ∀ x, Measurable (g x)) (hgb : ∀ x τ, |g x τ| ≤ K) {φ₀ : Density}
    (heq : ∀ x, ∀ t ∈ Icc 0 T, ρ t x = φ₀ x + ∫ τ in (0:ℝ)..t, g x τ) (hreal : ∀ t ∈ Icc 0 T, ∀ x, r (t,up x) = (ρ t x : ℂ))
    (hgN : ∀ t ∈ Ioo 0 T, ∀ x, g x t = (G.N (fun z => r (t,z)) (up x)).re) :
    HSolB (power G.γ G.b) (fun t => raise G (ρ t)) T := by
  have hsl (t : ℝ) : Continuous (ρ t) := hc.comp (continuous_const.prodMk continuous_id)
  have hK := (hR 0).nn
  have hum : Measurable (Function.uncurry fun t => raise G (ρ t)) := (G.M_cont.measurable.comp measurable_snd).mul hc.measurable.exp
  have hst (t) := raise_state (G := G) (hR t) (hsl t)
  have hhv := heavy_int hl
  refine ⟨⟨hT,hum,fun t _ => (hst t).1,_,fun t _ => (hst t).2.1⟩,(hst 0).2.2,?_,fun s t hs hst' ht φ hφ => ⟨?_,?_⟩⟩
  · unfold total
    refine (lintegral_mono fun t => raise_production (G := G) (hR t) h0 h1 h2).trans_lt ?_
    rw [lintegral_const]
    refine ENNReal.mul_lt_top ?_ (by simp)
    have := (hhv.const_mul (Real.exp (6*K)*K*(4*K))).2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => mul_nonneg (by positivity) (heavy_nn G κ₁ κ z))] at this
  · have := collision_sigma_finite
    obtain ⟨C,hC⟩ := test_bound hφ
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hJm : Measurable (jump φ) := Transport.jump_meas hφ
    have hJb (z) : |jump φ z| ≤ 4*C := by
      unfold jump pairTest
      have a := abs_le.mp (hC (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))
      have b := abs_le.mp (hC (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))
      have c := abs_le.mp (hC (z.1.1 + (1/2:ℝ) • z.1.2))
      have d := abs_le.mp (hC (z.1.1 - (1/2:ℝ) • z.1.2))
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨m₁,m₂,m₃⟩ := joint_inputs (γ := G.γ) G.hb hum
    have hdom : Integrable (fun p : ℝ × Collision => Real.exp (6*K)*K*(4*C) * heavy G κ₁ κ p.2) ((volume.restrict (Ioc s t)).prod collisionLaw) :=
      (hhv.const_mul _).comp_snd _
    refine hdom.mono' (((m₁.mul (m₂.sub m₃))).mul (hJm.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have := (flow_mul (hR p.1) (hsl p.1) h0 h1 h2 hl hJm hJb).2 p.2
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) this
    change |G.rate (p.2.1.2,p.2.2) * (incoming (raise G (ρ p.1)) p.2 - outgoing (raise G (ρ p.1)) p.2) * jump φ p.2| = _
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_sub_comm (outgoing _ _)]
  · obtain ⟨C,hC⟩ := test_bound hφ
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hφm := test_measurable hφ
    let h (τ : ℝ) (v : Vel) : ℝ := (G.N (fun z => r (τ,z)) (up v)).re
    have hhm : Measurable (Function.uncurry h) := rate_real G hm
    have hpt (v : Vel) : raise G (ρ t) v - raise G (ρ s) v = ∫ τ in Ioo s t, raise G (ρ τ) v * h τ v := by
      have hd := time_deriv hT (hgm v) (hgb v) (heq v)
      have h₁ := exp_primitive hd.1 hd.2 hs hst'.le ht
      unfold raise
      rw [← mul_sub,h₁,← integral_const_mul,integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
      simp only [h]
      rw [hgN τ ⟨hs.trans_lt hτ.1,hτ.2.trans_le ht⟩ v]
      ring
    have hji : Integrable (fun p : ℝ × Vel => φ p.2 * (raise G (ρ p.1) p.2 * h p.1 p.2)) ((volume.restrict (Ioo s t)).prod volume) := by
      have hdom : Integrable (fun p : ℝ × Vel => C*(Real.exp K*K) * G.M p.2) ((volume.restrict (Ioo s t)).prod volume) :=
        ((gas_state G).2.2.1.const_mul _).comp_snd _
      refine hdom.mono' ((hφm.comp measurable_snd).mul (hum.mul hhm)).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp'
      have hτ : p.1 ∈ Ioo 0 T := ⟨hs.trans_lt hp'.1,hp'.2.trans_le ht⟩
      have a : |h p.1 p.2| ≤ K := by simp only [h]; rw [← hgN p.1 hτ p.2]; exact hgb _ _
      have hM := (G.M_pos p.2).le
      have b : |raise G (ρ p.1) p.2| ≤ G.M p.2 * Real.exp K := by
        unfold raise
        rw [abs_mul,abs_of_pos (G.M_pos _),abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp ((hR p.1).bdd p.2)).2) hM
      rw [norm_mul,norm_mul]
      have c := mul_le_mul (hC p.2) (mul_le_mul b a (abs_nonneg _) (by positivity)) (by positivity) hC0
      exact c.trans (le_of_eq (by ring))
    have e₁ : (∫ v, φ v * (raise G (ρ t) v - raise G (ρ s) v)) = ∫ τ in Ioo s t, ∫ v, φ v * (raise G (ρ τ) v * h τ v) := by
      simp_rw [hpt,← integral_const_mul]
      exact (integral_integral_swap hji).symm
    rw [e₁,integral_Ioc_eq_integral_Ioo,← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    have hτ' : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.le.trans ht⟩
    have a := gains_seen (φ := φ) (hR τ) (hsl τ) h0 h1 h2 hl hφm hC (f := fun z => r (τ,z)) (fun x => hreal τ hτ' x)
    have b := gains_pairing (φ := φ) (hR τ) (hsl τ) h0 h1 h2 hl hφm hC
    exact a.symm.trans b

end Kinetic.Short
end
