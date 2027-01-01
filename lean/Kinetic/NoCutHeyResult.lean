module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutHeyScale
public import Kinetic.KacCasesXu
public import Kinetic.Temperature

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {γ : ℝ} {b : ℝ → ℝ}

/-- The angular function has a finite first moment. -/
theorem hey_first (h : Steep γ b) {ν c : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hc : 0 < c)
    (hl : Tendsto (fun θ : ℝ => b θ * θ ^ (2+ν)) (𝓝[>] 0) (𝓝 c)) :
    (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (b θ * θ * Real.sin θ)) < ⊤ := by
  obtain ⟨κ,hκ0,-,hκ⟩ := h.weak
  have hp := h.ang.2.1
  have hπ := Real.pi_pos
  obtain ⟨δ,hδ,hsmall⟩ : ∃ δ > (0:ℝ), ∀ θ ∈ Ioo 0 δ, b θ * θ ^ (2+ν) ≤ 2*c := by
    have := hl.eventually (ge_mem_nhds (show c < 2*c by linarith))
    obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp this
    exact ⟨δ,hδ,hs⟩
  let K := 2*Real.pi/δ^κ
  have hK : 0 ≤ K := by positivity
  have hpt (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : ENNReal.ofReal (b θ * θ * Real.sin θ) ≤
      ENNReal.ofReal (2*c*θ^(-ν)) + ENNReal.ofReal K * ENNReal.ofReal (b θ * θ^κ * Real.sin θ / 2) := by
    have hb := hp θ hθ
    have hs := (Real.sin_pos_of_mem_Ioo hθ).le
    rcases lt_or_ge θ δ with hd | hd
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have h₁ := hsmall θ ⟨hθ.1,hd⟩
      have e : θ^(2+ν) * θ^(-ν) = θ*θ := by rw [← Real.rpow_add hθ.1]; norm_num; ring
      have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hθ.1.le (-ν))
      rw [mul_assoc,e] at h₂
      have h₃ := mul_le_mul_of_nonneg_left (Real.sin_le hθ.1.le) (mul_nonneg hb hθ.1.le)
      linarith
    · refine le_add_left ?_
      rw [← ENNReal.ofReal_mul hK]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδκ : 0 < δ^κ := Real.rpow_pos_of_pos hδ _
      have h₁ : θ ≤ Real.pi/δ^κ * θ^κ := by
        have h₂ : δ^κ ≤ θ^κ := Real.rpow_le_rpow hδ.le hd hκ0
        rw [div_mul_eq_mul_div,le_div_iff₀ hδκ]
        exact mul_le_mul hθ.2.le h₂ hδκ.le hπ.le
      have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hb) hs
      refine h₃.trans (le_of_eq ?_)
      simp only [K]; ring
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans_lt ?_
  have hm : Measurable (fun θ : ℝ => ENNReal.ofReal (2*c*θ^(-ν))) := ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.mpr ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hκ⟩
  have hi : IntegrableOn (fun θ : ℝ => 2*c*θ^(-ν)) (Ioo 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ.le).mp ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
  have := hi.2
  rwa [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by
    have := Real.rpow_nonneg hθ.1.le (-ν); positivity)] at this

theorem hey_mildly (h : Steep γ b) {ν c : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hc : 0 < c)
    (hl : Tendsto (fun θ : ℝ => b θ * θ ^ (2+ν)) (𝓝[>] 0) (𝓝 c)) : Mildly fun θ => max 0 (b θ) := by
  refine ⟨measurable_const.max h.ang.1,fun θ => le_max_left _ _,?_⟩
  refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_).trans_lt (hey_first h h0 h1 hc hl)
  rw [max_eq_right (h.ang.2.1 θ hθ),abs_of_pos hθ.1]
  have := mul_nonneg (mul_nonneg (h.ang.2.1 θ hθ) hθ.1.le) (Real.sin_pos_of_mem_Ioo hθ).le
  linarith

theorem hey_kernel (h : Steep γ b) {ν c : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hc : 0 < c)
    (hx : ConvexOn ℝ (Ioo (-1:ℝ) 1) (fun x => b (Real.arccos x) * Real.sin (Real.arccos x)))
    (hl : Tendsto (fun θ : ℝ => b θ * θ ^ (2+ν)) (𝓝[>] 0) (𝓝 c)) : HardKernel γ ν (tuned b c) := by
  refine ⟨h.lo,h.hi,h0,h1,(h.ang.1.mul Real.measurable_sin).div_const _,fun θ hθ => ?_,?_,?_,?_⟩
  · exact div_nonneg (mul_nonneg (h.ang.2.1 θ hθ) (Real.sin_pos_of_mem_Ioo hθ).le) hc.le
  · have := hx.smul (inv_nonneg.mpr hc.le)
    refine this.congr fun x _ => ?_
    simp only [tuned,smul_eq_mul]
    ring
  · have h₁ : Tendsto (fun θ : ℝ => Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
      simp only [zero_add,Real.sin_zero,sub_zero,Real.cos_zero,smul_eq_mul] at this
      refine this.congr fun θ => ?_
      rw [div_eq_inv_mul]
    have h₂ := (hl.mul h₁).div_const c
    rw [mul_one,div_self hc.ne'] at h₂
    refine h₂.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have e : θ^(2+ν) = θ * θ^(1+ν) := by
      rw [show 2+ν = 1+(1+ν) by ring,Real.rpow_add hθ,Real.rpow_one]
    rw [e]
    unfold tuned
    field_simp
  · have hpt (θ : ℝ) : ENNReal.ofReal (θ * tuned b c θ) = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (b θ * θ * Real.sin θ) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 1
      unfold tuned
      field_simp
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hey_first h h0 h1 hc hl)

/-! ### The law in the new velocities -/

theorem law_first {u : Density} (ha : Admissible u) (h1 : mass u = 1) : Integrable (fun v : Vel => v) (densityLaw u) := by
  have := Kac.densityLaw_prob ha h1
  refine ((integrable_const (1:ℝ)).add (law_square ha).1).mono' aestronglyMeasurable_id (ae_of_all _ fun v => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖v‖ - 1),norm_nonneg v]

theorem unit_state {u : Density} (ha : Admissible u) (h1 : mass u = 1) {m : Vel} {s : ℝ} (hs : 0 < s) (hm : momentum u = m)
    (hE : s^2 = energy u - ‖m‖^2) : UnitState (normLaw m s u) := by
  have := Kac.densityLaw_prob ha h1
  obtain ⟨i₂,e₂,e₁⟩ := law_square ha
  have i₁ := law_first ha h1
  have hemb := norming_emb m hs.ne'
  have hpt (v : Vel) : ‖norming m s v‖^2 = (s^2)⁻¹ * (‖v‖^2 - 2 * inner ℝ m v + ‖m‖^2) := by
    unfold norming
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hs.le,mul_pow,inv_pow,norm_sub_sq_real,real_inner_comm]
  have i₃ : Integrable (fun v : Vel => inner ℝ m v) (densityLaw u) := (innerSL ℝ m).integrable_comp i₁
  have i₄ : Integrable (fun v : Vel => ‖v‖^2 - 2 * inner ℝ m v) (densityLaw u) := i₂.sub (i₃.const_mul 2)
  have i₅ : Integrable (fun v : Vel => ‖v‖^2 - 2 * inner ℝ m v + ‖m‖^2) (densityLaw u) := i₄.add (integrable_const _)
  refine ⟨inferInstanceAs (IsProbabilityMeasure ((densityLaw u).map (norming m s))),?_,?_,?_⟩
  · refine hemb.integrable_map_iff.mpr ((i₅.const_mul (s^2)⁻¹).congr (ae_of_all _ fun v => ?_))
    exact (hpt v).symm
  · unfold normLaw
    rw [hemb.integral_map]
    unfold norming
    rw [integral_smul,integral_sub i₁ (integrable_const _),e₁,hm]
    simp
  · rw [normLaw_integral hs]
    simp_rw [hpt]
    rw [integral_const_mul,integral_add i₄ (integrable_const _),integral_sub i₂ (i₃.const_mul 2),integral_const_mul,e₂]
    have e₃ : (∫ v, inner ℝ m v ∂densityLaw u) = ‖m‖^2 := by
      have := (innerSL ℝ m).integral_comp_comm i₁
      simp only [innerSL_apply_apply] at this
      rw [this,e₁,hm,real_inner_self_eq_norm_sq]
    rw [e₃]
    have hs2 : s^2 ≠ 0 := by positivity
    simp only [integral_const,probReal_univ,one_smul]
    rw [hE] at hs2 ⊢
    field_simp
    ring

/-- The moments in the new velocities. -/
theorem norm_moment {u : Density} (ha : Admissible u) (h1 : mass u = 1) {m : Vel} {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (hi : HighMoment q u) :
    Integrable (fun v => ‖v‖ ^ q) (normLaw m s u) := by
  have := Kac.densityLaw_prob ha h1
  refine (norming_emb m hs.ne').integrable_map_iff.mpr ?_
  have i : Integrable (fun v : Vel => ‖v‖^q) (densityLaw u) := by
    unfold densityLaw
    rw [integrable_withDensity_iff_integrable_smul' ha.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine Integrable.congr hi (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (ha.2.1 v),smul_eq_mul]
    ring
  have hdom := (i.add (integrable_const (‖m‖^q))).const_mul (s⁻¹^q * 2^q)
  refine hdom.mono' (((norming_cont m s).norm.measurable.pow_const q)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hv := norm_nonneg v
  have hm := norm_nonneg m
  simp only [Function.comp_apply,Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  unfold norming
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hs.le,Real.mul_rpow (by positivity) (norm_nonneg _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ : ‖v-m‖ ≤ 2 * max ‖v‖ ‖m‖ := (norm_sub_le _ _).trans (by linarith [le_max_left ‖v‖ ‖m‖,le_max_right ‖v‖ ‖m‖])
  refine (Real.rpow_le_rpow (norm_nonneg _) h₁ hq).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hv)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a₁ := Real.rpow_nonneg hv q
  have a₂ := Real.rpow_nonneg hm q
  rcases max_cases ‖v‖ ‖m‖ with ⟨h,-⟩ | ⟨h,-⟩ <;> rw [h] <;> linarith

/-! ### The bridge -/

/-- The solutions of Theorem 1.9 are solutions in the sense of the source. -/
theorem hey_bridge (h : Steep γ b) {c : ℝ} (hc : 0 < c) (hq : Mildly fun θ => max 0 (b θ)) {f₀ : Density} {f : Path}
    (hf : conservativeWeak (power γ b) f₀ f) {s : ℝ} (hs : 0 < s) (hE : s^2 = energy f₀ - ‖momentum f₀‖^2) :
    HardSolution γ (tuned b c) fun t => normLaw (momentum f₀) s (f (pace γ c s * t)) := by
  set m := momentum f₀
  set τ := pace γ c s
  have hτ : 0 < τ := pace_pos hc hs
  have hst := hf.2.2.1
  have hst' (t : ℝ) (ht : t ≥ 0) := hst (τ*t) (mul_nonneg hτ.le ht)
  have hunit (t : ℝ) (ht : t ≥ 0) : UnitState (normLaw m s (f (τ*t))) := by
    obtain ⟨a,a₁,a₂,a₃⟩ := hst' t ht
    exact unit_state a a₁ hs a₂ (by rw [a₃]; exact hE)
  refine ⟨⟨fun t ht => (hunit t ht).1,fun A hA => ?_⟩,hunit,?_⟩
  · have hA' : MeasurableSet (norming m s ⁻¹' A) := (norming_cont m s).measurable hA
    have e (t : ℝ) : normLaw m s (f (τ*t)) A = ∫⁻ v in norming m s ⁻¹' A, ENNReal.ofReal (f (τ*t) v) := by
      unfold normLaw densityLaw
      rw [(norming_emb m hs.ne').map_apply,withDensity_apply _ hA']
    simp_rw [e]
    have hm : Measurable (fun p : ℝ × Vel => f (τ*p.1) p.2) := hf.2.1.comp ((measurable_fst.const_mul τ).prodMk measurable_snd)
    exact hm.ennreal_ofReal.lintegral_prod_right'
  rintro φ ⟨L,hL⟩ hφc t ht
  let Φ (v : Vel) : ℝ := φ (norming m s v)
  have hnL : LipschitzWith (Real.toNNReal s⁻¹) (norming m s) := LipschitzWith.of_dist_le_mul fun v w => by
    rw [dist_eq_norm,norming_sub,norm_smul,norm_inv,Real.norm_of_nonneg hs.le,Real.coe_toNNReal _ (by positivity),dist_eq_norm]
  have hΦL := hL.comp hnL
  have hΦc : HasCompactSupport Φ := hφc.comp_homeomorph (normingHome m hs.ne')
  have heq := hey_equation h.lo h.hi hq hf (φ := Φ) hΦL hΦc (mul_nonneg hτ.le ht)
  have hval (r : ℝ) (hr : 0 ≤ r) : (∫ v, φ v ∂normLaw m s (f r)) = ∫ v, Φ v * f r v := by
    rw [normLaw_integral hs,Kac.densityLaw_integral (hst r hr).1.1 (hst r hr).1.2.1]
  have htime : (∫ r in Ioc 0 (τ*t), push γ b Φ (f r) / 2) = ∫ r in Ioc 0 t, τ * (push γ b Φ (f (τ*r)) / 2) := by
    rw [← intervalIntegral.integral_of_le (mul_nonneg hτ.le ht),← intervalIntegral.integral_of_le ht,intervalIntegral.integral_const_mul]
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := t) (f := fun r => push γ b Φ (f r) / 2) τ
    rw [mul_zero] at this
    exact this.symm
  have hquad : (∫ r in Ioc 0 t, τ * (push γ b Φ (f (τ*r)) / 2)) =
      ∫ r in Ioc 0 t, ∫ v, ∫ w, quadMean γ (tuned b c) φ v w ∂normLaw m s (f (τ*r)) ∂normLaw m s (f (τ*r)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    refine (quad_push h.lo h.hi h.ang.2.1 hq hc hs (hst' r hr.1.le).1 hL.continuous.measurable (L := ((L * Real.toNNReal s⁻¹ : ℝ≥0) : ℝ))
      (NNReal.coe_nonneg _) fun v w => ?_).symm
    have := hΦL.dist_le_mul v w
    rwa [Real.dist_eq,dist_eq_norm] at this
  beta_reduce
  rw [mul_zero,hval _ (mul_nonneg hτ.le ht),hval 0 le_rfl,← hquad,← htime,← heq]
  ring

/-- Theorem 1.9(c) for positive `γ`, from the uniqueness theorem of Heydecker. -/
theorem unique_heydecker (hey : HeydeckerUniqueness) (h : Steep γ b) (_hg : 0 < γ) (hk : HeydeckerKernel b) :
    ∃ q ≥ (2:ℝ), ∀ f₀, ProbState f₀ → HighMoment q f₀ → UniqueThrough (noncutoff γ b f₀) ⊤ := by
  obtain ⟨hx,ν,h0,h1,c,hc,hl⟩ := hk
  obtain ⟨p₀,hp₀⟩ := hey γ ν (tuned b c) (hey_kernel h h0 h1 hc hx hl)
  have hq := hey_mildly h h0 h1 hc hl
  refine ⟨max 2 (p₀+3),le_max_left _ _,fun f₀ hf₀ hmom f hf g hg t ht => ?_⟩
  have hsq : 0 < energy f₀ - ‖momentum f₀‖^2 := by
    have := temperature_pos hf₀.1 (by rw [hf₀.2.1]; exact one_pos)
    rw [hf₀.2.1,div_one,inv_one,one_smul] at this
    linarith
  let s := Real.sqrt (energy f₀ - ‖momentum f₀‖^2)
  have hs : 0 < s := Real.sqrt_pos.mpr hsq
  have hE : s^2 = energy f₀ - ‖momentum f₀‖^2 := Real.sq_sqrt hsq.le
  have hτ := pace_pos (γ := γ) hc hs
  have bf := hey_bridge h hc hq hf.1 hs hE
  have bg := hey_bridge h hc hq hg.1 hs hE
  have hlaw {k : Path} (hk : fromData f₀ k) : densityLaw (k 0) = densityLaw f₀ :=
    withDensity_congr_ae (hk.mono fun v hv => by simp only [hv])
  have hstart {k : Path} (hk : fromData f₀ k) : normLaw (momentum f₀) s (k (pace γ c s * 0)) = normLaw (momentum f₀) s f₀ := by
    rw [mul_zero]; unfold normLaw; rw [hlaw hk]
  have hkey := hp₀ (max 2 (p₀+3)) (lt_of_lt_of_le (by linarith) (le_max_right _ _)) _ _ bf bg
    ((hstart hf.1.1).trans (hstart hg.1.1).symm)
    (by rw [hstart hf.1.1]; exact norm_moment hf₀.1 hf₀.2.1 hs (le_trans (by norm_num) (le_max_left _ _)) hmom)
    (t/pace γ c s) (div_nonneg ht.1 hτ.le)
  rw [mul_div_cancel₀ _ hτ.ne'] at hkey
  have hback (k : Density) : (normLaw (momentum f₀) s k).map (normingHome (momentum f₀) hs.ne').symm = densityLaw k := by
    unfold normLaw
    rw [Measure.map_map (normingHome (momentum f₀) hs.ne').symm.continuous.measurable (norming_cont _ _).measurable]
    have e : (normingHome (momentum f₀) hs.ne').symm ∘ norming (momentum f₀) s = id :=
      funext fun v => (normingHome (momentum f₀) hs.ne').symm_apply_apply v
    rw [e,Measure.map_id]
  have hlaws : densityLaw (f t) = densityLaw (g t) := by rw [← hback (f t),hkey,hback (g t)]
  have af := (hf.1.2.2.1 t ht.1).1
  have ag := (hg.1.2.2.1 t ht.1).1
  have := (withDensity_eq_iff_of_sigmaFinite af.1.ennreal_ofReal.aemeasurable ag.1.ennreal_ofReal.aemeasurable).mp hlaws
  filter_upwards [this] with v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (af.2.1 v) (ag.2.1 v)).mp hv

end Kinetic.NoCut
end
