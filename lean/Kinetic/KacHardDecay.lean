module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardRate
public import Kinetic.KacHardFlow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak Tail

variable {γ : ℝ} {b : ℝ → ℝ}

theorem cap_of (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : TwoSided b) : ∃ A, Cap γ b A := by
  obtain ⟨A,hA,h⟩ := side_top hb
  exact ⟨A,h0,h1,hb.1,by linarith,h⟩

/-- The Maxwellian of a state with mass one. -/
theorem maxwell_of {g : Density} (hg : ProbState g) : ∃ u : Vel, 0 < heat g ∧ associated g = maxwellian 1 u (heat g) ∧
    SameMoments g (maxwellian 1 u (heat g)) ∧ ‖u‖^2 + 3 * heat g = energy g := by
  let u := (mass g)⁻¹ • momentum g
  have hm : 0 < mass g := by rw [hg.2.1]; exact one_pos
  have hθ : 0 < heat g := temperature_pos hg.1 hm
  have he : associated g = maxwellian 1 u (heat g) := by
    change maxwellian (mass g) u (heat g) = _
    rw [hg.2.1]
  obtain ⟨hM,_,_⟩ := maxwell_state u hθ
  obtain ⟨s₁,s₂,s₃⟩ := associated_same hg.1 hm (by rw [he]; exact hM)
  rw [he] at s₁ s₂ s₃
  refine ⟨u,hθ,he,⟨s₁.symm,s₂.symm,s₃.symm⟩,?_⟩
  rw [← s₃,(maxwell_moments u hθ hM).2.2,one_mul]

/-- The temperature is bounded below by the entropy. -/
theorem heat_lower (H : ℝ) : ∃ θ₀ > 0, ∀ g, ProbState g → entropy g ≤ H → θ₀ ≤ heat g := by
  have hp := Real.pi_pos
  refine ⟨Real.exp (-(2*H+3)/3) / (2*Real.pi),by positivity,fun g hg hH => ?_⟩
  obtain ⟨u,hθ,_,hs,_⟩ := maxwell_of hg
  have h₁ := (relative_one hθ hg.1 hg.2.2 hs).2
  rw [maxwell_entropy u hθ,one_mul,Real.log_rpow (by positivity)] at h₁
  have h₂ : -(2*H+3)/3 ≤ Real.log (2*Real.pi*heat g) := by linarith
  rw [div_le_iff₀ (by positivity),mul_comm (heat g)]
  exact (Real.le_log_iff_exp_le (by positivity)).mp h₂

/-- Proposition 13.5. The entropy of a conservative solution with the entropy identity tends to its minimum
exponentially fast. -/
theorem hard_decay_of (hR : RateKept) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hb : TwoSided b) (E H : ℝ) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ g, BoundedData E H g → ∀ f, conservative (power γ b) g f →
      (∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) → ∀ t ≥ 0, entropy (f t) - entropy (associated g) ≤ C * Real.exp (-c*t) := by
  obtain ⟨A,hcap⟩ := cap_of hγ.le hγ₁ hb
  have hhard := two_sided_hard γ b hγ hγ₁ hb
  obtain ⟨θ₀,hθ₀,hheat⟩ := heat_lower H
  obtain ⟨K₁,hK₁,C₁,hC₁,hlarge⟩ := large_values hcap hb (1+E) H
  obtain ⟨K',hK',C₂,hC₂,hthree⟩ := three_regions (N := E) hθ₀ hK₁
  obtain ⟨C₃,hC₃,lam,hlam,hrate⟩ := hR γ b hγ hγ₁ hb E θ₀ hθ₀
  obtain ⟨L,hL,hsize⟩ := maxwell_size (N := E) hθ₀
  let a := 1/C₁
  let c := min lam a / 2
  have ha : 0 < a := by positivity
  have hc : 0 < c := by simp only [c]; have := lt_min hlam ha; linarith
  have hca : 2*c ≤ a := by simp only [c]; linarith [min_le_right lam a]
  have hcl : 2*c ≤ lam := by simp only [c]; linarith [min_le_left lam a]
  let K := C₂*C₃/C₁
  have hK : 0 ≤ K := by positivity
  let C := max 1 (H + L*(1+E) + 3/2 + K/c)
  refine ⟨C,lt_of_lt_of_le one_pos (le_max_left _ _),c,hc,fun g hg f hf hbal t ht => ?_⟩
  obtain ⟨hgP,hgE,hgH⟩ := hg
  obtain ⟨u,hθ,hass,hsg,hnu⟩ := maxwell_of hgP
  have hθl := hheat g hgP hgH
  have hNE : ‖u‖^2 + heat g ≤ E := by linarith
  have hkept := kept_of hcap hgP hf
  have hmom := momentum_fixed hcap hgP hf
  obtain ⟨hd,hfm,hst,_⟩ := hf
  let m := maxwellian 1 u (heat g)
  have hsame (s : ℝ) (hs : 0 ≤ s) : SameMoments (f s) m :=
    ⟨by rw [(hst s hs).2.1,← hsg.1,hgP.2.1],by rw [hmom s hs]; exact hsg.2.1,by rw [hkept.2 s hs]; exact hsg.2.2⟩
  have hfin (s : ℝ) (hs : 0 ≤ s) : EntropyFinite (f s) := (hbal (s+1) (by linarith)).1 s ⟨hs,by linarith⟩
  have he0 : entropy (f 0) = entropy g := integral_congr_ae (hd.mono fun v hv => by simp only [hv])
  have hle (s : ℝ) (hs : 0 ≤ s) : entropy (f s) ≤ H := by
    have h₁ := ((hbal (s+1) (by linarith)).2 0 s le_rfl hs (by linarith)).2
    have h₂ : 0 ≤ (total (productionB (power γ b) ∘ f) 0 s).toReal := ENNReal.toReal_nonneg
    linarith
  let D (s : ℝ) := (productionB (power γ b) (f s)).toReal
  let y (s : ℝ) := entropy (f s) - entropy m
  have hy0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ y s := (relative_one hθ (hst s hs).1 (hfin s hs) (hsame s hs)).2
  -- the production controls the entropy
  have hkey (s : ℝ) (hs : 0 ≤ s) (hDs : productionB (power γ b) (f s) < ⊤) : y s ≤ C₂*C₃*Real.exp (-lam*s) + C₁ * D s := by
    have hadm := (hst s hs).1
    have h₁ := hthree u (heat g) hθl hNE (f s) hadm.1 hadm.2.1
    rw [(relative_one hθ hadm (hfin s hs) (hsame s hs)).1] at h₁
    have h₂ : (∫⁻ v in {v | K' < f s v}, ENNReal.ofReal (f s v * Real.log (f s v))) ≤ ENNReal.ofReal C₁ * productionB (power γ b) (f s) := by
      refine (lintegral_mono_set fun v hv => ?_).trans (hlarge (f s) hadm (hst s hs).2.1 ?_ (hfin s hs) (hle s hs))
      · exact lt_of_le_of_lt hK' hv
      · rw [(hst s hs).2.1,hkept.2 s hs]
        linarith
    obtain ⟨hM,_,_⟩ := maxwell_state u hθ
    have hdi : Integrable fun v => (1+‖v‖^2) * |f s v - m v| := by
      have hq := (moment_int hadm).add (moment_int hM)
      refine hq.mono' (((measurable_norm.pow_const 2).const_add 1).mul (hadm.1.sub hM.1).norm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      have h₃ : |f s v - m v| ≤ f s v + m v := abs_le.mpr ⟨by linarith [hadm.2.1 v,hM.2.1 v],by linarith [hadm.2.1 v,hM.2.1 v]⟩
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      ring
    have h₄ : (∫⁻ v, ENNReal.ofReal ((1+‖v‖^2) * |f s v - m v|)) ≤ ENNReal.ofReal (C₃ * Real.exp (-lam*s)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun v => by positivity)]
      have := hrate g hgP hgE hθl f hkept s hs
      rw [hass] at this
      exact ENNReal.ofReal_le_ofReal this
    have h₅ : ENNReal.ofReal (y s) ≤ ENNReal.ofReal (C₂*C₃*Real.exp (-lam*s) + C₁ * D s) := by
      refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity)) h₂).trans (le_of_eq ?_))
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hC₁.le ENNReal.toReal_nonneg),ENNReal.ofReal_mul hC₁.le,
        ENNReal.ofReal_toReal hDs.ne,← ENNReal.ofReal_mul hC₂.le,mul_assoc C₂]
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (mul_nonneg hC₁.le ENNReal.toReal_nonneg))).mp h₅
  -- the entropy is absolutely continuous
  rcases ht.eq_or_lt with h0|h0
  · rw [← h0,mul_zero,Real.exp_zero,mul_one,hass]
    have h₁ := (hsize u (heat g) hθl hNE).1 u
    have h₂ : Real.log (m u) = Real.log (1 * (2 * Real.pi * heat g) ^ (-3/2 : ℝ)) := by
      simp only [m]
      rw [maxwell_log u one_pos hθ]
      simp
    change |Real.log (m u)| ≤ _ at h₁
    rw [h₂] at h₁
    have h₃ := (abs_le.mp h₁).1
    have h₄ : L * (1+‖u‖^2) ≤ L*(1+E) := mul_le_mul_of_nonneg_left (by linarith) hL
    have h₅ : 0 ≤ K/c := by positivity
    have h₆ := hle 0 le_rfl
    rw [maxwell_entropy u hθ]
    refine le_trans ?_ (le_max_right _ _)
    linarith
  have hB := hbal t h0
  have hDm : Measurable (productionB (power γ b) ∘ f) := productionB_meas hb.1 hfm
  have htot : total (productionB (power γ b) ∘ f) 0 t < ⊤ := (hB.2 0 t le_rfl h0.le le_rfl).1
  have hDi : IntegrableOn D (Ioc 0 t) := integrable_toReal_of_lintegral_ne_top hDm.aemeasurable htot.ne
  have hDI : IntervalIntegrable D volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le).mpr hDi
  let z (s : ℝ) := y 0 - ∫ τ in (0:ℝ)..s, D τ
  have hzy (s : ℝ) (hs : s ∈ Icc 0 t) : z s = y s := by
    have h₁ := (hB.2 0 s le_rfl hs.1 hs.2)
    have h₂ : (total (productionB (power γ b) ∘ f) 0 s).toReal = ∫ τ in (0:ℝ)..s, D τ := by
      rw [intervalIntegral.integral_of_le hs.1]
      exact (integral_toReal hDm.aemeasurable (ae_lt_top hDm h₁.1.ne)).symm
    simp only [z,y]
    rw [← h₂]
    linarith [h₁.2]
  have hzac : AbsolutelyContinuousOnInterval z 0 t := by
    have h₁ : ContDiffOn ℝ 1 (fun _ : ℝ => y 0) (uIcc 0 t) := contDiffOn_const
    exact h₁.absolutelyContinuousOnInterval.sub (hDI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hdz : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv z s ≤ K * Real.exp (-(2*c)*s) - a * z s := by
    have hfinD : ∀ᵐ s ∂volume.restrict (Icc 0 t), productionB (power γ b) (f s) < ⊤ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
      exact ae_lt_top hDm htot.ne
    filter_upwards [hfinD,ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hDI.ae_hasDerivAt_integral] with s h₁ h₂ h₃
    have h₄ : deriv z s = -D s := ((h₃ (by rwa [uIcc_of_le h0.le]) 0 left_mem_uIcc).const_sub (y 0)).deriv
    have h₅ := hkey s h₂.1 h₁
    have h₆ : Real.exp (-lam*s) ≤ Real.exp (-(2*c)*s) := Real.exp_le_exp.mpr (by nlinarith [h₂.1])
    have h₇ : C₁ * D s ≥ y s - C₂*C₃*Real.exp (-(2*c)*s) := by
      have := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ C₂*C₃)
      linarith
    rw [h₄,hzy s h₂]
    have h₈ : a * (C₁ * D s) = D s := by simp only [a]; field_simp
    have h₉ : a * (C₂*C₃*Real.exp (-(2*c)*s)) = K * Real.exp (-(2*c)*s) := by simp only [a,K]; field_simp
    have := mul_le_mul_of_nonneg_left h₇ ha.le
    rw [mul_sub,h₈,h₉] at this
    linarith
  have hres := damped_entropy h0.le hc hca hK hzac (fun s hs => by rw [hzy s hs]; exact hy0 s hs.1) hdz
  rw [hzy t ⟨h0.le,le_rfl⟩,hzy 0 ⟨le_rfl,h0.le⟩] at hres
  rw [hass]
  refine hres.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine le_trans ?_ (le_max_right _ _)
  have h₁ := (hsize u (heat g) hθl hNE).1 u
  have h₂ : Real.log (m u) = Real.log (1 * (2 * Real.pi * heat g) ^ (-3/2 : ℝ)) := by
    simp only [m]
    rw [maxwell_log u one_pos hθ]
    simp
  change |Real.log (m u)| ≤ _ at h₁
  rw [h₂] at h₁
  have h₃ := (abs_le.mp h₁).1
  have h₄ : L * (1+‖u‖^2) ≤ L*(1+E) := mul_le_mul_of_nonneg_left (by linarith) hL
  have h₆ := hle 0 le_rfl
  simp only [y]
  rw [show entropy m = _ from maxwell_entropy u hθ]
  linarith

/-- Proposition 13.5 with the published entropy identity. -/
theorem hard_decay (hE : EntropyKept) (hR : RateKept) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hb : TwoSided b) (E H : ℝ) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ g, BoundedData E H g → ∀ f, conservative (power γ b) g f →
      ∀ t ≥ 0, entropy (f t) - entropy (associated g) ≤ C * Real.exp (-c*t) := by
  obtain ⟨A,hcap⟩ := cap_of hγ.le hγ₁ hb
  obtain ⟨C,hC,c,hc,h⟩ := hard_decay_of hR hγ hγ₁ hb E H
  exact ⟨C,hC,c,hc,fun g hg f hf => h g hg f hf (hE γ b (two_sided_hard γ b hγ hγ₁ hb) g hg.1 f (kept_of hcap hg.1 hf))⟩

end Kinetic.Kac.Hard
end
