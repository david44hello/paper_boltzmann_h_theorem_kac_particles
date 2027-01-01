module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCurveKept
public import Kinetic.KacSuperTests
public import Kinetic.KacLawCut
public import Kinetic.KacTract

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kac Kac.Hard

variable {γ κ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {X : ℝ → Cloud}

/-- The right side for one test function, for all states of the mass one. -/
theorem curve_pairing (h : Steep γ b) (hκ : Soft b κ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L : ℝ≥0∞, 1 ≤ L ∧ L < ⊤ ∧ ∀ φ : Density, Measurable φ → (∀ z, |jump φ z| ≤ gap A z) →
      ∀ u, Admissible u → mass u = 1 →
        ENNReal.ofReal |pairingB γ b φ u| ≤ L * (productionB (power γ b) u + NoCut.mom (γ+κ) u) := by
  obtain ⟨L,h₁,h₂,h₃⟩ := curve_brisk h.ang hκ.lo hκ.hi.le hκ.fin h.lo A
  refine ⟨L,h₁,h₂,fun φ hφ hj u hu hm => ?_⟩
  by_cases hfin : L * (productionB (power γ b) u + NoCut.mom (γ+κ) u) = ⊤
  · rw [hfin]
    exact le_top
  · exact (curve_flux_int h.ang.1 (lt_top_iff_ne_top.mpr hfin) hu (h₃ u hu hm) hA hφ hj).2.1

/-- The right side is a measurable function of the cloud. -/
theorem curve_pairing_meas (γ : ℝ) (hb : Measurable b) {φ : Density} (hφ : Measurable φ) :
    Measurable fun μ : Cloud => pairingB γ b φ (Kac.dens μ) := by
  let := collision_sigma_finite
  have hin : Measurable fun p : Cloud × Collision => incoming (Kac.dens p.1) p.2 := by
    have h₁ : Measurable fun p : Cloud × Collision => Kac.dens p.1 (p.2.1.1 + (1/2:ℝ) • p.2.1.2) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun p : Cloud × Collision => Kac.dens p.1 (p.2.1.1 - (1/2:ℝ) • p.2.1.2) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  have hout : Measurable fun p : Cloud × Collision => outgoing (Kac.dens p.1) p.2 := by
    have h₁ : Measurable fun p : Cloud × Collision =>
        Kac.dens p.1 (p.2.1.1 + (1/2:ℝ) • (‖p.2.1.2‖ • p.2.2.val)) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun p : Cloud × Collision =>
        Kac.dens p.1 (p.2.1.1 - (1/2:ℝ) • (‖p.2.1.2‖ • p.2.2.val)) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  have hr : Measurable fun p : Cloud × Collision => rateAt (power γ b) p.2 := (rate_meas hb).comp measurable_snd
  have hm : Measurable fun p : Cloud × Collision => fluxDensity γ b φ (Kac.dens p.1) p.2 :=
    (hr.mul (hin.sub hout)).mul ((jump_measurable hφ).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := collisionLaw)).measurable.div_const 4

/-- The equation for a rich family gives the equation for every test. -/
theorem curve_tests (h : Steep γ b) (hκ : Soft b κ) {χ : ℕ → Density} (hχ : Rich χ) (hX : Measurable X) {E : ℝ}
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (X t : Measure Vel) ≪ volume)
    (hD : (∫⁻ t in Ioi (0:ℝ), productionB (power γ b) (Kac.dens (X t))) < ⊤)
    (hm : ∀ T > 0, (∫⁻ t in Ioc 0 T, gauge (γ+κ) (X t)) < ⊤)
    (hw : ∀ l s t, 0 ≤ s → s ≤ t → IntegrableOn (fun τ => pairingB γ b (χ l) (Kac.dens (X τ))) (Ioc s t) ∧
      Kac.avg (χ l) (X t) - Kac.avg (χ l) (X s) = ∫ τ in Ioc s t, pairingB γ b (χ l) (Kac.dens (X τ))) :
    ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t →
      Kac.avg φ (X t) - Kac.avg φ (X s) = ∫ τ in Ioc s t, pairingB γ b φ (Kac.dens (X τ)) := by
  intro φ hφ s t hs hst
  obtain ⟨q,B,h₁,h₂,h₃,h₄⟩ := hχ.dense φ hφ
  let A := max B (4*B)
  have hA : 0 ≤ A := h₂.nn.trans (le_max_left _ _)
  have hj (k) := jump_gap (h₁ k) (h₃ k)
  obtain ⟨L,_,hL,hall⟩ := curve_pairing (A := A) h hκ hA
  obtain ⟨L',_,hL',hall'⟩ := curve_brisk h.ang hκ.lo hκ.hi.le hκ.fin h.lo A
  have hsub : Ioc s t ⊆ Ioi (0:ℝ) := fun τ hτ => hs.trans_lt hτ.1
  have hDm : Measurable fun τ => productionB (power γ b) (Kac.dens (X τ)) := (production_cloud γ h.ang.1).comp hX
  have hgm : Measurable fun τ => gauge (γ+κ) (X τ) := (curve_gauge_meas _).comp hX
  let G (τ : ℝ) := L * (productionB (power γ b) (Kac.dens (X τ)) + gauge (γ+κ) (X τ))
  have hGm : Measurable G := (hDm.add hgm).const_mul _
  have hGf : (∫⁻ τ in Ioc s t, G τ) < ⊤ := by
    change (∫⁻ τ in Ioc s t, L * (productionB (power γ b) (Kac.dens (X τ)) + gauge (γ+κ) (X τ))) < ⊤
    rw [lintegral_const_mul' _ _ hL.ne,lintegral_add_left hDm]
    exact ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr ⟨(lintegral_mono_set hsub).trans_lt hD,
      (lintegral_mono_set (Ioc_subset_Ioc hs le_rfl)).trans_lt (hm t (hs.trans_lt hst))⟩)
  have hGi : IntegrableOn (fun τ => (G τ).toReal) (Ioc s t) := integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGf.ne
  have hgood : ∀ᵐ τ ∂volume.restrict (Ioc s t), Admissible (Kac.dens (X τ)) ∧ mass (Kac.dens (X τ)) = 1 ∧
      productionB (power γ b) (Kac.dens (X τ)) < ⊤ ∧ gauge (γ+κ) (X τ) < ⊤ ∧ (X τ : Measure Vel) ≪ volume := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hac,
      ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top hDm hD.ne),
      ae_lt_top hgm ((lintegral_mono_set (Ioc_subset_Ioc hs le_rfl)).trans_lt (hm t (hs.trans_lt hst))).ne,
      ae_restrict_mem measurableSet_Ioc] with τ a₁ a₂ a₃ hτ
    obtain ⟨b₁,b₂,_⟩ := dens_state a₁ ((hE τ (hs.trans hτ.1.le)).trans_lt ENNReal.ofReal_lt_top)
    exact ⟨b₁,b₂,a₂,a₃,a₁⟩
  have hi (k) := (hw (q k) s t hs hst.le).1
  have hR := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc s t))
    (F := fun k τ => pairingB γ b (χ (q k)) (Kac.dens (X τ))) (f := fun τ => pairingB γ b φ (Kac.dens (X τ))) (fun τ => (G τ).toReal)
    (fun k => (hi k).aestronglyMeasurable) hGi (fun k => by
      filter_upwards [hgood] with τ a
      have a₁ := hall (χ (q k)) (test_measurable (hχ.test _)) (hj k) _ a.1 a.2.1
      rw [← curve_gauge_mom a.2.2.2.2] at a₁
      have a₂ : G τ < ⊤ := ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr ⟨a.2.2.1,a.2.2.2.1⟩)
      exact (ENNReal.ofReal_le_iff_le_toReal a₂.ne).mp a₁) (by
      filter_upwards [hgood] with τ a
      refine curve_pairing_conv h.ang.1 a.1 hA ((hall' _ a.1 a.2.1).trans_lt ?_) (fun k => test_measurable (hχ.test _)) hj h₄
      rw [← curve_gauge_mom a.2.2.2.2]
      exact ENNReal.mul_lt_top hL' (ENNReal.add_lt_top.mpr ⟨a.2.2.1,a.2.2.2.1⟩))
  have hT (r : ℝ) : Tendsto (fun k => Kac.avg (χ (q k)) (X r)) atTop (𝓝 (Kac.avg φ (X r))) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => (test_measurable (hχ.test (q k))).aestronglyMeasurable) (integrable_const B)
      (fun k => ae_of_all _ (h₃ k)) (ae_of_all _ h₄)
  refine tendsto_nhds_unique ((hT t).sub (hT s)) (hR.congr fun k => ?_)
  exact ((hw (q k) s t hs hst.le).2).symm

/-- A density with a finite relative entropy has a finite entropy. -/
theorem curve_finite {u : Vel} {θ : ℝ} (hθ : 0 < θ) {g : Density} (hg : Admissible g) (h1 : mass g = 1)
    (h : (∫⁻ v, relativePoint (g v) (maxwellian 1 u θ v)) < ⊤) : EntropyFinite g := by
  obtain ⟨hM,_,hp⟩ := maxwell_state u hθ
  obtain ⟨h₁,_⟩ := Kac.log_mean (u := u) hθ hg h1
  let F (v : Vel) := maxwellian 1 u θ v * InformationTheory.klFun (g v / maxwellian 1 u θ v)
  have hF0 (v) : 0 ≤ F v := mul_nonneg (hp v).le (InformationTheory.klFun_nonneg (div_nonneg (hg.2.1 v) (hp v).le))
  have hFm : Measurable F := hM.1.mul (InformationTheory.measurable_klFun.comp (hg.1.div hM.1))
  have hFi : Integrable F := by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)]
    refine lt_of_eq_of_lt (lintegral_congr fun v => ?_) h
    rw [relativePoint,if_neg (hp v).ne']
  have e (v) : F v + g v * Real.log (maxwellian 1 u θ v) + g v - maxwellian 1 u θ v = g v * Real.log (g v) := by
    have hm := (hp v).ne'
    simp only [F,InformationTheory.klFun]
    by_cases h0 : g v = 0
    · simp [h0]
    · rw [Real.log_div h0 hm]
      field_simp
      ring
  exact (((hFi.add h₁).add hg.2.2.1).sub hM.2.2.1).congr (ae_of_all _ e)

/-- The relative entropy of the density is a measurable function of the cloud. -/
theorem curve_relative_meas (g : Density) (hg : Measurable g) : Measurable fun μ : Cloud => ∫⁻ v, relativePoint (Kac.dens μ v) (g v) := by
  have h : Measurable fun p : ℝ × ℝ => relativePoint p.1 p.2 := by
    unfold relativePoint
    refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) ?_ ?_
    · exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const measurable_const
    · exact (measurable_snd.mul (InformationTheory.measurable_klFun.comp (measurable_fst.div measurable_snd))).ennreal_ofReal
  exact (h.comp (dens_meas.prodMk (hg.comp measurable_snd))).lintegral_prod_right'

/-! ### The bounds in the mean -/

/-- A power with an exponent above minus one, as a bound in the time. -/
def curveLoad (K : ℝ≥0∞) (β t : ℝ) : ℝ≥0∞ := K * (1 + ENNReal.ofReal (t ^ (-β)))

theorem curveLoad_meas (K : ℝ≥0∞) (β : ℝ) : Measurable (curveLoad K β) := by
  unfold curveLoad
  fun_prop

theorem curve_power {β : ℝ} (hβ : β < 1) (T : ℝ) : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-β))) < ⊤ := by
  rcases le_total T 0 with h|h
  · rw [Ioc_eq_empty (not_lt.mpr h)]
    simp
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 T) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have := hi.lintegral_lt_top
    exact this

theorem curveLoad_part {K : ℝ≥0∞} (hK : K < ⊤) {β : ℝ} (hβ : β < 1) (T : ℝ) : (∫⁻ t in Ioc 0 T, curveLoad K β t) < ⊤ := by
  unfold curveLoad
  rw [lintegral_const_mul' _ _ hK.ne,lintegral_add_left measurable_const,setLIntegral_const,one_mul,Real.volume_Ioc]
  exact ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,curve_power hβ T⟩)

theorem curveLoad_decay {K : ℝ≥0∞} (hK : K < ⊤) {β : ℝ} (h0 : 0 ≤ β) (hβ : β < 1) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) * curveLoad K β t) < ⊤ := by
  have hle : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) * curveLoad K β t) ≤
      ∫⁻ t in Ioi (0:ℝ), (K * 2 * ENNReal.ofReal (Real.exp (-t)) + (Ioc 0 1).indicator (fun t => K * ENNReal.ofReal (t ^ (-β))) t) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) < t := ht
    have he : ENNReal.ofReal (Real.exp (-t)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
    unfold curveLoad
    by_cases h1 : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht0,h1⟩)]
      calc ENNReal.ofReal (Real.exp (-t)) * (K * (1 + ENNReal.ofReal (t ^ (-β)))) =
          K * ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t)) * (K * ENNReal.ofReal (t ^ (-β))) := by ring
        _ ≤ K * 2 * ENNReal.ofReal (Real.exp (-t)) + 1 * (K * ENNReal.ofReal (t ^ (-β))) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) (by norm_num)
        _ = _ := by rw [one_mul]
    · rw [indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h' => h1 h'.2),add_zero]
      have h₂ : ENNReal.ofReal (t ^ (-β)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (not_le.mp h1).le (by linarith))
      calc ENNReal.ofReal (Real.exp (-t)) * (K * (1 + ENNReal.ofReal (t ^ (-β)))) ≤ ENNReal.ofReal (Real.exp (-t)) * (K * (1 + 1)) := by gcongr
        _ = _ := by rw [one_add_one_eq_two]; ring
  refine hle.trans_lt ?_
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK.ne (by norm_num))]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hK (by norm_num)) exp_mass,?_⟩
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator measurableSet_Ioc,lintegral_const_mul' _ _ hK.ne]
  exact ENNReal.mul_lt_top hK (curve_power hβ 1)

/-- The mean of the moment in the equation, as a function of the time. -/
theorem curve_mean (h : Steep γ b) (hκ : Soft b κ) {C : ℝ → ℝ} {Q : ℝ → ProbabilityMeasure Cloud} (hT : Thick γ b f₀ Q)
    (hL : Laws γ b f₀ C Q) : ∃ (K : ℝ≥0∞) (β : ℝ), K < ⊤ ∧ 0 ≤ β ∧ β < 1 ∧
      ∀ t > 0, (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ curveLoad K β t := by
  by_cases hp : γ + κ ≤ 2
  · refine ⟨1 + ENNReal.ofReal (energy f₀),0,ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.ofReal_lt_top⟩,le_rfl,zero_lt_one,fun t ht => ?_⟩
    have h₁ : (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ ∫⁻ _ : Cloud, (1 + ENNReal.ofReal (energy f₀)) ∂(Q t : Measure Cloud) := by
      refine lintegral_mono_ae ((hT.dens t ht.le).mono fun μ hμ => (curve_gauge_le (add_nonneg h.lo hκ.lo) hp μ).trans ?_)
      rw [curve_gauge_two]
      exact add_le_add le_rfl hμ.2
    refine h₁.trans ?_
    rw [lintegral_const,measure_univ,mul_one]
    exact le_mul_of_one_le_right (by positivity) le_self_add
  · push Not at hp
    have hg : 0 < γ := by linarith [hκ.hi]
    refine ⟨ENNReal.ofReal |C (γ+κ)|,(γ+κ-2)/γ,ENNReal.ofReal_lt_top,div_nonneg (by linarith) hg.le,?_,fun t ht => ?_⟩
    · rw [div_lt_one hg]
      linarith [hκ.hi]
    · refine (hL.gain hg _ hp t ht).trans ?_
      unfold gainBound curveLoad
      have hx : 0 ≤ t ^ (-((γ+κ-2)/γ)) := Real.rpow_nonneg ht.le _
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hx,← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [neg_div]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)

end Kinetic.NoCut
end
