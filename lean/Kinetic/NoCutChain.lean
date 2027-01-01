module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.NoCutChainFixed
public import Kinetic.NoCutChainFlux
public import Kinetic.NoCutChainAngle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Link Weak

/-! The H-theorem with equality for one curve of probability measures, hard potentials without a cut-off. -/

namespace Link

/-- The equation for the collisions of one curve, prepared for the rotations. The angular function is the
given one or the one with exchanged outgoing velocities added. -/
theorem prepare_hard {a T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux} (hb : Angular b) (h : Rough a b f U T) :
    ∃ c V, (c = b ∨ c = folded b) ∧ Angular c ∧ ComparableAngular c ∧ Measurable (Function.uncurry V) ∧
      ∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt a b c f U V τ := by
  rcases hb.2.2 with hc | hc
  · exact ⟨b,U,Or.inl rfl,hb,hc,h.meas,ae_of_all _ fun τ => ⟨le_rfl,le_rfl,fun _ _ hi => ⟨hi,rfl⟩⟩⟩
  have hfold : Angular (folded b) := ⟨folded_meas hb.1,fun _ hθ => folded_nonneg hb hθ,Or.inl hc⟩
  refine ⟨folded b,mergeFlux U,Or.inr rfl,hfold,hc,merge_measurable h.meas,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hf := h.bound.2.2.1 τ ⟨hτ.1.le,hτ.2⟩
  have hc' := slice_measurable (measurable_cost (γ := -a) hb h.bound.2.1 h.meas) τ
  have hh := slice_measurable (measurable_heat (γ := -a) hb h.bound.2.1) τ
  refine ⟨?_,?_,?_⟩
  · exact (lintegral_mono_ae (impact_regular.mono fun _ hz => folded_cost hb (-a) U hf hz)).trans_eq (lintegral_merge hc')
  · exact ((lintegral_congr_ae (impact_regular.mono fun _ hz => folded_heat hb (-a) f τ hz)).trans (lintegral_merge hh)).le
  · intro J he hi
    rw [merge_pairing U τ he]
    exact integral_merge hi

/-- The signed work of the natural current is the negative production. -/
theorem natural_power {B x y : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : diss B x y < ⊤) :
    B * (x-y) * Real.log (y/x) = -(diss B x y).toReal := by
  unfold diss at h ⊢
  by_cases h₁ : B = 0 ∨ x = y
  · rcases h₁ with h₁ | h₁ <;> simp [h₁]
  by_cases h₂ : x = 0 ∨ y = 0
  · simp [h₁,h₂] at h
  rw [if_neg h₁,if_neg h₂]
  obtain ⟨hx',hy'⟩ := not_or.mp h₂
  have hj := j_nonneg hx hy
  rw [ENNReal.toReal_ofReal (by rw [mul_assoc]; exact mul_nonneg hB hj),Real.log_div hy' hx',Real.log_div hx' hy']
  ring

theorem natural_average {γ : ℝ} {b : ℝ → ℝ} (hb : Measurable b) {f : Path} {τ : ℝ} (hf : Admissible (f τ))
    (hD : productionB (power γ b) (f τ) < ⊤) :
    Integrable (signedPower f (naturalFlux (power γ b) f) τ) collisionLaw ∧
      powerAverage f (naturalFlux (power γ b) f) τ = -(productionB (power γ b) (f τ)).toReal := by
  let D (z : Collision) := diss (rateAt (power γ b) z) (incoming (f τ) z) (outgoing (f τ) z)
  have hm : Measurable D := measurable_diss (rate_meas hb) (incoming_meas hf.1) (outgoing_meas hf.1)
  have hI : (∫⁻ z, D z ∂collisionLaw) = 4 * productionB (power γ b) (f τ) := by
    unfold productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hfin : (∫⁻ z, D z ∂collisionLaw) < ⊤ := by rw [hI]; exact ENNReal.mul_lt_top (by norm_num) hD
  have hae := ae_lt_top hm hfin.ne
  have he : signedPower f (naturalFlux (power γ b) f) τ =ᵐ[collisionLaw] fun z => -(D z).toReal := by
    filter_upwards [hae] with z hz
    exact natural_power (mul_nonneg (by positivity) (le_max_left _ _)) (incoming_nn hf z) (outgoing_nn hf z) hz
  have hi : Integrable (fun z => (D z).toReal) collisionLaw := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne
  refine ⟨hi.neg.congr he.symm,?_⟩
  unfold powerAverage
  rw [integral_congr_ae he,integral_neg,integral_toReal hm.aemeasurable hae,hI,ENNReal.toReal_mul]
  norm_num
  ring

/-- The moment of a probability measure with a density. -/
theorem gauge_dens {μ : Kac.Cloud} (h : (μ : Measure Vel) ≪ volume) {q : ℝ} (hg : gauge q μ < ⊤) :
    Integrable (fun v => ‖v‖ ^ q * Kac.dens μ v) ∧ (∫ v, ‖v‖ ^ q * Kac.dens μ v) = (gauge q μ).toReal := by
  have hm : Measurable fun v : Vel => ENNReal.ofReal (‖v‖ ^ q) := by fun_prop
  have hd := Kac.dens_one μ
  have hn (v) : 0 ≤ Kac.dens μ v := Kac.dens_nn μ v
  have e : gauge q μ = ∫⁻ v, ENNReal.ofReal (‖v‖ ^ q * Kac.dens μ v) := by
    unfold gauge
    rw [Kac.dens_lintegral h hm]
    exact lintegral_congr fun v => (ENNReal.ofReal_mul (by positivity)).symm
  have hp (v) : 0 ≤ ‖v‖ ^ q * Kac.dens μ v := mul_nonneg (by positivity) (hn v)
  have hmr : Measurable fun v : Vel => ‖v‖ ^ q * Kac.dens μ v := (by fun_prop : Measurable fun v : Vel => ‖v‖ ^ q).mul hd
  have hi : Integrable (fun v => ‖v‖ ^ q * Kac.dens μ v) := by
    refine ⟨hmr.aestronglyMeasurable,?_⟩
    rw [e] at hg
    refine lt_of_eq_of_lt (lintegral_congr fun v => ?_) hg
    rw [Real.enorm_eq_ofReal (hp v)]
  refine ⟨hi,?_⟩
  rw [e,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),ENNReal.toReal_ofReal (integral_nonneg hp)]

theorem gauge_meas (q : ℝ) : Measurable (gauge q) := by
  have hm : Measurable fun v : Vel => ENNReal.ofReal (‖v‖ ^ q) := by fun_prop
  exact (Measure.measurable_lintegral hm).comp measurable_subtype_coe

end Link

variable {γ : ℝ} {b : ℝ → ℝ}

/-- The equality from the time zero on, for a curve with densities at the good times. -/
theorem chain_base (h : Steep γ b) (hT : Turns γ) {Y : ℝ → Kac.Cloud} (hY : Measurable Y) {E T : ℝ} (hT0 : 0 < T)
    (hE : ∀ τ ∈ Icc 0 T, Kac.warmth (Y τ) ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), (Y τ : Measure Vel) ≪ volume)
    (hD : (∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ))) < ⊤)
    (hg : (∫⁻ τ in Ioc 0 T, gauge (2+γ) (Y τ)) < ⊤)
    (hw : ∀ φ, IsTest φ → ∀ r, 0 < r → r ≤ T →
      Kac.avg φ (Y r) - Kac.avg φ (Y 0) = ∫ τ in Ioc 0 r, pairingB γ b φ (Kac.dens (Y τ)))
    (h0 : (Y 0 : Measure Vel) ≪ volume) (he0 : EntropyFinite (Kac.dens (Y 0)))
    (h1 : (Y T : Measure Vel) ≪ volume) (he1 : EntropyFinite (Kac.dens (Y T))) :
    entropy (Kac.dens (Y T)) + (∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ))).toReal = entropy (Kac.dens (Y 0)) := by
  classical
  have hb := h.ang
  -- a measurable set of good times
  obtain ⟨N,hNs,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hac)
  let G : Set ℝ := (Icc 0 T ∩ Nᶜ) ∪ ({0} ∪ {T})
  have hGm : MeasurableSet G := (measurableSet_Icc.inter hNm.compl).union ((measurableSet_singleton 0).union (measurableSet_singleton T))
  have hG0 : (0:ℝ) ∈ G := Or.inr (Or.inl rfl)
  have hGT : T ∈ G := Or.inr (Or.inr rfl)
  have hGI (t) (ht : t ∈ G) : t ∈ Icc 0 T := by
    rcases ht with h|h|h
    · exact h.1
    · rw [show t = 0 from h]; exact ⟨le_rfl,hT0.le⟩
    · rw [show t = T from h]; exact ⟨hT0.le,le_rfl⟩
  have hGac (t) (ht : t ∈ G) : (Y t : Measure Vel) ≪ volume := by
    rcases ht with h|h|h
    · by_contra hn
      exact h.2 (hNs hn)
    · rw [show t = 0 from h]; exact h0
    · rw [show t = T from h]; exact h1
  have hGae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ G := by
    have : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
    filter_upwards [this,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂
    exact Or.inl ⟨⟨h₂.1.le,h₂.2⟩,h₁⟩
  have hGIc : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ G := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact hGae
  have hwt (t) (ht : t ∈ Icc 0 T) : Kac.warmth (Y t) < ⊤ := (hE t ht).trans_lt ENNReal.ofReal_lt_top
  let f : Path := fun t => if t ∈ G then Kac.dens (Y t) else Kac.dens (Y 0)
  have hfG (t) (ht : t ∈ G) : f t = Kac.dens (Y t) := if_pos ht
  have hdm : Measurable (Function.uncurry fun t => Kac.dens (Y t)) :=
    Kac.dens_meas.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = fun p : ℝ × Vel => if p.1 ∈ G then Kac.dens (Y p.1) p.2 else Kac.dens (Y 0) p.2 := by
      funext p
      simp only [Function.uncurry,f]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (hGm.preimage measurable_fst) hdm ((Kac.dens_one _).comp measurable_snd)
  have hstate (t) (ht : t ∈ G) := Kac.dens_state (hGac t ht) (hwt t (hGI t ht))
  let E' := max E 0
  have hen (t) (ht : t ∈ Icc 0 T) : (Kac.warmth (Y t)).toReal ≤ E' := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE t ht)
    rwa [ENNReal.toReal_ofReal'] at this
  have hfs (t) (ht : t ∈ Icc 0 T) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ 1 + E' := by
    by_cases hh : t ∈ G
    · obtain ⟨a₁,a₂,a₃⟩ := hstate t hh
      rw [hfG t hh]
      exact ⟨a₁,by rw [a₂,a₃]; linarith [hen t ht]⟩
    · obtain ⟨a₁,a₂,a₃⟩ := hstate 0 hG0
      rw [show f t = Kac.dens (Y 0) from if_neg hh]
      exact ⟨a₁,by rw [a₂,a₃]; linarith [hen 0 ⟨le_rfl,hT0.le⟩]⟩
  have hbd : EnergyBound f T := ⟨hT0,hfm,fun t ht => (hfs t ht).1,1+E',fun t ht => (hfs t ht).2⟩
  have hDe : (∫⁻ τ in Ioc 0 T, productionB (power γ b) (f τ)) = ∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ)) :=
    lintegral_congr_ae (hGae.mono fun t ht => by simp only [hfG t ht])
  have hDf : (∫⁻ τ in Ioc 0 T, productionB (power γ b) (f τ)) < ⊤ := by rw [hDe]; exact hD
  have hPm : Measurable fun τ => productionB (power γ b) (f τ) := productionB_meas hb.1 hfm
  have hDae : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), productionB (power γ b) (f τ) < ⊤ := ae_lt_top hPm hDf.ne
  have hgm : Measurable fun τ => gauge (2+γ) (Y τ) := (gauge_meas _).comp hY
  have hgae : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), gauge (2+γ) (Y τ) < ⊤ := ae_lt_top hgm hg.ne
  have hwide : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), (Integrable fun v => ‖v‖ ^ (2+γ) * f τ v) ∧ mo γ (f τ) = (gauge (2+γ) (Y τ)).toReal := by
    filter_upwards [hGae,hgae] with τ h₁ h₂
    simp only [mo,hfG τ h₁]
    exact gauge_dens (hGac τ h₁) h₂
  -- the current and its lift
  let U := naturalFlux (power γ b) f
  have hUm : Measurable (Function.uncurry U) := natural_measurable hb.1 hfm
  have hγ : power (- -γ) b = power γ b := by rw [neg_neg]
  have hact (t : ℝ) (ht : t ∈ Ioc 0 T) : actionB (power γ b) (f t) (U t) = productionB (power γ b) (f t) :=
    action_naturalFlux _ f t (hfs t ⟨ht.1.le,ht.2⟩).1.2.1
  have hR : Rough (-γ) b f U T := by
    refine ⟨hbd,hUm,lt_of_eq_of_lt ?_ (sqrt_budget (d := fun τ => productionB (power γ b) (f τ)) hDf).1⟩
    rw [hγ]
    unfold total
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hact t ht]
  obtain ⟨c,V,hcb,hc,hc',hv,hpr⟩ := prepare_hard hb hR
  obtain ⟨A⟩ := angle_factor hc.1 hc'
  obtain ⟨μ,hm⟩ := A.good.mixture
  letI := hm.finite
  let P := A.system hm (-γ) hv
  have hcmp : P.compares f U b T := A.compares hm hv hbd hpr
  have htr : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ := by
    filter_upwards [hpr,hR.active hb] with τ hτ hi
    exact A.transfer hm hv hc hfm hτ hi
  obtain ⟨κ,hκ0,hκ2,hκ⟩ := h.weak
  have hκc : angularMoment c κ < ⊤ := by
    rcases hcb with h|h
    · rw [h]; exact hκ
    · rw [h]; exact folded_moment hb hκ0 hκ
  have hρ : 0 ≤ κ/2 := by linarith
  have hρ' : κ/2 < 1 := by linarith
  have hcost (τ : ℝ) (ht : τ ∈ Ioc 0 T) : (∫⁻ z, cost (power γ b) f U τ z ∂collisionLaw) = 4 * productionB (power γ b) (f τ) := by
    rw [← hact τ ht]
    unfold actionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rfl
  have hheat (τ : ℝ) : (∫⁻ z, heat (power γ b) f τ z ∂collisionLaw) = 4 * productionB (power γ b) (f τ) := by
    unfold productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rfl
  have h4 : (∫⁻ τ in Ioc 0 T, 4 * productionB (power γ b) (f τ)) < ⊤ := by
    rw [lintegral_const_mul _ hPm]; exact ENNReal.mul_lt_top (by norm_num) hDf
  have hTr : Track P f T (κ/2) := by
    refine ⟨hbd,?_,?_,hwide.mono fun τ h => h.1,?_,?_⟩
    · refine lt_of_le_of_lt (lintegral_mono_ae ?_) h4
      filter_upwards [hcmp,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
      have := h₁.1
      rw [hγ,hcost τ h₂] at this
      exact this
    · refine lt_of_le_of_lt (lintegral_mono_ae ?_) h4
      filter_upwards [hcmp] with τ h₁
      have := h₁.2
      rw [hγ,hheat τ] at this
      exact this
    · have hi : IntegrableOn (fun τ => (gauge (2+γ) (Y τ)).toReal) (Ioc 0 T) := integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hg.ne
      exact hi.congr (hwide.mono fun τ h => h.2.symm)
    · rw [show 2*(κ/2) = κ by ring]
      exact spin_moment hc A hm hκ0 hκ2.le hκc
  -- the equation in rotation coordinates
  have hpair : ∀ r ∈ G, 0 < r → r ≤ T → P.pairTested f 0 r := by
    intro r hrG hr0 hrT φ hφ
    have hsub : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hrT
    obtain ⟨M₁,hM₁,h₁,h₂⟩ := compact_test_bound hφ
    obtain ⟨M₂,hM₂⟩ := test_bound hφ
    let M := max M₁ (max M₂ 0)
    have hM : 0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hreach := reach_int h.lo h.hi hρ hρ' hTr hrT
    have hj : Integrable (P.testFlow φ) (TurnSystem.testMeasure (spinLaw μ) 0 r) :=
      (hreach.norm.const_mul (4*M)).mono' (P.flow_measurable hφ.1.continuous.measurable).aestronglyMeasurable
        (ae_of_all _ (reach_test hρ hρ' hφ.1 hM (fun v => (hM₂ v).trans ((le_max_left _ _).trans (le_max_right _ _)))
          (fun v => (h₁ v).trans (le_max_left _ _))
          (fun x y => (h₂ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))))
    have hleft : (∫ v, φ v * (f r v - f 0 v)) = ∫ τ in Ioc 0 r, pairingB γ b φ (f τ) := by
      have e : (∫ τ in Ioc 0 r, pairingB γ b φ (f τ)) = ∫ τ in Ioc 0 r, pairingB γ b φ (Kac.dens (Y τ)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hGae] with τ hτ
        simp only [hfG τ hτ]
      rw [e,← hw φ hφ r hr0 hrT,hfG r hrG,hfG 0 hG0,Kac.avg_dens (hGac r hrG),Kac.avg_dens (hGac 0 hG0)]
      exact test_difference hφ (hstate r hrG).1.2.2.1 (hstate 0 hG0).1.2.2.1
    obtain ⟨C,hC,hflux⟩ := hard_flux h hφ
    unfold TurnSystem.testMeasure at hj ⊢
    rw [hleft,integral_prod _ hj,integral_prod _ hj.integral_prod_left,← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub htr,ae_restrict_of_ae_restrict_of_subset hsub hDae,
      ae_restrict_of_ae_restrict_of_subset hsub hwide,ae_restrict_mem measurableSet_Ioc] with τ hxτ hDτ hwτ hτ
    have hiτ := (hflux (f τ) (hfs τ ⟨hτ.1.le,hτ.2.trans hrT⟩).1 hDτ hwτ.1).1
    obtain ⟨hJ,hEq⟩ := hxτ _ (Transport.jump_meas hφ) (jump_reverse φ) hiτ
    have e : pairingB γ b φ (f τ) = (∫ z, U τ z * jump φ z ∂collisionLaw) / 4 := rfl
    rw [e,← hEq,integral_prod _ hJ]
    have hRs : P.R = spin := rfl
    simp only [TurnSystem.testFlow,hRs,spin_jump,testDifference]
  have heq := entropy_hard hT h.lo h.hi hρ hρ' hTr hGIc hG0 hGT hpair (by rw [hfG 0 hG0]; exact he0) (by rw [hfG T hGT]; exact he1)
  rw [hfG 0 hG0,hfG T hGT] at heq
  have hwork := P.work_of_transfer hbd rfl htr
  have hlast : (∫ τ in Ioc 0 T, ∫ r, P.L f (τ,r) ∂spinLaw μ) / 4 = -(∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ))).toReal := by
    rw [← integral_div]
    have e : (∫ τ in Ioc 0 T, (∫ r, P.L f (τ,r) ∂spinLaw μ) / 4) = ∫ τ in Ioc 0 T, -(productionB (power γ b) (f τ)).toReal := by
      apply integral_congr_ae
      filter_upwards [hwork,hDae,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂ h₃
      obtain ⟨a₁,a₂⟩ := natural_average hb.1 (hfs τ ⟨h₃.1.le,h₃.2⟩).1 h₂
      rw [h₁ a₁]; exact a₂
    rw [e,integral_neg,integral_toReal hPm.aemeasurable hDae,hDe]
  rw [hlast] at heq
  linarith

/-- The H-theorem with equality between two times at which the curve has a density with a finite entropy. -/
theorem hard_chain (h : Steep γ b) (hT : Turns γ) : HardChain γ b := by
  intro X hX E hE hac s t hs hst hD hg hw hXs hEs hXt hEt
  have hmp (r : ℝ) : MeasurePreserving (fun τ => s + τ) (volume.restrict (Ioc 0 r)) (volume.restrict (Ioc s (s+r))) := by
    have := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage (measurableSet_Ioc (a := s) (b := s+r))
    rwa [show (fun τ => s + τ) ⁻¹' Ioc s (s+r) = Ioc 0 r by ext τ; simp] at this
  have hemb : MeasurableEmbedding fun τ : ℝ => s + τ := measurableEmbedding_addLeft s
  have hst' : s + (t-s) = t := by ring
  have h₀ : s + 0 = s := add_zero s
  have hpr : (∫⁻ τ in Ioc 0 (t-s), productionB (power γ b) (Kac.dens (X (s+τ)))) = ∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ)) := by
    have := (hmp (t-s)).lintegral_comp_emb hemb (fun τ => productionB (power γ b) (Kac.dens (X τ)))
    rwa [hst'] at this
  have hga : (∫⁻ τ in Ioc 0 (t-s), gauge (2+γ) (X (s+τ))) = ∫⁻ τ in Ioc s t, gauge (2+γ) (X τ) := by
    have := (hmp (t-s)).lintegral_comp_emb hemb (fun τ => gauge (2+γ) (X τ))
    rwa [hst'] at this
  have hac' : ∀ᵐ τ ∂volume.restrict (Ioc 0 (t-s)), (X (s+τ) : Measure Vel) ≪ volume := by
    have h₁ : ∀ᵐ τ ∂volume.restrict (Ioc s (s+(t-s))), (X τ : Measure Vel) ≪ volume :=
      ae_restrict_of_ae_restrict_of_subset (fun τ hτ => hs.trans hτ.1.le) hac
    exact (hmp (t-s)).quasiMeasurePreserving.ae h₁
  have hw' : ∀ φ, IsTest φ → ∀ r, 0 < r → r ≤ t-s →
      Kac.avg φ (X (s+r)) - Kac.avg φ (X (s+0)) = ∫ τ in Ioc 0 r, pairingB γ b φ (Kac.dens (X (s+τ))) := by
    intro φ hφ r hr hrt
    have h₁ := hw φ hφ s (s+r) le_rfl (by linarith) (by linarith)
    rw [h₀,h₁]
    exact ((hmp r).integral_comp hemb (fun τ => pairingB γ b φ (Kac.dens (X τ)))).symm
  have key := chain_base h hT (Y := fun τ => X (s+τ)) (hX.comp (measurable_const_add s)) (E := E) (sub_pos.mpr hst)
    (fun τ hτ => hE _ (add_nonneg hs hτ.1)) hac' (by rw [hpr]; exact hD) (by rw [hga]; exact hg) hw'
    (by rw [h₀]; exact hXs) (by rw [h₀]; exact hEs) (by rw [hst']; exact hXt) (by rw [hst']; exact hEt)
  rw [hpr,h₀,hst'] at key
  exact key

end Kinetic.NoCut
end
