module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailTight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- One rotation system serves all curves of a kernel. -/
theorem lift_family {a : ℝ} {b : ℝ → ℝ} (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) :
    ∃ (c : ℝ → ℝ) (A : AngleFactor c) (μ : Measure ℝ) (hm : AngularMixture A.base μ),
      ∀ {T : ℝ} {f : Path} {U : Flux}, CurveB (power (-a) b) f U T →
        ∃ (V : Flux) (hv : Measurable (Function.uncurry V)),
          (A.system hm a hv).compares f U b T ∧ (A.system hm a hv).continuity f T := by
  have key : ∃ c, Angular c ∧ ComparableAngular c ∧ ∀ {T : ℝ} {f : Path} {U : Flux},
      CurveB (power (-a) b) f U T → ∃ V : Flux, Measurable (Function.uncurry V) ∧
        ∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt a b c f U V τ := by
    rcases hb.2.2 with hc | hc
    · exact ⟨b,hb,hc,fun {T f U} h => ⟨U,h.2.1,ae_of_all _ fun τ => ⟨le_rfl,le_rfl,fun _ _ hi => ⟨hi,rfl⟩⟩⟩⟩
    have hfold : Angular (folded b) :=
      ⟨folded_meas hb.1, fun _ hθ => folded_nonneg hb hθ, Or.inl hc⟩
    refine ⟨folded b,hfold,hc,fun {T f U} h => ⟨mergeFlux U,merge_measurable h.2.1,?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hf := h.1.2.2.1 τ ⟨hτ.1.le,hτ.2⟩
    have hc' := slice_measurable (measurable_cost (γ := -a) hb h.1.2.1 h.2.1) τ
    have hh := slice_measurable (measurable_heat (γ := -a) hb h.1.2.1) τ
    refine ⟨?_,?_,?_⟩
    · exact (lintegral_mono_ae (impact_regular.mono fun _ hz =>
        folded_cost hb (-a) U hf hz)).trans_eq (lintegral_merge hc')
    · exact ((lintegral_congr_ae (impact_regular.mono fun _ hz =>
        folded_heat hb (-a) f τ hz)).trans (lintegral_merge hh)).le
    · intro J he hi
      rw [merge_pairing U τ he]
      exact integral_merge hi
  obtain ⟨c,hc,hc',hall⟩ := key
  obtain ⟨A⟩ := angle_factor hc.1 hc'
  obtain ⟨μ,hm⟩ := A.good.mixture
  letI := hm.finite
  refine ⟨c,A,μ,hm,fun {T f U} h => ?_⟩
  obtain ⟨V,hv,hp⟩ := hall h
  let P := A.system hm a hv
  have hw := A.compares hm hv h.1 hp
  have hx : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ := by
    filter_upwards [hp,action_finite_ae hb h] with τ hτ hi
    exact A.transfer hm hv hc h.1.2.1 hτ hi
  exact ⟨V,hv,hw,P.continuity_of_transfer ha hu hb h hw rfl hx⟩

theorem root_square (x : ℝ≥0∞) : crossRoot x x = x := by
  rw [crossRoot,← sq,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem shrink_limit (δ : ℝ) : Tendsto (fun n : ℕ => δ/((n:ℝ)+1)) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  rw [mul_zero] at this
  exact this.congr fun n => by ring

/-- Proposition 6.5(a) for the Boltzmann equation. The constant does not depend on the width. -/
theorem scale_boltzmann {a : ℝ} {b : ℝ → ℝ} (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) :
    ∃ C, 0 ≤ C ∧ ∀ T f, HSolB (power (-a) b) f T → ∀ δ, 0 < δ → δ ≤ 1 → ∀ s t, 0 ≤ s → s < t → t ≤ T →
      |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤
        C * (∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ)).toReal := by
  obtain ⟨c,A,μ,hm,hall⟩ := lift_family ha hu hb
  letI := hm.finite
  have hB0 : 0 ≤ preservationConstant A.bound := by unfold preservationConstant; positivity
  have hC0 := mul_nonneg (actionConstant_nonneg A.bound) hB0
  refine ⟨Real.sqrt (actionConstant A.bound * preservationConstant A.bound),Real.sqrt_nonneg _,
    fun T f h δ hd hd' s t hs hst ht => ?_⟩
  obtain ⟨hr,hp⟩ := sqrt_budget h.2.2.1
  have hmn := natural_measurable (γ := -a) hb.1 h.1.2.1
  obtain ⟨curve,cross⟩ := cross_natural _ _ _ h hmn hr hp
  obtain ⟨V,hv,hw,hcont⟩ := hall curve
  let S := A.system hm a hv
  have hfix := (S.fixed_with_absolute_convergence ha hu hb curve hw hcont hd hd').1 s t hs hst ht
  have hA := S.active_of_curve hb curve hw hs ht
  have hc := S.dissipation_budget hb curve hw cross hs ht
  obtain ⟨h₁,h₂⟩ := S.measurable_costs h.1.2.1
  let ν := (volume.restrict (Ioc s t)).prod (spinLaw μ)
  have hbound : ∀ᵐ z ∂ν, ‖S.J f δ z‖ ≤ Real.sqrt (actionConstant A.bound * preservationConstant A.bound) *
      (crossRoot (S.A f z) (S.D f z)).toReal := by
    filter_upwards [mixed_root_cases h₁ h₂ hA hc,Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with z hz hτ
    have hf' := h.1.2.2.1 z.1 ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    have := (width_work_result (S.weight z.2) ha hu (binary_integrable hf'.2.2.1)
      (binary_measurable hf'.1) (binary_nonneg hf'.2.1) (binary_even _)
      (family_slice S.measU z) hz.1 hz.2 (d := fun n : ℕ => δ/((n:ℝ)+1)) (fun n => by positivity)
      (shrink_limit δ)).1 0
    simp only [Nat.cast_zero,zero_add,div_one] at this
    exact work_sqrt_control hC0 this
  have hroot := mixed_root_finite h₁ h₂ hc
  have hrm : Measurable (fun z => crossRoot (S.A f z) (S.D f z)) := (h₁.mul h₂).pow_const _
  have hgi : Integrable (fun z => (crossRoot (S.A f z) (S.D f z)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hrm.aemeasurable hroot.ne
  have hJi : Integrable (S.J f δ) ν :=
    (hgi.const_mul _).mono' (S.measurable_J h.1.2.1 hd).aestronglyMeasurable hbound
  have hint : |∫ τ in Ioc s t, ∫ r, S.J f δ (τ,r) ∂spinLaw μ| ≤
      Real.sqrt (actionConstant A.bound * preservationConstant A.bound) *
        ∫ z, (crossRoot (S.A f z) (S.D f z)).toReal ∂ν := by
    rw [← integral_prod _ hJi,← integral_const_mul,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hgi.const_mul _) hbound
  have hfin : (∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ)) < ⊤ :=
    (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt h.2.2.1
  have hle : (∫⁻ z, crossRoot (S.A f z) (S.D f z) ∂ν) ≤
      4 * ∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ) := by
    rw [lintegral_prod _ hrm.aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hw,
      ae_restrict_mem measurableSet_Ioc] with τ hx hτ
    refine (root_product_lintegral (h₁.comp measurable_prodMk_left) (h₂.comp measurable_prodMk_left)).trans ?_
    have hf' := h.1.2.2.1 τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    have e₁ : (∫⁻ z, heat (power (-a) b) f τ z ∂collisionLaw) = 4 * productionB (power (-a) b) (f τ) := by
      unfold productionB
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rfl
    have e₂ : (∫⁻ z, cost (power (-a) b) f (naturalFlux (power (-a) b) f) τ z ∂collisionLaw) =
        4 * productionB (power (-a) b) (f τ) := by
      rw [← action_naturalFlux _ f τ hf'.2.1]
      unfold actionB
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rfl
    have hx' := hx
    rw [e₁,e₂] at hx'
    calc _ ≤ crossRoot (4 * productionB (power (-a) b) (f τ)) (4 * productionB (power (-a) b) (f τ)) :=
          ENNReal.rpow_le_rpow (mul_le_mul hx'.1 hx'.2 bot_le bot_le) (by norm_num : (0:ℝ) ≤ 1/2)
      _ = _ := root_square _
  have hreal : (∫ z, (crossRoot (S.A f z) (S.D f z)).toReal ∂ν) ≤
      4 * (∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ)).toReal := by
    rw [integral_toReal hrm.aemeasurable (ae_lt_top hrm hroot.ne)]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin.ne) hle
    rw [ENNReal.toReal_mul] at this
    exact this
  rw [hfix,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  refine hint.trans ((mul_le_mul_of_nonneg_left hreal (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  ring

/-- Proposition 6.5(a) for the Landau equation. -/
theorem scale_landau {a : ℝ} (ha : 0 < a) (hu : a ≤ 4) :
    ∃ C, 0 ≤ C ∧ ∀ T f, 0 < T → HSolL (-a) f T → ∀ δ, 0 < δ → δ ≤ 1 → ∀ s t, 0 ≤ s → s < t → t ≤ T →
      |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤
        C * (∫⁻ τ in Ioc s t, productionL (-a) (f τ)).toReal := by
  refine ⟨6*Real.sqrt widthFactor,by positivity,fun T f hT h δ hd hd' s t hs hst ht => ?_⟩
  obtain ⟨G,hg,hm,hcont⟩ := jointly_measurable_gradient (-a) (by linarith) (by linarith) T hT f h
  have same : ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
      actionL (-a) (f τ) (naturalL (-a) G τ) = productionL (-a) (f τ) := by
    filter_upwards [hg] with τ hgrad
    rw [production_eq_of_gradient hgrad]
    exact natural_landau_action (-a) (f τ) (G τ)
  obtain ⟨hroot,hprod⟩ := sqrt_budget h.2.2.1
  have curve : CurveL (-a) f (naturalL (-a) G) T := by
    refine ⟨h.1,hm,?_,hcont⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hroot
    filter_upwards [same] with τ e
    exact congrArg (fun x : ℝ≥0∞ => x ^ (1/2 : ℝ)) e
  have hfix := landau_fixed_of_dual ha hu hd hd' curve (landau_duality ha hu f _ curve δ hd hd') s t hs hst ht
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hdm : AEMeasurable (productionL (-a) ∘ f) (volume.restrict (Ioc 0 T)) :=
    Weak.productionL_meas h.1.2.1 (hg.mono fun τ hτ => gradient_congr hτ (selected_ae hτ).symm)
  have hfinT : (∫⁻ τ in Ioc 0 T, productionL (-a) (f τ)) ≠ ⊤ := h.2.2.1.ne
  have hDi : IntegrableOn (fun τ => (productionL (-a) (f τ)).toReal) (Ioc s t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hdm hfinT) hsub
  have hcomp (i : Fin 3) : ∀ᵐ τ ∂volume.restrict (Ioc s t),
      ‖landauFixed δ i (f τ) (axisComponent (naturalL (-a) G) i τ)‖ ≤
        Real.sqrt widthFactor * (productionL (-a) (f τ)).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hg,ae_restrict_of_ae_restrict_of_subset hsub same,
      ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfinT),ae_restrict_mem measurableSet_Ioc]
      with τ hgr hsame hDf hτ
    have hf' := h.1.2.2.1 τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    have hgs : AngularGradient (f τ) (selected (f τ)) := gradient_congr hgr (selected_ae hgr).symm
    have hDf' : productionL (-a) (f τ) < ⊤ := hDf
    have hprodG : actionL a (f τ) (selected (f τ)) = productionL (-a) (f τ) := by
      rw [production_eq_of_gradient hgs]
      unfold actionL productionWith
      rfl
    have := (landau_slice_limit ha hu hf' (vector_slice hm τ) (Weak.selected_meas hf'.1)
      (by rw [hsame]; exact hDf') (fun _ => ⟨hgs,by rw [hprodG]; exact hDf'⟩) i
      (d := fun n : ℕ => δ/((n:ℝ)+1)) (fun n => by positivity) (shrink_limit δ)).2.2.1 0
    simp only [Nat.cast_zero,zero_add,div_one] at this
    rw [hsame,hprodG] at this
    have h₂ := work_sqrt_control (a := productionL (-a) (f τ)) (d := productionL (-a) (f τ))
      widthFactor_nonneg this
    rwa [root_square] at h₂
  have hi (i : Fin 3) : |∫ τ in Ioc s t, landauFixed δ i (f τ) (axisComponent (naturalL (-a) G) i τ)| ≤
      Real.sqrt widthFactor * ∫ τ in Ioc s t, (productionL (-a) (f τ)).toReal := by
    rw [← integral_const_mul,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hDi.const_mul _) (hcomp i)
  have hreal : (∫ τ in Ioc s t, (productionL (-a) (f τ)).toReal) =
      (∫⁻ τ in Ioc s t, productionL (-a) (f τ)).toReal :=
    integral_toReal (hdm.mono_measure (Measure.restrict_mono hsub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfinT))
  rw [hfix,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Fin.sum_univ_three]
  have h₀ := hi 0
  have h₁ := hi 1
  have h₂ := hi 2
  rw [hreal] at h₀ h₁ h₂
  have h₃ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)
  linarith

/-- Proposition 6.5(a) for both equations. -/
theorem scale_control {γ : ℝ} (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Admits K) :
    ∃ C, 0 ≤ C ∧ ∀ T f, 0 < T → Sol γ K f T → ∀ δ, 0 < δ → δ ≤ 1 → ∀ s t, 0 ≤ s → s < t → t ≤ T →
      |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤
        C * (∫⁻ τ in Ioc s t, prodD γ K (f τ)).toReal := by
  have ha : 0 < -γ := neg_pos.mpr hg
  have hu : -γ ≤ 4 := by linarith
  cases K with
  | landau =>
    have := scale_landau ha hu
    simp only [neg_neg] at this
    exact this
  | boltzmann b =>
    have := scale_boltzmann ha hu (show Angular b from hK)
    simp only [neg_neg] at this
    obtain ⟨C,hC,h⟩ := this
    exact ⟨C,hC,fun T f _ hf => h T f hf⟩

namespace Tail

variable {γ M : ℝ} {f : Path} {K : Dynamics}

/-- Recovery of the entropy at one time, for all small widths. -/
theorem recover_small {g : Density} (hg : Admissible g) (hi : EntropyFinite g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → entropy g ≤ entropy (smooth δ g) + ε := by
  by_contra hn
  push Not at hn
  have hp (n : ℕ) : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  have h1 (n : ℕ) : 1/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  choose d hd hdl hbad using fun n : ℕ => hn (1/((n:ℝ)+1)) (hp n) (h1 n)
  have hl : Tendsto d atTop (𝓝 0) := squeeze_zero (fun n => (hd n).le) hdl
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (recover_entropy hg hd (fun n => (hdl n).trans (h1 n)) hl).1 hi
  obtain ⟨n,hn⟩ := (h.eventually (lt_mem_nhds (sub_lt_self (entropy g) hε))).exists
  linarith [hbad n]

theorem Settled.entropy_facts (h : Settled γ K f M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    EntropyFinite (f s) ∧ entropy (f t) + (∫⁻ τ in Ioc s t, prodD γ K (f τ)).toReal = entropy (f s) := by
  have hT : 0 < t+1 := by linarith
  have hb := balance_of_sol h.low h.neg hT (admits_of_active h.active) (h.sol _ hT)
  exact ⟨hb.1 s ⟨hs,by linarith⟩,(hb.2 s t hs hst (by linarith)).2⟩

/-- Proposition 6.5(b): no entropy escapes to small scales. -/
theorem Settled.scales (h : Settled γ K f M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t, 0 ≤ t →
      entropy (f t) ≤ entropy (smooth δ (f t)) + ε := by
  obtain ⟨C,hC,hc⟩ := scale_control h.low h.neg (admits_of_active h.active)
  let ε₁ := ε/(C+2)
  have hε₁ : 0 < ε₁ := by positivity
  -- one starting time serves all later times with a small production in between
  have one (s : ℝ) (hs : 0 ≤ s) : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t, s ≤ t →
      (∫⁻ τ in Ioc s t, prodD γ K (f τ)) ≤ ENNReal.ofReal ε₁ →
      entropy (f t) ≤ entropy (smooth δ (f t)) + ε := by
    obtain ⟨hf,_⟩ := h.entropy_facts hs le_rfl
    obtain ⟨δ₀,h₁,h₂,h₃⟩ := recover_small (h.adm hs) hf hε₁
    refine ⟨δ₀,h₁,h₂,fun δ hd hd' t hst hD => ?_⟩
    have hD' := ENNReal.toReal_le_of_le_ofReal hε₁.le hD
    have hD0 : 0 ≤ (∫⁻ τ in Ioc s t, prodD γ K (f τ)).toReal := ENNReal.toReal_nonneg
    have k₁ := (h.entropy_facts hs hst).2
    have k₂ := h₃ δ hd hd'
    have k₃ : |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤ C * ε₁ := by
      rcases hst.eq_or_lt with he|he
      · rw [he,sub_self,abs_zero]
        positivity
      · exact (hc (t+1) f (by linarith) (h.sol _ (by linarith)) δ hd (hd'.trans h₂) s t hs he
          (by linarith)).trans (mul_le_mul_of_nonneg_left hD' hC)
    have k₄ := (abs_le.mp k₃).1
    have e : C*ε₁ + ε₁ ≤ ε := by
      have : (C+2)*ε₁ = ε := by simp only [ε₁]; field_simp
      linarith
    linarith
  have hfin := h.production.ne
  -- late times
  obtain ⟨T₀,hT₀⟩ : ∃ T₀ : ℕ, (∫⁻ τ in Ioi (T₀:ℝ), prodD γ K (f τ)) ≤ ENNReal.ofReal ε₁ := by
    have hanti : Antitone fun n : ℕ => Ioi (n:ℝ) := fun a b hab => Ioi_subset_Ioi (by exact_mod_cast hab)
    have hint : ⋂ n : ℕ, Ioi (n:ℝ) = ∅ := by
      ext x
      simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false,not_forall,not_lt]
      exact exists_nat_ge x
    let ρ := (volume.restrict (Ioi (0:ℝ))).withDensity fun τ => prodD γ K (f τ)
    have hρ (n : ℕ) : ρ (Ioi (n:ℝ)) = ∫⁻ τ in Ioi (n:ℝ), prodD γ K (f τ) := by
      rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (Nat.cast_nonneg n))]
    have hl := tendsto_measure_iInter_atTop (μ := ρ) (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
      ⟨0,by rw [hρ]; simpa using hfin⟩
    rw [hint,measure_empty] at hl
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε₁))).exists
    exact ⟨n,by rw [← hρ]; exact hn.le⟩
  -- short intervals
  obtain ⟨η,hη,hshort⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun τ => prodD γ K (f τ)) hfin (ENNReal.ofReal_pos.mpr hε₁).ne'
  obtain ⟨r,hr,hrη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hcompact : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ Icc (0:ℝ) T₀, 0 ≤ t →
      entropy (f t) ≤ entropy (smooth δ (f t)) + ε := by
    refine isCompact_Icc.induction_on (p := fun s : Set ℝ => ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ t ∈ s, 0 ≤ t → entropy (f t) ≤ entropy (smooth δ (f t)) + ε) ?_ ?_ ?_ ?_
    · exact ⟨1,one_pos,le_rfl,fun _ _ _ t ht => absurd ht (notMem_empty t)⟩
    · rintro s t hst ⟨d,h₁,h₂,h₃⟩
      exact ⟨d,h₁,h₂,fun δ a b x hx => h₃ δ a b x (hst hx)⟩
    · rintro s t ⟨d,h₁,h₂,h₃⟩ ⟨e,g₁,g₂,g₃⟩
      refine ⟨min d e,lt_min h₁ g₁,(min_le_left _ _).trans h₂,fun δ a b x hx => ?_⟩
      rcases hx with hx|hx
      · exact h₃ δ a (b.trans (min_le_left _ _)) x hx
      · exact g₃ δ a (b.trans (min_le_right _ _)) x hx
    · intro x hx
      let s := max 0 (x-(r:ℝ)/4)
      obtain ⟨d,h₁,h₂,h₃⟩ := one s (le_max_left _ _)
      refine ⟨Ioo (x-(r:ℝ)/4) (x+(r:ℝ)/4),mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith)),d,h₁,h₂,fun δ a b t ht ht0 => ?_⟩
      have hst : s ≤ t := max_le ht0 ht.1.le
      refine h₃ δ a b t hst ?_
      have hv : volume.restrict (Ioi (0:ℝ)) (Ioc s t) < η := by
        refine (Measure.restrict_apply_le _ _).trans_lt ?_
        rw [Real.volume_Ioc]
        refine lt_of_le_of_lt ?_ hrη
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have : x-(r:ℝ)/4 ≤ s := le_max_right _ _
        linarith [ht.2]
      have h₄ := (hshort _ hv).le
      rwa [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (fun (y : ℝ) (hy : y ∈ Ioc s t) =>
        (le_max_left (0:ℝ) _).trans_lt hy.1)] at h₄
  obtain ⟨d,h₁,h₂,h₃⟩ := hcompact
  obtain ⟨e,g₁,g₂,g₃⟩ := one T₀ (Nat.cast_nonneg T₀)
  refine ⟨min d e,lt_min h₁ g₁,(min_le_left _ _).trans h₂,fun δ a b t ht => ?_⟩
  rcases le_total t T₀ with hc|hc
  · exact h₃ δ a (b.trans (min_le_left _ _)) t ⟨ht,hc⟩ ht
  · exact g₃ δ a (b.trans (min_le_right _ _)) t hc ((lintegral_mono_set Ioc_subset_Ioi_self).trans hT₀)

end Tail

end Kinetic
end
