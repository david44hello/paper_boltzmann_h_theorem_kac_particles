module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTimesTurn
public import Kinetic.KacDens
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {γ T : ℝ} {b : ℝ → ℝ} {f : Path} {G : Set ℝ}

/-- The flux of a tested solution is absolutely integrable when the production is finite. -/
theorem flux_integrable (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hf : EnergyBound f T)
    (hfin : total (productionB (power γ b) ∘ f) 0 T < ⊤) {φ : Density} (hφ : IsTest φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (fun p : ℝ × Collision => naturalFlux (power γ b) f p.1 p.2 * jump φ p.2)
      ((volume.restrict (Ioc s t)).prod collisionLaw) ∧
    IntegrableOn (fun τ => pairingB γ b φ (f τ)) (Ioc s t) := by
  let := collision_sigma_finite
  obtain ⟨M,hM⟩ := hf.2.2.2
  have hft (r) (hr : r ∈ Icc 0 T) : Tame M (fun _ => M) (f r) := tame_trivial (hf.2.2.1 r hr) (hM r hr)
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  obtain ⟨w,hw,hall⟩ := whole_weight hl hu hb hφ M (fun _ => M)
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb.1 hf.2.1
  have hm : Measurable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2) :=
    (hr.mul (hx.sub hy)).mul ((Transport.jump_meas hφ).comp measurable_snd)
  have hDm : AEMeasurable (productionB (power γ b) ∘ f) (volume.restrict (Ioc 0 T)) :=
    (productionB_meas hb.1 hf.2.1).aemeasurable
  have hD₀ : IntegrableOn (fun r => (productionB (power γ b) (f r)).toReal) (Ioc 0 T) :=
    integrable_toReal_of_lintegral_ne_top hDm hfin.ne
  have hD : IntegrableOn (fun r => (productionB (power γ b) (f r)).toReal) (Ioc s t) :=
    hD₀.mono_set hsub
  have hslice : ∀ᵐ r ∂volume.restrict (Ioc s t), Integrable (fluxDensity γ b φ (f r)) collisionLaw ∧
      (∫ z, |fluxDensity γ b φ (f r) z| ∂collisionLaw) ≤
        2 * Real.sqrt w * Real.sqrt (productionB (power γ b) (f r)).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hDm hfin.ne),
      ae_restrict_mem measurableSet_Ioc] with r h₁ h₂
    have ht := hft r (Ioc_subset_Icc_self (hsub h₂))
    have := flux_bound hb.1 hφ MeasurableSet.univ ht.adm h₁ hw (hall _ ht)
    simpa only [indicator_univ,one_mul] using this
  have hi : Integrable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2)
      ((volume.restrict (Ioc s t)).prod collisionLaw) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hslice.mono fun r h => h.1,?_⟩
    refine ((root_int hD).const_mul (2 * Real.sqrt w)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right' (ν := collisionLaw)).aestronglyMeasurable
      (hslice.mono fun r h => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h.2
  exact ⟨hi,hi.integral_prod_left.div_const 4⟩

/-- The entropy of a solution that is only known at good times. -/
theorem good_bound (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hf : EnergyBound f T)
    (hfin : total (productionB (power γ b) ∘ f) 0 T < ⊤)
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G) (h0 : 0 ∈ G) (hE : EntropyFinite (f 0))
    (hw : ∀ s ∈ G, ∀ t ∈ G, 0 ≤ s → s < t → t ≤ T → ∀ φ, IsTest φ →
      (∫ v, φ v * (f t v - f s v)) = ∫ τ in Ioc s t, pairingB γ b φ (f τ)) :
    ∃ C, ∀ t ∈ G, 0 ≤ t → t ≤ T → EntropyFinite (f t) ∧ entropy (f t) ≤ C := by
  obtain ⟨a,rfl⟩ : ∃ a, γ = -a := ⟨-γ,by ring⟩
  have ha : 0 < a := by linarith
  have ha' : a ≤ 4 := by linarith
  let U := naturalFlux (power (-a) b) f
  have hUm : Measurable (Function.uncurry U) := natural_measurable hb.1 hf.2.1
  obtain ⟨hs,hp⟩ := sqrt_budget hfin
  have hact (t : ℝ) (ht : t ∈ Ioc 0 T) :
      actionB (power (-a) b) (f t) (U t) = productionB (power (-a) b) (f t) :=
    action_naturalFlux _ f t (hf.2.2.1 t ⟨ht.1.le, ht.2⟩).2.1
  have h : Rough a b f U T := by
    refine ⟨hf,hUm,lt_of_eq_of_lt ?_ hs⟩
    unfold total
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hact t ht]
    rfl
  have hx : CrossFinite (power (-a) b) f U T := by
    unfold CrossFinite actionPath
    refine lt_of_eq_of_lt ?_ hp
    unfold total
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hact t ht]
    rfl
  obtain ⟨c,V,hc,hc',hv,hpr⟩ := h.prepare hb
  obtain ⟨A⟩ := angle_factor hc.1 hc'
  obtain ⟨μ,hm⟩ := A.good.mixture
  letI := hm.finite
  let P := A.system hm a hv
  have hcmp : P.compares f U b T := A.compares hm hv hf hpr
  have htr : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ := by
    filter_upwards [hpr,h.active hb] with τ hτ hi
    exact A.transfer hm hv hc hf.2.1 hτ hi
  refine P.good_entropies ha ha' hb h hx hcmp (G := G) ?_ hG h0 hE
  intro s hsG t htG hs' hst ht φ hφ
  letI := collision_sigma_finite
  have hi := (flux_integrable hl hu hb hf hfin hφ hs' ht).1
  have hj := P.flow_integrable ha ha' hf hs' ht (P.active_rough hb h hcmp hs' ht)
    (P.motion_rough hb h hcmp hs' ht)
  obtain ⟨M,hM,h₁,h₂⟩ := compact_test_bound hφ
  have hj : Integrable (P.testFlow φ) (TurnSystem.testMeasure (spinLaw μ) s t) :=
    (hj.norm.const_mul M).mono' (P.flow_measurable hφ.1.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ (P.test_bound hφ.1 hM h₁ h₂))
  unfold TurnSystem.testMeasure at hj ⊢
  rw [hw s hsG t htG hs' hst ht φ hφ,integral_prod _ hj,integral_prod _ hj.integral_prod_left,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs' ht) htr] with τ hiτ hxτ
  obtain ⟨hJ,hEq⟩ := hxτ _ (Transport.jump_meas hφ) (jump_reverse φ) hiτ
  have e : pairingB (-a) b φ (f τ) = (∫ z, U τ z * jump φ z ∂collisionLaw) / 4 := rfl
  rw [e,← hEq,integral_prod _ hJ]
  have hR : P.R = spin := rfl
  simp only [TurnSystem.testFlow,hR,spin_jump,testDifference]

theorem state_law {f₀ : Density} (h0 : ProbState f₀) : (densityLaw f₀) ≪ volume :=
  withDensity_absolutelyContinuous _ _

variable {f₀ : Density} {X : ℝ → Cloud} {E : ℝ}

/-- Two clouds with the same averages of the tests are equal. -/
theorem cloud_ext {μ ν : Cloud} (h : ∀ φ, IsTest φ → avg φ μ = avg φ ν) : μ = ν := by
  have := cloud_tendsto (μ := fun _ => μ) (ν := ν) (fun φ hφ => by
    rw [h φ hφ]
    exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- What the lemma on the good times uses about one equation, with the production `D` and the
tested right side `Q`. -/
structure Repairs (D : Dissipation) (Q : Density → Density → ℝ) : Prop where
  integrable : ∀ (f : Path) (T : ℝ), EnergyBound f T → total (D ∘ f) 0 T < ⊤ → ∀ φ, IsTest φ →
    IntegrableOn (fun τ => Q φ (f τ)) (Ioc 0 T)
  bounded : ∀ (f : Path) (T : ℝ) (G : Set ℝ), EnergyBound f T → total (D ∘ f) 0 T < ⊤ →
    (∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G) → 0 ∈ G → EntropyFinite (f 0) →
    (∀ s ∈ G, ∀ t ∈ G, 0 ≤ s → s < t → t ≤ T → ∀ φ, IsTest φ →
      (∫ v, φ v * (f t v - f s v)) = ∫ τ in Ioc s t, Q φ (f τ)) →
    ∃ C, ∀ t ∈ G, 0 ≤ t → t ≤ T → EntropyFinite (f t) ∧ entropy (f t) ≤ C

/-- Lemma 11.2 for both equations. A curve of clouds that has densities at almost all times, a bounded
energy and a finite production, and satisfies the tested equation, has a density at each time. -/
theorem good_core {D : Dissipation} {Q : Density → Density → ℝ} (hDQ : Repairs D Q) (h0 : ProbState f₀)
    (hX : Measurable X) (h00 : (X 0 : Measure Vel) = densityLaw f₀)
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ici 0), (X t : Measure Vel) ≪ volume)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, D (dens (X t))) < ⊤)
    (hw : ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t →
      avg φ (X t) - avg φ (X s) = ∫ τ in Ioc s t, Q φ (dens (X τ))) :
    (∀ t ≥ 0, (X t : Measure Vel) ≪ volume) ∧ fromData f₀ (fun t => dens (X t)) ∧ ∀ T > 0,
      EnergyBound (fun t => dens (X t)) T ∧ EntropyFinite (dens (X 0)) ∧
      total (D ∘ fun t => dens (X t)) 0 T < ⊤ ∧ Evolves Q (fun t => dens (X t)) T := by
  let E' := max E 0
  have hE' : 0 ≤ E' := le_max_right _ _
  have hwt (t) (ht : 0 ≤ t) : warmth (X t) < ⊤ := (hE t ht).trans_lt ENNReal.ofReal_lt_top
  have hwE (t) (ht : 0 ≤ t) : (warmth (X t)).toReal ≤ E' := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE t ht)
    rw [ENNReal.toReal_ofReal'] at this
    exact this
  have hdm : Measurable (Function.uncurry fun t => dens (X t)) :=
    dens_meas.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  have hac0 : (X 0 : Measure Vel) ≪ volume := by
    rw [h00]
    exact state_law h0
  have hd0 : dens (X 0) =ᵐ[volume] f₀ := dens_of h0.1.1 h0.1.2.1 h00
  -- a measurable set of good times
  obtain ⟨N,hNs,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hac)
  let G : Set ℝ := (Ici 0 ∩ Nᶜ) ∪ {0}
  have hGm : MeasurableSet G := (measurableSet_Ici.inter hNm.compl).union (measurableSet_singleton 0)
  have hG0 : (0:ℝ) ∈ G := Or.inr rfl
  have hGnn (t) (ht : t ∈ G) : 0 ≤ t := by
    rcases ht with h|h
    · exact h.1
    · exact (show t = 0 from h).ge
  have hGac (t) (ht : t ∈ G) : (X t : Measure Vel) ≪ volume := by
    rcases ht with h|h
    · by_contra hn
      exact h.2 (hNs hn)
    · rw [show t = 0 from h]
      exact hac0
  have hGae : ∀ᵐ t ∂volume.restrict (Ici 0), t ∈ G := by
    have : ∀ᵐ t ∂volume.restrict (Ici 0), t ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
    filter_upwards [this,ae_restrict_mem measurableSet_Ici] with t h₁ h₂
    exact Or.inl ⟨h₂,h₁⟩
  classical
  let g : Path := fun t => if t ∈ G then dens (X t) else f₀
  have hgG (t) (ht : t ∈ G) : g t = dens (X t) := if_pos ht
  have hgm : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = fun p : ℝ × Vel => if p.1 ∈ G then dens (X p.1) p.2 else f₀ p.2 := by
      funext p
      simp only [Function.uncurry,g]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (hGm.preimage measurable_fst) hdm (h0.1.1.comp measurable_snd)
  have hstate (t) (ht : t ∈ G) := dens_state (hGac t ht) (hwt t (hGnn t ht))
  let M := 1 + E' + (mass f₀ + energy f₀)
  have hM0 : 0 ≤ mass f₀ + energy f₀ := add_nonneg (mass_nn h0.1) (energy_nn h0.1)
  have hgM (t) (ht : 0 ≤ t) : Admissible (g t) ∧ mass (g t) + energy (g t) ≤ M := by
    by_cases h : t ∈ G
    · obtain ⟨h₁,h₂,h₃⟩ := hstate t h
      rw [hgG t h]
      refine ⟨h₁,?_⟩
      rw [h₂,h₃]
      have := hwE t ht
      simp only [M]
      linarith
    · rw [show g t = f₀ from if_neg h]
      refine ⟨h0.1,?_⟩
      simp only [M]
      linarith
  have hgae (T : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ G :=
    ae_restrict_of_ae_restrict_of_subset (fun t ht => ht.1.le) hGae
  have hgfin (T : ℝ) (hT : 0 < T) : total (D ∘ g) 0 T < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (hD T hT)
    filter_upwards [hgae T] with t ht
    simp only [Function.comp_apply,hgG t ht]
  have hgb (T : ℝ) (hT : 0 < T) : EnergyBound g T :=
    ⟨hT,hgm,fun t ht => (hgM t ht.1).1,M,fun t ht => (hgM t ht.1).2⟩
  have hgw (s : ℝ) (hs : s ∈ G) (t : ℝ) (ht : t ∈ G) (hst : s < t) (φ : Density) (hφ : IsTest φ) :
      (∫ v, φ v * (g t v - g s v)) = ∫ τ in Ioc s t, Q φ (g τ) := by
    have h₁ : (∫ τ in Ioc s t, Q φ (g τ)) = ∫ τ in Ioc s t, Q φ (dens (X τ)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (hGnn s hs) le_rfl) (hgae t)]
        with τ hτ
      simp only [hgG τ hτ]
    rw [h₁,← hw φ hφ s t (hGnn s hs) hst,hgG t ht,hgG s hs,avg_dens (hGac t ht),avg_dens (hGac s hs)]
    exact test_difference hφ (hstate t ht).1.2.2.1 (hstate s hs).1.2.2.1
  have hE0 : EntropyFinite (g 0) := by
    rw [hgG 0 hG0]
    exact (integrable_congr (hd0.mono fun v hv => by simp only [hv])).mpr h0.2.2
  -- the density at every time
  have hall (T : ℝ) (hT : 0 < T) : ∃ C, ∀ t, 0 ≤ t → t < T → (X t : Measure Vel) ≪ volume ∧
      EntropyFinite (dens (X t)) ∧ entropy (dens (X t)) ≤ C := by
    have hGT : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G :=
      ae_restrict_of_ae_restrict_of_subset (fun t ht => ht.1) hGae
    obtain ⟨C,hC⟩ := hDQ.bounded g T G (hgb T hT) (hgfin T hT) hGT hG0 hE0
      (fun s hs t ht _ hst _ φ hφ => hgw s hs t ht hst φ hφ)
    refine ⟨C,fun t ht0 htT => ?_⟩
    -- good times that tend to t
    have hpick (k : ℕ) : ∃ r ∈ G, t < r ∧ r ≤ T ∧ r < t + ((k:ℝ)+1)⁻¹ := by
      let r₁ := min T (t + ((k:ℝ)+1)⁻¹)
      have hr₁ : t < r₁ := lt_min htT (by linarith [show (0:ℝ) < ((k:ℝ)+1)⁻¹ by positivity])
      have hne : (volume.restrict (Ioo t r₁)) ≠ 0 := by
        intro h
        have := congrArg (fun m => m univ) h
        simp only [Measure.restrict_apply_univ,Real.volume_Ioo,Measure.coe_zero,Pi.zero_apply,
          ENNReal.ofReal_eq_zero] at this
        linarith
      have := NeZero.mk hne
      have h₁ : ∀ᵐ r ∂volume.restrict (Ioo t r₁), r ∈ G :=
        ae_restrict_of_ae_restrict_of_subset (fun r hr => ht0.trans hr.1.le) hGae
      obtain ⟨r,hr,hr'⟩ := (h₁.and (ae_restrict_mem measurableSet_Ioo)).exists
      exact ⟨r,hr,hr'.1,hr'.2.le.trans (min_le_left _ _),hr'.2.trans_le (min_le_right _ _)⟩
    choose r hrG hrt hrT hrk using hpick
    have hrl : Tendsto r atTop (𝓝 t) := by
      have h₁ : Tendsto (fun k : ℕ => t + ((k:ℝ)+1)⁻¹) atTop (𝓝 t) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
        simpa only [one_div,add_zero] using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun k => (hrt k).le)
        (fun k => (hrk k).le)
    have hκ := entropyLevel_limit M C
    have htame (k) : Tame M (entropyLevel M C) (dens (X (r k))) := by
      have h₁ := hgM (r k) (hGnn _ (hrG k))
      have h₂ := hC (r k) (hrG k) (hGnn _ (hrG k)) (hrT k)
      rw [hgG _ (hrG k)] at h₁ h₂
      exact tame_of_entropy h₁.1 h₁.2 h₂.1 h₂.2
    have hint (φ : Density) (hφ : IsTest φ) :
        IntegrableOn (fun τ => Q φ (dens (X τ))) (Ioc 0 T) := by
      refine (hDQ.integrable g T (hgb T hT) (hgfin T hT) φ hφ).congr ?_
      filter_upwards [hgae T] with τ hτ
      simp only [hgG τ hτ]
    have hlim (φ : Density) (hφ : IsTest φ) :
        Tendsto (fun k => avg φ (X (r k))) atTop (𝓝 (avg φ (X t))) := by
      have h₁ : ContinuousOn (fun x => ∫ τ in Ioc 0 x, Q φ (dens (X τ))) (Icc 0 T) :=
        intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr (hint φ hφ))
      have h₂ : Tendsto (fun k => ∫ τ in Ioc 0 (r k), Q φ (dens (X τ))) atTop
          (𝓝 (∫ τ in Ioc 0 t, Q φ (dens (X τ)))) :=
        (h₁ t ⟨ht0,htT.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hrl,Eventually.of_forall fun k => ⟨ht0.trans (hrt k).le,hrT k⟩⟩)
      have he (x : ℝ) (hx : 0 ≤ x) : avg φ (X x) = avg φ (X 0) +
          ∫ τ in Ioc 0 x, Q φ (dens (X τ)) := by
        rcases hx.eq_or_lt with h|h
        · subst x
          simp
        · rw [← hw φ hφ 0 x le_rfl h]
          ring
      rw [he t ht0]
      exact (h₂.const_add _).congr fun k => (he _ (ht0.trans (hrt k).le)).symm
    have hrac (k) := hGac (r k) (hrG k)
    obtain ⟨u,huT,huw⟩ := weak_exists hκ htame (fun φ hφ => ⟨avg φ (X t),
      (hlim φ hφ).congr fun k => avg_dens (hrac k) φ⟩)
    have hm1 : mass u = 1 := by
      refine tendsto_nhds_unique (mass_limit huw) ?_
      exact tendsto_const_nhds.congr fun k => ((hstate (r k) (hrG k)).2.1).symm
    have hprob : IsProbabilityMeasure (densityLaw u) := by
      constructor
      rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal huT.adm.2.2.1 (ae_of_all _ huT.adm.2.1)]
      change ENNReal.ofReal (mass u) = 1
      rw [hm1,ENNReal.ofReal_one]
    let ν : Cloud := ⟨densityLaw u,hprob⟩
    have hν : (ν : Measure Vel) = densityLaw u := rfl
    have hνac : (ν : Measure Vel) ≪ volume := by
      rw [hν]
      exact withDensity_absolutelyContinuous _ _
    have hνu : dens ν =ᵐ[volume] u := dens_of huT.adm.1 huT.adm.2.1 hν
    have hXν : X t = ν := by
      refine cloud_ext fun φ hφ => tendsto_nhds_unique (hlim φ hφ) ?_
      have h₁ : avg φ ν = ∫ v, φ v * u v := by
        rw [avg_dens hνac]
        exact integral_congr_ae (hνu.mono fun v hv => by simp only [hv])
      rw [h₁]
      exact (huw φ (test_measurable hφ) (test_bound hφ)).congr fun k => (avg_dens (hrac k) φ).symm
    obtain ⟨hf₁,hf₂⟩ := entropy_lower hκ htame huT huw (C := C) (fun k => by
      have := (hC (r k) (hrG k) (hGnn _ (hrG k)) (hrT k)).1
      rwa [hgG _ (hrG k)] at this) (fun k => by
      have := (hC (r k) (hrG k) (hGnn _ (hrG k)) (hrT k)).2
      rwa [hgG _ (hrG k)] at this)
    rw [hXν]
    refine ⟨hνac,?_,?_⟩
    · exact (integrable_congr (hνu.mono fun v hv => by simp only [hv])).mpr hf₁
    · refine le_of_eq_of_le (integral_congr_ae (hνu.mono fun v hv => ?_)) hf₂
      simp only [hv]
  have hdens (t : ℝ) (ht : 0 ≤ t) : (X t : Measure Vel) ≪ volume := by
    obtain ⟨C,hC⟩ := hall (t+1) (by linarith)
    exact (hC t ht (by linarith)).1
  refine ⟨hdens,hd0,fun T hT => ?_⟩
  have hs (t) (ht : 0 ≤ t) := dens_state (hdens t ht) (hwt t ht)
  have hsM (t) (ht : 0 ≤ t) : mass (dens (X t)) + energy (dens (X t)) ≤ 1 + E' := by
    rw [(hs t ht).2.1,(hs t ht).2.2]
    linarith [hwE t ht]
  have hbd : EnergyBound (fun t => dens (X t)) T :=
    ⟨hT,hdm,fun t ht => (hs t ht.1).1,1+E',fun t ht => hsM t ht.1⟩
  have hfin : total (D ∘ fun t => dens (X t)) 0 T < ⊤ := hD T hT
  refine ⟨hbd,?_,hfin,?_⟩
  · have := hE0
    rwa [hgG 0 hG0] at this
  · intro φ hφ s t hs₁ hst ht
    refine ⟨(hDQ.integrable _ T hbd hfin φ hφ).mono_set (Ioc_subset_Ioc hs₁ ht),?_⟩
    rw [← hw φ hφ s t hs₁ hst,avg_dens (hdens t (hs₁.trans hst.le)),avg_dens (hdens s hs₁)]
    exact test_difference hφ (hs t (hs₁.trans hst.le)).1.2.2.1 (hs s hs₁).1.2.2.1

/-- The Boltzmann equation has the properties that the lemma uses. -/
theorem repairs_boltzmann (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) :
    Repairs (productionB (power γ b)) (pairingB γ b) :=
  ⟨fun _ _ hf hfin _ hφ => (flux_integrable hl hu hb hf hfin hφ le_rfl le_rfl).2,
    fun _ _ _ hf hfin hG h0 hE hw => good_bound hl hu hb hf hfin hG h0 hE hw⟩

/-- Lemma 11.2. A curve of clouds that has densities at almost all times, a bounded energy and
a finite production, and satisfies the tested equation, is an H-solution. -/
theorem good_times (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (h0 : ProbState f₀)
    (hX : Measurable X) (h00 : (X 0 : Measure Vel) = densityLaw f₀)
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ici 0), (X t : Measure Vel) ≪ volume)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, productionB (power γ b) (dens (X t))) < ⊤)
    (hw : ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t →
      avg φ (X t) - avg φ (X s) = ∫ τ in Ioc s t, pairingB γ b φ (dens (X τ))) :
    (∀ t ≥ 0, (X t : Measure Vel) ≪ volume) ∧ globalB (power γ b) f₀ (fun t => dens (X t)) := by
  obtain ⟨h₁,h₂,h₃⟩ := good_core (repairs_boltzmann hl hu hb) h0 hX h00 hE hac hD hw
  refine ⟨h₁,h₂,fun T hT => ?_⟩
  obtain ⟨hbd,he,hfin,hev⟩ := h₃ T hT
  obtain ⟨M,hM⟩ := hbd.2.2.2
  exact ⟨hbd,he,hfin,continuity_of_evolves hl hu hb hbd.2.1 (M := M) (κ := fun _ => M)
    (fun t ht => tame_trivial (hbd.2.2.1 t ht) (hM t ht)) hfin hev⟩

end Kinetic.Kac
end
