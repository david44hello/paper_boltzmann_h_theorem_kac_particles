module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPrintedEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

/-! ### Measurability -/

/-- The integral up to a variable time is measurable, whatever the function is. -/
theorem primitive_meas (g : ℝ → ℝ) : Measurable (fun t => ∫ τ in Ioc (0:ℝ) t, g τ) := by
  classical
  let J (t : ℝ) := ∫ τ in Ioc (0:ℝ) t, g τ
  let A : Set ℝ := {t | IntegrableOn g (Ioc 0 t)}
  have hdown (x : ℝ) (hx : x ∈ A) (y : ℝ) (hy : y ≤ x) : y ∈ A := IntegrableOn.mono_set hx (Ioc_subset_Ioc le_rfl hy)
  have hord : A.OrdConnected := ⟨fun x _ y hy z hz => hdown y hy z hz.2⟩
  have hA : MeasurableSet A := hord.measurableSet
  have h0 : (0:ℝ) ∈ A := by simp [A]
  have hmaxA (x : ℝ) (hx : x ∈ A) : max x 0 ∈ A := by
    rcases max_choice x 0 with h | h <;> rw [h]
    · exact hx
    · exact h0
  have hJmax (x : ℝ) : J x = J (max x 0) := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h]
    · simp only [J]
      rw [max_eq_right h,Ioc_eq_empty (not_lt.mpr h),Ioc_self]
  have hc : ContinuousOn J A := by
    intro t ht
    obtain ⟨T,hT,htT,hnear⟩ : ∃ T ∈ A, max t 0 ≤ T ∧ Iic T ∈ 𝓝[A] t := by
      by_cases hmax : ∃ x ∈ A, t < x
      · obtain ⟨x,hx,htx⟩ := hmax
        exact ⟨max x 0,hmaxA x hx,max_le_max_right _ htx.le,mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (Iio_mem_nhds htx) fun y hy => (le_of_lt hy).trans (le_max_left _ _))⟩
      · refine ⟨max t 0,hmaxA t ht,le_rfl,mem_of_superset self_mem_nhdsWithin fun y hy => ?_⟩
        exact (not_lt.mp fun h => hmax ⟨y,hy,h⟩).trans (le_max_left _ _)
    have h₁ : ContinuousOn J (Icc 0 T) :=
      intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hT)
    have h₂ : ContinuousWithinAt (fun x => J (max x 0)) (A ∩ Iic T) t := by
      refine ContinuousWithinAt.comp (g := J) (f := fun x => max x 0) (t := Icc 0 T) (h₁ _ ⟨le_max_right _ _,htT⟩)
        (continuous_id.max continuous_const).continuousWithinAt fun x hx => ⟨le_max_right _ _,max_le hx.2 ((le_max_right _ _).trans htT)⟩
    have h₃ := h₂.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnear)
    exact h₃.congr (fun x _ => hJmax x) (hJmax t)
  have he : J = A.piecewise J fun _ => 0 := by
    funext t
    by_cases h : t ∈ A
    · rw [piecewise_eq_of_mem _ _ _ h]
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact integral_undef h
  change Measurable J
  rw [he]
  exact hc.measurable_piecewise continuousOn_const hA

/-- A curve of probability measures is measurable if the mean values of the tests are. -/
theorem curve_meas {X : ℝ → Cloud} (h : ∀ j, Measurable fun t => Kac.avg (tests j) (X t)) : Measurable X := by
  have hb : (inferInstance : MeasurableSpace Cloud) = MeasurableSpace.comap coords inferInstance := by
    refine (BorelSpace.measurable_eq (α := Cloud)).trans ?_
    rw [coords_inducing.eq_induced,borel_comap,← BorelSpace.measurable_eq (α := ℕ → ℝ)]
  rw [measurable_iff_comap_le]
  refine le_trans (le_of_eq (congrArg (MeasurableSpace.comap X) hb)) ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_pi_iff.mpr h)

/-! ### Lemma 11.2 -/

/-- The kernel can be replaced by one with a finite second angular moment that gives the same production and
the same equation. -/
theorem kernel_finite {γ : ℝ} {b : ℝ → ℝ} (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) : ∃ b', Angular b' ∧ angularMoment b' 2 < ⊤ ∧
    (∀ u : Density, Measurable u → productionB (power γ b') u = productionB (power γ b) u) ∧
    ∀ φ, IsTest φ → ∀ u : Density, Admissible u → productionB (power γ b) u < ⊤ → pairingB γ b' φ u = pairingB γ b φ u := by
  rcases hb.2.2 with hc | hc
  · exact ⟨b,hb,Transport.comparable_finite hc,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  · exact ⟨folded b,folded_angular hb hc,Transport.comparable_finite hc,fun u hm => folded_production hb hm,
      fun φ hφ u ha hD => folded_pairing hl hu hb hφ (tame_trivial ha le_rfl) hD⟩

theorem seed_avg {f : Density} (h : ProbState f) (φ : Density) : Kac.avg φ (seed f h) = ∫ v, φ v * f v :=
  densityLaw_integral h.1.1 h.1.2.1 φ

theorem good_lemma : lemGood := by
  classical
  intro γ b hl hu hb _ G hG0 hGn hG f hf hfin heq
  have hb1 := hb.1
  -- a measurable set of good times
  obtain ⟨N,hNs,hNm,hN0⟩ := exists_measurable_superset_of_null hGn
  let G' : Set ℝ := (Ici 0 ∩ Nᶜ) ∪ {0}
  have hGm : MeasurableSet G' := (measurableSet_Ici.inter hNm.compl).union (measurableSet_singleton 0)
  have h0G : (0:ℝ) ∈ G' := Or.inr rfl
  have hsub : G' ⊆ G := by
    rintro t (⟨h₁,h₂⟩|h)
    · by_contra h₃
      exact h₂ (hNs ⟨h₁,h₃⟩)
    · rw [show t = 0 from h]
      exact hG
  have hae : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), t ∈ G' := by
    have : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), t ∉ N :=
      measure_eq_zero_iff_ae_notMem.mp (le_antisymm ((Measure.restrict_apply_le _ _).trans hN0.le) bot_le)
    filter_upwards [this,ae_restrict_mem measurableSet_Ici] with t h₁ h₂
    exact Or.inl ⟨h₂,h₁⟩
  have haeT (s T : ℝ) (hs : 0 ≤ s) : ∀ᵐ t ∂volume.restrict (Ioc s T), t ∈ G' :=
    ae_restrict_of_ae_restrict_of_subset (fun t ht => hs.trans ht.1.le) hae
  let X (t : ℝ) : Cloud := if h : t ∈ G' then seed (f t) (hf t (hsub h)) else seed (f 0) (hf 0 hG)
  have hXG (t : ℝ) (h : t ∈ G') : X t = seed (f t) (hf t (hsub h)) := dif_pos h
  have hX0 : X 0 = seed (f 0) (hf 0 hG) := hXG 0 h0G
  let J (φ : Density) (t : ℝ) := ∫ τ in Ioc (0:ℝ) t, pairingB γ b φ (f τ)
  have hmean (φ : Density) (hφ : IsTest φ) (t : ℝ) (ht : t ∈ G) : (∫ v, φ v * f t v) = (∫ v, φ v * f 0 v) + J φ t := by
    rcases (show (0:ℝ) ≤ t from hG0 ht).eq_or_lt with h | h
    · rw [← h]
      simp [J]
    · have h₁ := heq 0 hG t ht h φ hφ
      rw [test_difference hφ (hf t ht).1.2.2.1 (hf 0 hG).1.2.2.1] at h₁
      simp only [J]
      linarith
  have hXm : Measurable X := by
    refine curve_meas fun j => ?_
    have e : (fun t => Kac.avg (tests j) (X t)) = fun t => (∫ v, tests j v * f 0 v) + G'.indicator (J (tests j)) t := by
      funext t
      by_cases h : t ∈ G'
      · rw [hXG t h,seed_avg,hmean _ (tests_test j) t (hsub h),indicator_of_mem h]
      · rw [indicator_of_notMem h,add_zero]
        simp only [X,dif_neg h]
        exact seed_avg _ _
    rw [e]
    exact measurable_const.add ((primitive_meas _).indicator hGm)
  -- the densities of this curve
  let g : Path := fun t => dens (X t)
  have hstate (t : ℝ) : ∃ r, ∃ hr : ProbState (f r), X t = seed (f r) hr := by
    by_cases h : t ∈ G'
    · exact ⟨t,_,hXG t h⟩
    · exact ⟨0,hf 0 hG,dif_neg h⟩
  have hXac (t : ℝ) : (X t : Measure Vel) ≪ volume := by
    obtain ⟨r,hr,h⟩ := hstate t
    rw [h]
    exact state_law hr
  have hXw (t : ℝ) : warmth (X t) < ⊤ := by
    obtain ⟨r,hr,h⟩ := hstate t
    have : warmth (seed (f r) hr) = ENNReal.ofReal (energy (f r)) := warmth_density hr.1 (densityLaw_prob hr.1 hr.2.1)
    rw [h,this]
    exact ENNReal.ofReal_lt_top
  have hg (t : ℝ) := dens_state (hXac t) (hXw t)
  have hgf (t : ℝ) (ht : t ∈ G') : g t =ᵐ[volume] f t := by
    have h := hf t (hsub ht)
    exact dens_of h.1.1 h.1.2.1 (by rw [hXG t ht]; rfl)
  have hgm : Measurable (Function.uncurry g) := dens_meas.comp ((hXm.comp measurable_fst).prodMk measurable_snd)
  have hprod (T : ℝ) : (∫⁻ τ in Ioc 0 T, productionB (power γ b) (g τ)) < ⊤ := by
    rcases le_or_gt T 0 with h | h
    · rw [Ioc_eq_empty (not_lt.mpr h)]
      simp
    · refine lt_of_le_of_lt ?_ (hfin T h)
      refine lintegral_mono_ae ?_
      filter_upwards [haeT 0 T le_rfl] with τ hτ
      rw [productionB_same γ b (hgf τ hτ)]
      exact le_self_add
  have hen (T : ℝ) (hT : 0 < T) : (∫⁻ τ in Ioc 0 T, ENNReal.ofReal (energy (g τ))) < ⊤ := by
    refine lt_of_le_of_lt ?_ (hfin T hT)
    refine lintegral_mono_ae ?_
    filter_upwards [haeT 0 T le_rfl] with τ hτ
    have : energy (g τ) = energy (f τ) := integral_congr_ae ((hgf τ hτ).mono fun v hv => by simp only [hv])
    rw [this]
    exact le_add_self
  let S (φ : Density) (τ : ℝ) := pairingB γ b φ (g τ)
  have hSJ (φ : Density) (t : ℝ) : J φ t = ∫ τ in Ioc 0 t, S φ τ := by
    refine integral_congr_ae ?_
    filter_upwards [haeT 0 t le_rfl] with τ hτ
    exact (pairingB_same γ b φ (hgf τ hτ)).symm
  -- the energy is constant
  have hconst (t : ℝ) : energy (g t) = energy (g 0) := by
    have hG' (t : ℝ) (ht : t ∈ G') : energy (g t) = energy (g 0) := by
      rcases (show (0:ℝ) ≤ t from hG0 (hsub ht)).eq_or_lt with h | h
      · rw [← h]
      · obtain ⟨b',hb',hfb,hpb,hqb⟩ := kernel_finite hl hu hb
        have hL : Loose γ b' g 0 t := ⟨hgm,fun τ => (hg τ).1,fun τ => (hg τ).2.1,hen t h,by
          simp_rw [fun τ => hpb (g τ) (hg τ).1.1]
          exact hprod t⟩
        refine (hL.moments hl hu hb'.1 hb'.2.1 hfb fun φ hφ => ?_).2.2
        have e : (∫ τ in Ioc 0 t, pairingB γ b' φ (g τ)) = ∫ τ in Ioc 0 t, S φ τ := by
          have hDm : Measurable (fun τ => productionB (power γ b) (g τ)) := (production_cloud γ hb1).comp hXm
          refine integral_congr_ae ?_
          filter_upwards [ae_lt_top hDm (hprod t).ne] with τ hτ
          exact hqb φ hφ (g τ) (hg τ).1 hτ
        rw [e,← hSJ]
        have h₁ := hmean φ hφ t (hsub ht)
        rw [test_difference hφ (hg t).1.2.2.1 (hg 0).1.2.2.1,
          integral_congr_ae ((hgf t ht).mono fun v hv => by simp only [hv] : (fun v => φ v * g t v) =ᵐ[volume] fun v => φ v * f t v),
          integral_congr_ae ((hgf 0 h0G).mono fun v hv => by simp only [hv] : (fun v => φ v * g 0 v) =ᵐ[volume] fun v => φ v * f 0 v)]
        linarith
    by_cases h : t ∈ G'
    · exact hG' t h
    · have : X t = X 0 := by rw [hX0]; exact dif_neg h
      simp only [g,this]
  let E := energy (g 0)
  have hwarm (t : ℝ) : warmth (X t) ≤ ENNReal.ofReal E := by
    have h₁ := (hg t).2.2
    rw [show energy (dens (X t)) = E from hconst t] at h₁
    rw [h₁,ENNReal.ofReal_toReal (hXw t).ne]
  -- the right sides are integrable
  have hpm := production_cloud γ hb1
  have hDm : Measurable (fun τ => productionB (power γ b) (g τ)) := hpm.comp hXm
  have hSi (φ : Density) (hφ : IsTest φ) (T : ℝ) : IntegrableOn (S φ) (Ioc 0 T) := by
    obtain ⟨A,hA,h⟩ := slow_bound hl hu hb hφ E
    have hDi : IntegrableOn (fun τ => (productionB (power γ b) (g τ)).toReal) (Ioc 0 T) :=
      integrable_toReal_of_lintegral_ne_top hDm.aemeasurable (hprod T).ne
    refine (((integrable_const (1:ℝ)).add hDi).const_mul A).mono' ((pairing_cloud γ hb1 hφ).comp hXm).aestronglyMeasurable ?_
    filter_upwards [ae_lt_top hDm (hprod T).ne] with τ hτ
    refine (h (X τ) (hXac τ) (hwarm τ) hτ).1.trans (mul_le_mul_of_nonneg_left ?_ hA)
    change Real.sqrt (productionB (power γ b) (g τ)).toReal ≤ 1 + (productionB (power γ b) (g τ)).toReal
    have hn : 0 ≤ (productionB (power γ b) (g τ)).toReal := ENNReal.toReal_nonneg
    nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (productionB (power γ b) (g τ)).toReal,
      sq_nonneg (Real.sqrt (productionB (power γ b) (g τ)).toReal - 1)]
  let K (φ : Density) (t : ℝ) := ∫ τ in Ioc 0 t, S φ τ
  have hXK (φ : Density) (hφ : IsTest φ) (t : ℝ) (ht : t ∈ G') : Kac.avg φ (X t) = Kac.avg φ (X 0) + K φ t := by
    rw [hXG t ht,hX0,seed_avg,seed_avg,hmean φ hφ t (hsub ht),hSJ]
  -- the extension to all times
  have hext (t : ℝ) (ht : 0 ≤ t) : ∃ μ : Cloud, warmth μ ≤ ENNReal.ofReal E ∧ ∀ φ, IsTest φ → Kac.avg φ μ = Kac.avg φ (X 0) + K φ t := by
    have hpick (k : ℕ) : ∃ r ∈ G', t < r ∧ r < t + 1/((k:ℝ)+1) := by
      have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      have hne : volume.restrict (Ioo t (t + 1/((k:ℝ)+1))) ≠ 0 := by
        intro h
        have := congrArg (fun m => m univ) h
        simp only [Measure.restrict_apply_univ,Real.volume_Ioo,Measure.coe_zero,Pi.zero_apply,ENNReal.ofReal_eq_zero] at this
        linarith
      have := NeZero.mk hne
      have h₁ : ∀ᵐ r ∂volume.restrict (Ioo t (t + 1/((k:ℝ)+1))), r ∈ G' :=
        ae_restrict_of_ae_restrict_of_subset (fun r hr => ht.trans hr.1.le) hae
      obtain ⟨r,hr,hr'⟩ := (h₁.and (ae_restrict_mem measurableSet_Ioo)).exists
      exact ⟨r,hr,hr'.1,hr'.2⟩
    choose r hrG hrt hrk using hpick
    have hrl : Tendsto r atTop (𝓝 t) := by
      have h₁ : Tendsto (fun k : ℕ => t + 1/((k:ℝ)+1)) atTop (𝓝 t) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun k => (hrt k).le) fun k => (hrk k).le
    obtain ⟨μ,hμ,p,hp,hlim⟩ := (warm_compact E).tendsto_subseq (x := fun k => X (r k)) fun k => hwarm (r k)
    refine ⟨μ,hμ,fun φ hφ => ?_⟩
    obtain ⟨c,hc⟩ := test_bound hφ
    have l₁ : Tendsto (fun k => Kac.avg φ (X (r (p k)))) atTop (𝓝 (Kac.avg φ μ)) := ((avg_continuous hφ.1.continuous hc).tendsto μ).comp hlim
    have hKc : ContinuousOn (K φ) (Icc 0 (t+1)) :=
      intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr (hSi φ hφ (t+1)))
    have l₂ : Tendsto (fun k => K φ (r (p k))) atTop (𝓝 (K φ t)) := by
      refine (hKc t ⟨ht,by linarith⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hrl.comp hp.tendsto_atTop,Eventually.of_forall fun k => ?_⟩)
      refine ⟨ht.trans (hrt _).le,(hrk _).le.trans ?_⟩
      have : 1/(((p k : ℕ) : ℝ)+1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (p k)]
      linarith
    exact tendsto_nhds_unique l₁ ((l₂.const_add _).congr fun k => (hXK φ hφ _ (hrG _)).symm)
  choose! Y hYw hYK using hext
  let Z (t : ℝ) : Cloud := if 0 ≤ t then Y t else X 0
  have hZ (t : ℝ) (ht : 0 ≤ t) : Z t = Y t := if_pos ht
  have hZK (φ : Density) (hφ : IsTest φ) (t : ℝ) (ht : 0 ≤ t) : Kac.avg φ (Z t) = Kac.avg φ (X 0) + K φ t := by
    rw [hZ t ht]
    exact hYK t ht φ hφ
  have hZX (t : ℝ) (ht : t ∈ G') : Z t = X t :=
    cloud_ext fun φ hφ => by rw [hZK φ hφ t (hG0 (hsub ht)),hXK φ hφ t ht]
  have hZm : Measurable Z := by
    refine curve_meas fun j => ?_
    have e : (fun t => Kac.avg (tests j) (Z t)) = fun t => Kac.avg (tests j) (X 0) + K (tests j) t := by
      funext t
      rcases le_or_gt 0 t with h | h
      · exact hZK _ (tests_test j) t h
      · have h₁ : Z t = X 0 := if_neg (not_le.mpr h)
        rw [h₁]
        simp only [K]
        rw [Ioc_eq_empty (not_lt.mpr h.le)]
        simp
    rw [e]
    exact measurable_const.add (primitive_meas _)
  have hZae (s T : ℝ) (hs : 0 ≤ s) : ∀ᵐ τ ∂volume.restrict (Ioc s T), dens (Z τ) = g τ := by
    filter_upwards [haeT s T hs] with τ hτ
    rw [hZX τ hτ]
  have hgood := good_times (X := Z) (E := E) (f₀ := f 0) hl hu hb (hf 0 hG) hZm (by rw [hZX 0 h0G,hX0]; rfl)
    (fun t ht => by rw [hZ t ht]; exact hYw t ht) (by
      filter_upwards [hae] with t ht
      rw [hZX t ht]
      exact hXac t) (fun T hT => by
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (hprod T)
      filter_upwards [hZae 0 T le_rfl] with τ hτ
      rw [hτ]) (fun φ hφ s t hs hst => by
      have ht : 0 ≤ t := hs.trans hst.le
      have h₁ : (∫ τ in Ioc s t, pairingB γ b φ (dens (Z τ))) = ∫ τ in Ioc s t, S φ τ := by
        refine integral_congr_ae ?_
        filter_upwards [hZae s t hs] with τ hτ
        rw [hτ]
      have hi := hSi φ hφ t
      have h₂ : K φ t = K φ s + ∫ τ in Ioc s t, S φ τ := by
        simp only [K]
        rw [← Ioc_union_Ioc_eq_Ioc hs hst.le] at hi ⊢
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.left_of_union hi.right_of_union
      rw [h₁,hZK φ hφ t ht,hZK φ hφ s hs,h₂]
      ring)
  refine ⟨fun t => dens (Z t),fun t ht => ?_,hgood.2.2⟩
  have h := hf t ht
  have hZt : Z t = seed (f t) h := by
    refine cloud_ext fun φ hφ => ?_
    rw [hZK φ hφ t (hG0 ht),seed_avg,hmean φ hφ t ht,hX0,seed_avg,hSJ]
  exact dens_of h.1.1 h.1.2.1 (by rw [hZt]; rfl)

end Kinetic.Printed
end
