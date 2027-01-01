module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCurveHalf
public import Kinetic.KacTimes

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kac Kac.Hard

variable {γ κ E C : ℝ} {b : ℝ → ℝ} {f₀ : Density} {X : ℝ → Cloud}

/-- A lower moment is at most one plus a higher moment. -/
theorem curve_gauge_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (μ : Cloud) : gauge p μ ≤ 1 + gauge q μ := by
  have h : gauge p μ ≤ ∫⁻ v, (1 + ENNReal.ofReal (‖v‖ ^ q)) ∂(μ : Measure Vel) := by
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total ‖v‖ 1 with h|h
    · exact (Real.rpow_le_one (norm_nonneg _) h hp).trans (by linarith [Real.rpow_nonneg (norm_nonneg v) q])
    · linarith [Real.rpow_le_rpow_of_exponent_le h hpq]
  refine h.trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const]
  simp [gauge]

theorem curve_gauge_two (μ : Cloud) : gauge 2 μ = warmth μ := by
  unfold gauge warmth
  simp only [Real.rpow_two]

theorem curve_gauge_meas (p : ℝ) : Measurable (gauge p) := by
  have h : Measurable fun v : Vel => ENNReal.ofReal (‖v‖ ^ p) := by fun_prop
  exact (Measure.measurable_lintegral h).comp measurable_subtype_coe

/-- The weak limit of states with bounded energy and entropy is such a state. -/
theorem curve_limit_state {μ : ℕ → Cloud} {ν : Cloud} (hac : ∀ k, (μ k : Measure Vel) ≪ volume)
    (hw : ∀ k, warmth (μ k) ≤ ENNReal.ofReal E) (hf : ∀ k, EntropyFinite (Kac.dens (μ k)))
    (hC : ∀ k, entropy (Kac.dens (μ k)) ≤ C)
    (hl : ∀ φ, IsTest φ → Tendsto (fun k => Kac.avg φ (μ k)) atTop (𝓝 (Kac.avg φ ν))) :
    (ν : Measure Vel) ≪ volume ∧ EntropyFinite (Kac.dens ν) ∧ entropy (Kac.dens ν) ≤ C := by
  let M := 1 + max E 0
  have hst (k) : Admissible (Kac.dens (μ k)) ∧ mass (Kac.dens (μ k)) = 1 ∧ mass (Kac.dens (μ k)) + energy (Kac.dens (μ k)) ≤ M := by
    obtain ⟨h₁,h₂,h₃⟩ := dens_state (hac k) ((hw k).trans_lt ENNReal.ofReal_lt_top)
    refine ⟨h₁,h₂,?_⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw k)
    rw [ENNReal.toReal_ofReal'] at this
    rw [h₂,h₃]
    linarith
  have hκ := entropyLevel_limit M C
  have htame (k) : Tame M (entropyLevel M C) (Kac.dens (μ k)) := tame_of_entropy (hst k).1 (hst k).2.2 (hf k) (hC k)
  obtain ⟨u,huT,huw⟩ := weak_exists hκ htame (fun φ hφ => ⟨Kac.avg φ ν,
    (hl φ hφ).congr fun k => avg_dens (hac k) φ⟩)
  have hm1 : mass u = 1 := by
    refine tendsto_nhds_unique (mass_limit huw) ?_
    exact tendsto_const_nhds.congr fun k => ((hst k).2.1).symm
  have hprob : IsProbabilityMeasure (densityLaw u) := densityLaw_prob huT.adm hm1
  let ν' : Cloud := ⟨densityLaw u,hprob⟩
  have hν : (ν' : Measure Vel) = densityLaw u := rfl
  have hνac : (ν' : Measure Vel) ≪ volume := by
    rw [hν]
    exact withDensity_absolutelyContinuous _ _
  have hνu : Kac.dens ν' =ᵐ[volume] u := dens_of huT.adm.1 huT.adm.2.1 hν
  have hXν : ν = ν' := by
    refine cloud_ext fun φ hφ => tendsto_nhds_unique (hl φ hφ) ?_
    have h₁ : Kac.avg φ ν' = ∫ v, φ v * u v := by
      rw [avg_dens hνac]
      exact integral_congr_ae (hνu.mono fun v hv => by simp only [hv])
    rw [h₁]
    exact (huw φ (test_measurable hφ) (test_bound hφ)).congr fun k => (avg_dens (hac k) φ).symm
  obtain ⟨hf₁,hf₂⟩ := entropy_lower hκ htame huT huw hf hC
  rw [hXν]
  refine ⟨hνac,?_,?_⟩
  · exact (integrable_congr (hνu.mono fun v hv => by simp only [hv])).mpr hf₁
  · refine le_of_eq_of_le (integral_congr_ae (hνu.mono fun v hv => ?_)) hf₂
    simp only [hv]

/-- What is known of one random curve. -/
structure Trail (γ κ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (X : ℝ → Cloud) : Prop where
  meas : Measurable X
  zero : (X 0 : Measure Vel) = densityLaw f₀
  cool : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal (energy f₀)
  ac : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (X t : Measure Vel) ≪ volume
  fine : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), EntropyFinite (Kac.dens (X t))
  prod : (∫⁻ t in Ioi (0:ℝ), productionB (power γ b) (Kac.dens (X t))) < ⊤
  load : ∀ T > 0, (∫⁻ t in Ioc 0 T, gauge (γ+κ) (X t)) < ⊤
  eqn : ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t →
    Kac.avg φ (X t) - Kac.avg φ (X s) = ∫ τ in Ioc s t, pairingB γ b φ (Kac.dens (X τ))
  still : 0 < γ → (∫ v, v ∂(X 1 : Measure Vel)) = momentum f₀
  warm : 0 < γ → warmth (X 1) = ENNReal.ofReal (energy f₀)
  mom : 0 < γ → ∀ q : ℕ, ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, gauge q (X τ)) < ⊤
  often : 0 < γ → ∃ A : ℝ, ∃ᶠ i : ℕ in atTop, (∫⁻ τ in Ioc (i:ℝ) (i+1), gauge 3 (X τ)) ≤ ENNReal.ofReal A

namespace Trail

theorem path_meas (T : Trail γ κ b f₀ X) : Measurable (Function.uncurry fun t => Kac.dens (X t)) :=
  dens_meas.comp ((T.meas.comp measurable_fst).prodMk measurable_snd)

theorem ac_zero (T : Trail γ κ b f₀ X) : (X 0 : Measure Vel) ≪ volume := by
  rw [T.zero]
  exact withDensity_absolutelyContinuous _ _

theorem dens_zero (T : Trail γ κ b f₀ X) (h0 : ProbState f₀) : Kac.dens (X 0) =ᵐ[volume] f₀ :=
  dens_of h0.1.1 h0.1.2.1 T.zero

theorem state (T : Trail γ κ b f₀ X) {t : ℝ} (ht : 0 ≤ t) (h : (X t : Measure Vel) ≪ volume) :
    Admissible (Kac.dens (X t)) ∧ mass (Kac.dens (X t)) = 1 ∧ energy (Kac.dens (X t)) = (warmth (X t)).toReal :=
  dens_state h ((T.cool t ht).trans_lt ENNReal.ofReal_lt_top)

theorem prod_part (T : Trail γ κ b f₀ X) {s t : ℝ} (hs : 0 ≤ s) :
    (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ))) < ⊤ :=
  (lintegral_mono_set (show Ioc s t ⊆ Ioi (0:ℝ) from fun _ hτ => hs.trans_lt hτ.1)).trans_lt T.prod

theorem sub (s t : ℝ) (hs : 0 ≤ s) : Ioc s t ⊆ Ioi (0:ℝ) := fun _ hτ => hs.trans_lt hτ.1

theorem prod_meas (T : Trail γ κ b f₀ X) (hb : Measurable b) : Measurable fun τ => productionB (power γ b) (Kac.dens (X τ)) :=
  productionB_meas (γ := γ) hb T.path_meas

theorem sound (T : Trail γ κ b f₀ X) (hb : Measurable b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Sound γ κ b (fun t => Kac.dens (X t)) s t := by
  have hgm : Measurable fun τ => gauge (γ+κ) (X τ) := (curve_gauge_meas _).comp T.meas
  have hl : (∫⁻ τ in Ioc s t, gauge (γ+κ) (X τ)) < ⊤ :=
    (lintegral_mono_set (Ioc_subset_Ioc hs le_rfl)).trans_lt (T.load t (hs.trans_lt hst))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (sub s t hs) T.ac,
    ae_lt_top (T.prod_meas hb) (T.prod_part (t := t) hs).ne,ae_lt_top hgm hl.ne,
    ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂ h₃ hτ
  obtain ⟨a₁,a₂,_⟩ := T.state (hs.trans hτ.1.le) h₁
  exact ⟨a₁,a₂,h₂,by rwa [← curve_gauge_mom h₁]⟩

theorem budget (T : Trail γ κ b f₀ X) (hb : Measurable b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    (∫⁻ τ in Ioc s t, (productionB (power γ b) (Kac.dens (X τ)) + NoCut.mom (γ+κ) (Kac.dens (X τ)))) < ⊤ := by
  rw [lintegral_add_left (T.prod_meas hb)]
  refine ENNReal.add_lt_top.mpr ⟨T.prod_part hs,?_⟩
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ((lintegral_mono_set (Ioc_subset_Ioc hs le_rfl)).trans_lt (T.load t (hs.trans_lt hst)))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (sub s t hs) T.ac] with τ h
  exact (curve_gauge_mom h _).symm

/-- The moment that the chain rule needs. -/
theorem wide (T : Trail γ κ b f₀ X) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hs' : 0 < s ∨ γ = 0) (hst : s < t) :
    (∫⁻ τ in Ioc s t, gauge (2+γ) (X τ)) < ⊤ := by
  rcases hs' with h|h
  · rcases h0.eq_or_lt with h'|h'
    · refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ => ENNReal.ofReal (energy f₀)) fun τ hτ => ?_).trans_lt ?_
      · rw [← h',add_zero,curve_gauge_two]
        exact T.cool τ (hs.trans hτ.1.le)
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    · refine (lintegral_mono fun τ => curve_gauge_le (by linarith) (by norm_num; linarith : 2+γ ≤ ((3:ℕ):ℝ)) (X τ)).trans_lt ?_
      rw [lintegral_add_left measurable_const,setLIntegral_const]
      refine ENNReal.add_lt_top.mpr ⟨?_,T.mom h' 3 s t h hst⟩
      rw [Real.volume_Ioc,one_mul]
      exact ENNReal.ofReal_lt_top
  · refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ => ENNReal.ofReal (energy f₀)) fun τ hτ => ?_).trans_lt ?_
    · rw [h,add_zero,curve_gauge_two]
      exact T.cool τ (hs.trans hτ.1.le)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

end Trail

/-- The exponent of the kernel. -/
structure Soft (b : ℝ → ℝ) (κ : ℝ) : Prop where
  lo : 0 ≤ κ
  hi : κ < 2
  fin : angularMoment b κ < ⊤
  two : angularMoment b 2 < ⊤

theorem soft_exists (h : Steep γ b) : ∃ κ, Soft b κ := by
  obtain ⟨κ,h₁,h₂,h₃⟩ := h.weak
  refine ⟨κ,h₁,h₂,h₃,?_⟩
  have hle : angularMoment b 2 ≤ ENNReal.ofReal (Real.pi ^ (2-κ)) * angularMoment b κ := by
    unfold angularMoment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a₁ := h.ang.2.1 θ hθ
    have a₂ := (Real.sin_pos_of_mem_Ioo hθ).le
    have a₃ : θ ^ (2:ℝ) ≤ Real.pi ^ (2-κ) * θ ^ κ := by
      have : θ ^ (2:ℝ) = θ ^ (2-κ) * θ ^ κ := by
        rw [← Real.rpow_add hθ.1]
        ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ.1.le hθ.2.le (by linarith)) (Real.rpow_nonneg hθ.1.le _)
    calc b θ * θ ^ (2:ℝ) * Real.sin θ / 2 ≤ b θ * (Real.pi ^ (2-κ) * θ ^ κ) * Real.sin θ / 2 := by gcongr
      _ = _ := by ring
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₃)

namespace Trail

theorem tests_cont (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) {φ : Density} (hφ : IsTest φ) :
    ContinuousOn (fun t => Kac.avg φ (X t)) (Ici 0) := by
  intro t ht
  have ht0 : (0:ℝ) ≤ t := ht
  have hi : IntegrableOn (fun τ => pairingB γ b φ (Kac.dens (X τ))) (Ioc 0 (t+1)) :=
    (curve_flux_joint h.ang hκ.lo hκ.hi.le hκ.fin h.lo T.path_meas (T.sound h.ang.1 le_rfl (by linarith)) (T.budget h.ang.1 le_rfl (by linarith)) hφ).2
  have h₁ : ContinuousOn (fun x => ∫ τ in Ioc 0 x, pairingB γ b φ (Kac.dens (X τ))) (Icc 0 (t+1)) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hi)
  have he : EqOn (fun x => Kac.avg φ (X x)) (fun x => Kac.avg φ (X 0) + ∫ τ in Ioc 0 x, pairingB γ b φ (Kac.dens (X τ))) (Icc 0 (t+1)) := by
    intro x hx
    rcases hx.1.eq_or_lt with h'|h'
    · subst h'
      simp
    · simp only [← T.eqn φ hφ 0 x le_rfl h']
      ring
  have h₂ : ContinuousWithinAt (fun x => Kac.avg φ (X x)) (Icc 0 (t+1)) t :=
    ((continuousOn_const.add h₁).congr he) t ⟨ht0,by linarith⟩
  refine h₂.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

/-- The curve is continuous in the weak topology. -/
theorem continuous (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) : ContinuousOn X (Ici 0) := by
  intro t ht
  refine tendsto_of_seq_tendsto fun r hr => cloud_tendsto fun φ hφ => ?_
  exact (T.tests_cont h hκ hφ t ht).tendsto.comp hr

/-- Good times in each interval. -/
theorem pick (T : Trail γ κ b f₀ X) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ r, x < r ∧ r < y ∧ (X r : Measure Vel) ≪ volume ∧ EntropyFinite (Kac.dens (X r)) := by
  have hne : (volume.restrict (Ioo x y)) ≠ 0 := by
    intro h
    have := congrArg (fun m => m univ) h
    simp only [Measure.restrict_apply_univ,Real.volume_Ioo,Measure.coe_zero,Pi.zero_apply,ENNReal.ofReal_eq_zero] at this
    linarith
  have := NeZero.mk hne
  have hs : Ioo x y ⊆ Ioi (0:ℝ) := fun r hr => hx.trans_lt hr.1
  obtain ⟨r,⟨h₁,h₂⟩,h₃⟩ := ((ae_restrict_of_ae_restrict_of_subset hs T.ac).and
    (ae_restrict_of_ae_restrict_of_subset hs T.fine)).and (ae_restrict_mem measurableSet_Ioo) |>.exists
  exact ⟨r,h₃.1,h₃.2,h₁,h₂⟩

theorem balance_good (T : Trail γ κ b f₀ X) (h : Steep γ b) (hc : HardChain γ b) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (h₁ : (X s : Measure Vel) ≪ volume) (h₂ : EntropyFinite (Kac.dens (X s)))
    (h₃ : (X t : Measure Vel) ≪ volume) (h₄ : EntropyFinite (Kac.dens (X t))) :
    entropy (Kac.dens (X t)) + (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ))).toReal = entropy (Kac.dens (X s)) := by
  have hac : ∀ᵐ τ ∂volume.restrict (Ici (0:ℝ)), (X τ : Measure Vel) ≪ volume := by
    rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume))]
    exact T.ac
  exact hc X T.meas _ T.cool hac s t hs.le hst (T.prod_part hs.le) (T.wide h.lo h.hi hs.le (Or.inl hs) hst)
    (fun φ hφ x y hx hxy _ => T.eqn φ hφ x y (hs.le.trans hx) hxy) h₁ h₂ h₃ h₄

/-- The density and the entropy at each positive time. -/
theorem all_times (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) {t : ℝ} (ht : 0 < t) :
    (X t : Measure Vel) ≪ volume ∧ EntropyFinite (Kac.dens (X t)) := by
  obtain ⟨s,hs,hst,a₁,a₂⟩ := T.pick le_rfl ht
  have hp (k : ℕ) := T.pick ht.le (show t < t + ((k:ℝ)+1)⁻¹ by linarith [show (0:ℝ) < ((k:ℝ)+1)⁻¹ by positivity])
  choose r h₁ h₂ h₃ h₄ using hp
  have hr : Tendsto r atTop (𝓝 t) := by
    have h₅ : Tendsto (fun k : ℕ => t + ((k:ℝ)+1)⁻¹) atTop (𝓝 t) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
      simpa only [one_div,add_zero] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₅ (fun k => (h₁ k).le) (fun k => (h₂ k).le)
  obtain ⟨b₁,b₂,_⟩ := curve_limit_state (C := entropy (Kac.dens (X s))) h₃ (fun k => T.cool _ (ht.le.trans (h₁ k).le)) h₄ (fun k => by
    have := T.balance_good h hc hs (hst.trans (h₁ k)) a₁ a₂ (h₃ k) (h₄ k)
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ τ in Ioc s (r k), productionB (power γ b) (Kac.dens (X τ)))])
    (ν := X t) fun φ hφ => (T.tests_cont h hκ hφ t ht.le).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall fun k => ht.le.trans (h₁ k).le⟩)
  exact ⟨b₁,b₂⟩

theorem all_ac (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) {t : ℝ} (ht : 0 ≤ t) :
    (X t : Measure Vel) ≪ volume := by
  rcases ht.eq_or_lt with h'|h'
  · rw [← h']
    exact T.ac_zero
  · exact (T.all_times h hκ hc h').1

theorem all_fine (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) (h0 : ProbState f₀) {t : ℝ} (ht : 0 ≤ t) :
    EntropyFinite (Kac.dens (X t)) := by
  rcases ht.eq_or_lt with h'|h'
  · rw [← h']
    exact (integrable_congr ((T.dens_zero h0).mono fun v hv => by simp only [hv])).mpr h0.2.2
  · exact (T.all_times h hκ hc h').2

/-- The entropy cannot fall by more than the production, from the time zero on. -/
theorem start (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) (h0 : ProbState f₀) {t : ℝ} (ht : 0 ≤ t) :
    entropy f₀ ≤ entropy (Kac.dens (X t)) + (∫⁻ τ in Ioc 0 t, productionB (power γ b) (Kac.dens (X τ))).toReal := by
  have he : entropy (Kac.dens (X 0)) = entropy f₀ := integral_congr_ae ((T.dens_zero h0).mono fun v hv => by simp only [hv])
  rw [← he]
  rcases ht.eq_or_lt with h'|h'
  · rw [← h']
    simp
  let s (k : ℕ) := t * ((k:ℝ)+2)⁻¹
  have hs (k) : 0 < s k := by positivity
  have hst (k) : s k < t := by
    have : ((k:ℝ)+2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    calc s k < t * 1 := mul_lt_mul_of_pos_left this h'
      _ = t := mul_one t
  have hl : Tendsto s atTop (𝓝 0) := by
    have h₁ : Tendsto (fun k : ℕ => ((k:ℝ)+2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have := h₁.const_mul t
    rwa [mul_zero] at this
  refine (curve_limit_state (fun k => (T.all_times h hκ hc (hs k)).1) (fun k => T.cool _ (hs k).le) (fun k => (T.all_times h hκ hc (hs k)).2)
    (fun k => ?_) (ν := X 0) fun φ hφ => (T.tests_cont h hκ hφ 0 self_mem_Ici).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun k => (hs k).le⟩)).2.2
  obtain ⟨a₁,a₂⟩ := T.all_times h hκ hc (hs k)
  obtain ⟨a₃,a₄⟩ := T.all_times h hκ hc h'
  rw [← T.balance_good h hc (hs k) (hst k) a₁ a₂ a₃ a₄]
  have := ENNReal.toReal_mono (T.prod_part (t := t) le_rfl).ne (lintegral_mono_set (f := fun τ => productionB (power γ b) (Kac.dens (X τ))) (Ioc_subset_Ioc (hs k).le (le_refl t)))
  linarith

/-- The mass, the momentum and the energy are the same at two times. -/
theorem same (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) {s t : ℝ} (hs : 0 ≤ s) (hs' : 0 < s ∨ γ = 0) (hst : s < t) :
    SameMoments (Kac.dens (X t)) (Kac.dens (X s)) := by
  have hat := T.all_ac h hκ hc (hs.trans hst.le)
  have has := T.all_ac h hκ hc hs
  obtain ⟨b₁,_,_⟩ := T.state (hs.trans hst.le) hat
  obtain ⟨c₁,_,_⟩ := T.state hs has
  refine recover_moments b₁ c₁ fun p ψ M ht => ?_
  have hφ := ht.2.2.2.1
  have hw : (∫⁻ τ in Ioc s t, NoCut.mom (γ+2) (Kac.dens (X τ))) < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (T.wide h.lo h.hi hs hs' hst)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (sub s t hs) T.ac] with τ h'
    rw [add_comm γ 2]
    exact (curve_gauge_mom h' _).symm
  refine (pairing_vanish h.ang hκ.lo hκ.hi.le hκ.fin hκ.two h.lo h.hi T.path_meas (T.sound h.ang.1 hs hst) hw ht).congr fun n => ?_
  rw [test_difference (hφ n) b₁.2.2.1 c₁.2.2.1,← avg_dens hat,← avg_dens has]
  exact (T.eqn _ (hφ n) s t hs hst).symm

end Trail

end Kinetic.NoCut
end
