module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardQ

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac.Hard
open Weak

variable {γ A : ℝ} {b : ℝ → ℝ}

theorem law_mean {u : Density} (hu : Measurable u) (h0 : ∀ v, 0 ≤ u v) (φ : Density) :
    (∫ v, φ v ∂densityLaw u) = ∫ v, φ v * u v := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (h0 v),mul_comm]

theorem law_total {u : Density} (hi : Integrable u) (h0 : ∀ v, 0 ≤ u v) : (densityLaw u) univ = ENNReal.ofReal (∫ v, u v) := by
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]

/-- A cloud whose averages are the integrals against a function has this function as its density. -/
theorem cloud_of_tests {μ : Cloud} {h : Density} (hi : Integrable h) (hm : Measurable h)
    (ht : ∀ φ, IsTest φ → avg φ μ = ∫ v, φ v * h v) : (μ : Measure Vel) ≪ volume ∧ dens μ =ᵐ[volume] h := by
  -- the total mass
  have hone : (∫ v, h v) = 1 := by
    obtain ⟨_,φ,hφ,hgerm,M,_,hv,_,_⟩ := constant_approx
    have hl (v : Vel) : Tendsto (fun n => φ n v) atTop (𝓝 1) := germ_point_limit hgerm v
    have h₁ : Tendsto (fun n => avg (φ n) μ) atTop (𝓝 (∫ _, (1:ℝ) ∂(μ : Measure Vel))) :=
      tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (test_measurable (hφ n)).aestronglyMeasurable)
        (integrable_const M) (fun n => ae_of_all _ (hv n)) (ae_of_all _ hl)
    have h₂ : Tendsto (fun n => ∫ v, φ n v * h v) atTop (𝓝 (∫ v, 1 * h v)) := by
      refine tendsto_integral_of_dominated_convergence (fun v => M * |h v|)
        (fun n => ((test_measurable (hφ n)).mul hm).aestronglyMeasurable) (hi.abs.const_mul M)
        (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hl v).mul_const _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hv n v) (abs_nonneg _)
    have h₃ := tendsto_nhds_unique (h₂.congr fun n => (ht _ (hφ n)).symm) h₁
    simpa using h₃
  let p : Density := fun v => max (h v) 0
  let q : Density := fun v => max (-h v) 0
  have hpm : Measurable p := hm.max measurable_const
  have hqm : Measurable q := hm.neg.max measurable_const
  have hp0 (v) : 0 ≤ p v := le_max_right _ _
  have hq0 (v) : 0 ≤ q v := le_max_right _ _
  have hpq (v) : p v - q v = h v := by
    simp only [p,q]
    rcases le_total 0 (h v) with hv|hv
    · rw [max_eq_left hv,max_eq_right (by linarith)]
      ring
    · rw [max_eq_right hv,max_eq_left (by linarith)]
      ring
  have hpi : Integrable p := hi.pos_part
  have hqi : Integrable q := hi.neg_part
  let a := ∫ v, q v
  have ha0 : 0 ≤ a := integral_nonneg hq0
  have hpa : (∫ v, p v) = 1 + a := by
    have := integral_sub hpi hqi
    simp only [hpq,hone] at this
    change 1 = (∫ v, p v) - a at this
    linarith
  have ha1 : 0 < 1 + a := by linarith
  let κ : ℝ≥0∞ := ENNReal.ofReal (1+a)
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.mpr ha1).ne'
  have hκ : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfq : IsFiniteMeasure (densityLaw q) := ⟨by rw [law_total hqi hq0]; exact ENNReal.ofReal_lt_top⟩
  have hfp : IsFiniteMeasure (densityLaw p) := ⟨by rw [law_total hpi hp0]; exact ENNReal.ofReal_lt_top⟩
  let ν₁ : Cloud := ⟨κ⁻¹ • ((μ : Measure Vel) + densityLaw q),⟨by
    rw [Measure.smul_apply,Measure.add_apply,law_total hqi hq0,measure_univ,smul_eq_mul]
    rw [show (1:ℝ≥0∞) + ENNReal.ofReal (∫ v, q v) = κ by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one ha0]]
    exact ENNReal.inv_mul_cancel hκ0 hκ⟩⟩
  let ν₂ : Cloud := ⟨κ⁻¹ • densityLaw p,⟨by
    rw [Measure.smul_apply,law_total hpi hp0,hpa,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hκ0 hκ⟩⟩
  have hν : ν₁ = ν₂ := by
    refine cloud_ext fun φ hφ => ?_
    obtain ⟨C,hC⟩ := test_bound hφ
    have hφm := (test_measurable hφ)
    have i₁ : Integrable φ (μ : Measure Vel) := test_int hφ.1.continuous hC μ
    have i₂ : Integrable φ (densityLaw q) := Integrable.of_bound hφm.aestronglyMeasurable C (ae_of_all _ hC)
    change (∫ v, φ v ∂(κ⁻¹ • ((μ : Measure Vel) + densityLaw q))) = ∫ v, φ v ∂(κ⁻¹ • densityLaw p)
    rw [integral_smul_measure,integral_smul_measure,integral_add_measure i₁ i₂,law_mean hqm hq0,law_mean hpm hp0]
    congr 1
    have h₁ := ht φ hφ
    change (∫ v, φ v ∂(μ : Measure Vel)) = _ at h₁
    rw [h₁,← integral_add (bounded_int hi hφm hC) (bounded_int hqi hφm hC)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [← hpq v]
    ring
  have hac : (μ : Measure Vel) ≪ volume := by
    have h₁ : κ⁻¹ • ((μ : Measure Vel) + densityLaw q) = κ⁻¹ • densityLaw p := congrArg (fun ν : Cloud => (ν : Measure Vel)) hν
    intro S hS
    have h₂ : (κ⁻¹ • densityLaw p) S = 0 := by
      rw [Measure.smul_apply,show densityLaw p S = 0 from withDensity_absolutelyContinuous _ _ hS,smul_zero]
    rw [← h₁,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at h₂
    have h₃ := h₂.resolve_left (ENNReal.inv_ne_zero.mpr hκ)
    rw [Measure.add_apply] at h₃
    exact (add_eq_zero.mp h₃).1
  refine ⟨hac,?_⟩
  have hdi : Integrable (dens μ) := by
    have h₁ := dens_lintegral hac (F := fun _ => 1) measurable_const
    refine ⟨(dens_one μ).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nn μ))]
    simp only [one_mul,lintegral_const,measure_univ] at h₁
    rw [← h₁]
    exact ENNReal.one_lt_top
  refine ae_eq_of_integral_contDiff_smul_eq hdi.locallyIntegrable hi.locallyIntegrable fun φ hφ hs => ?_
  simp only [smul_eq_mul]
  rw [← avg_dens hac φ]
  exact ht φ ⟨hφ,hs⟩

variable {f₀ : Density} {X : ℝ → Cloud}

/-- A curve of clouds with the tested equation and the energy of the initial state is the density of a
conservative solution. -/
theorem solve_hard (h : Cap γ b A) (h0 : ProbState f₀) (hX : Measurable X) (h00 : (X 0 : Measure Vel) = densityLaw f₀)
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal (energy f₀))
    (hac : ∀ᵐ t ∂volume.restrict (Ici 0), (X t : Measure Vel) ≪ volume)
    (hw : ∀ φ, IsTest φ → ∀ t, 0 ≤ t → avg φ (X t) - avg φ (X 0) = ∫ τ in Ioc 0 t, pairingB γ b φ (dens (X τ))) :
    (∀ t ≥ 0, (X t : Measure Vel) ≪ volume) ∧ conservative (power γ b) f₀ (fun t => dens (X t)) := by
  have hE0 : 0 ≤ energy f₀ := energy_nn h0.1
  let M := 1 + max (energy f₀) 0
  have hstate (t : ℝ) (ht : 0 ≤ t) (ha : (X t : Measure Vel) ≪ volume) : Admissible (dens (X t)) ∧
      mass (dens (X t)) + energy (dens (X t)) ≤ M := dens_bound ha (hE t ht)
  have hdm : Measurable (Function.uncurry fun t => dens (X t)) :=
    dens_meas.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  let Q (τ : ℝ) (v : Vel) := hardQ (power γ b) (dens (X τ)) v
  have hQm : Measurable fun p : ℝ × Vel => Q p.1 p.2 := hard_meas h.meas hdm
  have hgood (t : ℝ) : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), 0 ≤ τ ∧ (X τ : Measure Vel) ≪ volume := by
    have hs0 : Ioc 0 t ⊆ Ici (0:ℝ) := fun τ hτ => hτ.1.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs0 hac,
      ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂ using ⟨h₂.1.le,h₁⟩
  have hQj (t : ℝ) : Integrable (fun p : ℝ × Vel => Q p.1 p.2) ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [integrable_prod_iff hQm.aestronglyMeasurable]
    constructor
    · filter_upwards [hgood t] with τ hτ
      obtain ⟨a₁,a₂⟩ := hstate τ hτ.1 hτ.2
      exact (hard_facts h a₁ a₂).2.1
    · refine (integrable_const (12*A*M^2)).mono' hQm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hgood t] with τ hτ
      obtain ⟨a₁,a₂⟩ := hstate τ hτ.1 hτ.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hard_facts h a₁ a₂).2.2
  let H (t : ℝ) (v : Vel) := f₀ v + ∫ τ in Ioc 0 t, Q τ v
  have hHm (t) : Measurable (H t) :=
    h0.1.1.add (hQm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).measurable
  have hHi (t) : Integrable (H t) := h0.1.2.2.1.add (hQj t).integral_prod_right
  have hall (t : ℝ) (ht : 0 ≤ t) : (X t : Measure Vel) ≪ volume ∧ dens (X t) =ᵐ[volume] H t := by
    refine cloud_of_tests (hHi t) (hHm t) fun φ hφ => ?_
    obtain ⟨C,hC⟩ := test_bound hφ
    have hφm := test_measurable hφ
    have h₁ : avg φ (X 0) = ∫ v, φ v * f₀ v := by
      change (∫ v, φ v ∂(X 0 : Measure Vel)) = _
      rw [h00]
      exact law_mean h0.1.1 h0.1.2.1 φ
    have h₂ := hw φ hφ t ht
    have hj : Integrable (fun p : ℝ × Vel => φ p.2 * Q p.1 p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
      (hQj t).bdd_mul (c := C) (hφm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hC _)
    have h₃ : (∫ τ in Ioc 0 t, pairingB γ b φ (dens (X τ))) = ∫ v, φ v * ∫ τ in Ioc 0 t, Q τ v := by
      have h₄ : (∫ τ in Ioc 0 t, pairingB γ b φ (dens (X τ))) = ∫ τ in Ioc 0 t, ∫ v, φ v * Q τ v := by
        refine integral_congr_ae ?_
        filter_upwards [hgood t] with τ hτ
        exact hard_pairing h (hstate τ hτ.1 hτ.2).1 hφm hC
      rw [h₄,integral_integral_swap (f := fun τ v => φ v * Q τ v) hj]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [integral_const_mul]
    have h₅ : (∫ v, φ v * H t v) = (∫ v, φ v * f₀ v) + ∫ v, φ v * ∫ τ in Ioc 0 t, Q τ v := by
      rw [← integral_add (bounded_int h0.1.2.2.1 hφm hC) (bounded_int (hQj t).integral_prod_right hφm hC)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [H]
      ring
    rw [h₅,← h₃,← h₁]
    linarith
  have hd0 : dens (X 0) =ᵐ[volume] f₀ := dens_of h0.1.1 h0.1.2.1 h00
  have hinc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : (∫ v, |dens (X t) v - dens (X s) v|) ≤ 12*A*M^2 * (t-s) := by
    have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc hs le_rfl
    have hjs : Integrable (fun p : ℝ × Vel => Q p.1 p.2) ((volume.restrict (Ioc s t)).prod volume) :=
      (hQj t).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have h₁ : ∀ᵐ v, |dens (X t) v - dens (X s) v| ≤ ∫ τ in Ioc s t, |Q τ v| := by
      filter_upwards [(hall t (hs.trans hst)).2,(hall s hs).2,(hQj t).prod_left_ae] with v a₁ a₂ a₃
      have e : dens (X t) v - dens (X s) v = ∫ τ in Ioc s t, Q τ v := by
        rw [a₁,a₂]
        simp only [H]
        rw [← Ioc_union_Ioc_eq_Ioc hs hst,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (IntegrableOn.mono_set a₃ (Ioc_subset_Ioc le_rfl hst)) (IntegrableOn.mono_set a₃ hsub)]
        ring
      rw [e]
      exact abs_integral_le_integral_abs
    have hi₁ : Integrable fun v => |dens (X t) v - dens (X s) v| :=
      ((hstate t (hs.trans hst) (hall t (hs.trans hst)).1).1.2.2.1.sub (hstate s hs (hall s hs).1).1.2.2.1).abs
    refine (integral_mono_ae hi₁ hjs.abs.integral_prod_right h₁).trans ?_
    rw [integral_integral_swap (f := fun v τ => |Q τ v|) hjs.abs.swap]
    have h₂ : (∫ τ in Ioc s t, ∫ v, |Q τ v|) ≤ ∫ _ in Ioc s t, 12*A*M^2 := by
      refine integral_mono_ae hjs.abs.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hgood t)] with τ hτ
      obtain ⟨a₁,a₂⟩ := hstate τ hτ.1 hτ.2
      exact (hard_facts h a₁ a₂).2.2
    refine h₂.trans (le_of_eq ?_)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul,mul_comm]
  refine ⟨fun t ht => (hall t ht).1,hd0,hdm,fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨a₁,a₂⟩ := hstate t ht (hall t ht).1
    obtain ⟨b₁,b₂,b₃⟩ := dens_state (hall t ht).1 ((hE t ht).trans_lt ENNReal.ofReal_lt_top)
    refine ⟨a₁,b₂,?_,(hard_facts h a₁ a₂).1,?_⟩
    · rw [b₃]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE t ht)
      rwa [ENNReal.toReal_ofReal hE0] at this
    · have hlim : Tendsto (fun s : ℝ => 12*A*M^2 * |s-t|) (𝓝[Ici 0] t) (𝓝 0) := by
        have hc : Continuous fun s : ℝ => 12*A*M^2 * |s-t| := by fun_prop
        have := hc.tendsto t
        simp only [sub_self,abs_zero,mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun _ => abs_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases le_total t s with hts|hts
      · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)]
        exact hinc t s ht hts
      · rw [abs_sub_comm s t,abs_of_nonneg (by linarith : 0 ≤ t - s)]
        have := hinc s t hs hts
        simp only [abs_sub_comm (dens (X s) _)]
        exact this
  · filter_upwards [(hall t ht).2,hd0,(hQj t).prod_left_ae] with v a₁ a₂ a₃
    refine ⟨a₃,?_⟩
    change dens (X t) v - dens (X 0) v = ∫ τ in Ioc 0 t, Q τ v
    rw [a₁,a₂]
    simp only [H]
    ring

end Kinetic.Kac.Hard
end
