module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

variable {γ : ℝ} {K : Dynamics} {S : SolClass} {f₀ : Density} {n : ℕ → ℕ} {B : ℕ → Kernel} {P : ∀ k, ℝ → Law (n k + 2)}

/-- The mean entropy of the random solutions and their mean production. -/
structure Blend (F : Prop) (γ : ℝ) (K : Dynamics) (f₀ : Density) (Dm : ℝ → ℝ≥0∞) (h : ℝ → ℝ) : Prop where
  nn : ∀ t ≥ 0, 0 ≤ h t - entropy (associated f₀)
  tail : ∀ t ≥ 0, (∫⁻ τ in Ioi t, Dm τ) = ENNReal.ofReal (h t - entropy (associated f₀))
  zero : h 0 = entropy f₀

/-- Convergence of the production in the mean gives uniform convergence of the entropy. -/
theorem uniform_entropy (M : Motor γ K (associated f₀) B P) (h0 : Starts f₀ (fun k => P k 0)) {p : ℕ → ℕ} (hp : StrictMono p)
    {Dm : ℝ → ℝ≥0∞} (hDm : AEMeasurable Dm (volume.restrict (Ioi 0))) {h : ℝ → ℝ} (hb : Blend True γ K f₀ Dm h)
    (hc : Tendsto (fun k => ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal |(productionN (B (p k)) (P (p k) τ)).toReal - (Dm τ).toReal|) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun k t => entropyN (P (p k) t)) h atTop (Ici 0) := by
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  let g := maxwellian 1 u θ
  have hH (k) : Herd (B k) g (P k) := by have := M.herd k; rwa [eg] at this
  let c := entropy f₀ - entropy (associated f₀)
  let ck (k : ℕ) := entropyN (P (p k) 0) - tilt g (P (p k) 0)
  let ek (k : ℕ) := ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal |(productionN (B (p k)) (P (p k) τ)).toReal - (Dm τ).toReal|
  have hck : Tendsto ck atTop (𝓝 c) := by
    have := (h0.relative_limit hθ eg).comp hp.tendsto_atTop
    simp only [c]; rw [eg]; exact this
  have htk : Tendsto (fun k => tilt g (P (p k) 0)) atTop (𝓝 (entropy (associated f₀))) := by
    have := (h0.tilt_limit hθ eg).comp hp.tendsto_atTop
    rw [eg]; exact this
  have hek : Tendsto (fun k => (ek k).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp hc
    rw [ENNReal.toReal_zero] at this
    exact this
  have hDfin : (∫⁻ τ in Ioi (0:ℝ), Dm τ) < ⊤ := by rw [hb.tail 0 le_rfl]; exact ENNReal.ofReal_lt_top
  have hrel (k) {t : ℝ} (ht : 0 ≤ t) := relative_formula (u := u) hθ ((hH (p k)).sym t ht) (herd_finite hθ (hH (p k)) (h0.fin (p k)) ht)
  have hdm (k) : Measurable fun τ => productionN (B (p k)) (P (p k) τ) := productionN_meas (M.bmeas _) (hH (p k)).meas
  have hdk (k) : (∫⁻ τ in Ioi (0:ℝ), productionN (B (p k)) (P (p k) τ)) < ⊤ := by
    refine lt_of_le_of_lt (half_le fun T hT => le_add_self.trans ((hH (p k)).drop 0 T le_rfl hT)) ?_
    rw [(hrel k le_rfl).1]; exact ENNReal.ofReal_lt_top
  -- comparison of the integrals over a part of the half line
  have hpart (k) (hk : ek k < ⊤) {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Ioi 0) :
      (∫⁻ τ in A, Dm τ) ≤ (∫⁻ τ in A, productionN (B (p k)) (P (p k) τ)) + ek k := by
    have h₁ : (∫⁻ τ in A, Dm τ) ≤ ∫⁻ τ in A, (productionN (B (p k)) (P (p k) τ) +
        ENNReal.ofReal |(productionN (B (p k)) (P (p k) τ)).toReal - (Dm τ).toReal|) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hAI (ae_lt_top' hDm hDfin.ne),
        ae_restrict_of_ae_restrict_of_subset hAI (ae_lt_top (hdm k) (hdk k).ne)] with τ h₁ h₂
      rw [ofReal_gap h₂ h₁]
      calc Dm τ ≤ productionN (B (p k)) (P (p k) τ) + (Dm τ - productionN (B (p k)) (P (p k) τ)) := le_add_tsub
        _ ≤ _ := add_le_add le_rfl le_add_self
    refine h₁.trans ?_
    rw [lintegral_add_left (hdm k)]
    exact add_le_add le_rfl (lintegral_mono_set hAI)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hck.eventually (Metric.ball_mem_nhds c (show 0 < ε/4 by positivity)),
    htk.eventually (Metric.ball_mem_nhds _ (show 0 < ε/4 by positivity)),
    hek.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    hc.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with k h₁ h₂ h₃ hk t ht
  have ht0 : 0 ≤ t := ht
  rw [Real.dist_eq] at h₁ h₂
  let x := entropyN (P (p k) t) - tilt g (P (p k) t)
  obtain ⟨hx,hx0⟩ := hrel k ht0
  have htilt : tilt g (P (p k) t) = tilt g (P (p k) 0) := herd_tilt hθ (hH (p k)) ht0
  let y := h t - entropy (associated f₀)
  have hy0 : 0 ≤ y := hb.nn t ht0
  have hek' : ek k = ENNReal.ofReal (ek k).toReal := (ENNReal.ofReal_toReal hk.ne).symm
  have hlow : y ≤ x + (ek k).toReal := by
    have h₄ := hpart k hk (measurableSet_Ioi (a := t)) (Ioi_subset_Ioi ht0)
    have h₅ : (∫⁻ τ in Ioi t, productionN (B (p k)) (P (p k) τ)) ≤ ENNReal.ofReal x := by
      refine half_le fun T hT => ?_
      have := (hH (p k)).drop t T ht0 hT
      rw [hx] at this
      exact le_add_self.trans this
    rw [hb.tail t ht0,hek'] at h₄
    have h₆ := h₄.trans (add_le_add h₅ le_rfl)
    rw [← ENNReal.ofReal_add hx0 ENNReal.toReal_nonneg] at h₆
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hx0 ENNReal.toReal_nonneg)).mp h₆
  have hhigh : x ≤ ck k - c + y + (ek k).toReal := by
    have hck0 : 0 ≤ ck k := (hrel k le_rfl).2
    have h₄ := (hH (p k)).drop 0 t le_rfl ht0
    rw [hx,(hrel k le_rfl).1] at h₄
    have h₅ := hpart k hk (measurableSet_Ioc (a := (0:ℝ)) (b := t)) Ioc_subset_Ioi_self
    have h₆ : (∫⁻ τ in Ioc 0 t, Dm τ) + ∫⁻ τ in Ioi t, Dm τ = ∫⁻ τ in Ioi 0, Dm τ := by
      rw [← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),Ioc_union_Ioi_eq_Ioi ht0]
    rw [hb.tail t ht0,hb.tail 0 le_rfl,hb.zero] at h₆
    have h₇ : ENNReal.ofReal x + ENNReal.ofReal c ≤ ENNReal.ofReal (ck k + y + (ek k).toReal) := by
      calc ENNReal.ofReal x + ENNReal.ofReal c = ENNReal.ofReal x + ((∫⁻ τ in Ioc 0 t, Dm τ) + ENNReal.ofReal y) := by rw [← h₆]
        _ ≤ ENNReal.ofReal x + (((∫⁻ τ in Ioc 0 t, productionN (B (p k)) (P (p k) τ)) + ek k) + ENNReal.ofReal y) := by gcongr
        _ = (ENNReal.ofReal x + ∫⁻ τ in Ioc 0 t, productionN (B (p k)) (P (p k) τ)) + (ek k + ENNReal.ofReal y) := by ring
        _ ≤ ENNReal.ofReal (ck k) + (ek k + ENNReal.ofReal y) := by gcongr
        _ = _ := by rw [hek',← ENNReal.ofReal_add ENNReal.toReal_nonneg hy0,← ENNReal.ofReal_add hck0 (add_nonneg ENNReal.toReal_nonneg hy0)]
                    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
                    ring_nf
    have hc0 : 0 ≤ c := by have := hb.nn 0 le_rfl; rw [hb.zero] at this; exact this
    rw [← ENNReal.ofReal_add hx0 hc0] at h₇
    have := (ENNReal.ofReal_le_ofReal_iff (by have := ENNReal.toReal_nonneg (a := ek k); positivity)).mp h₇
    linarith
  have h₁' := abs_lt.mp h₁
  have h₂' := abs_lt.mp h₂
  have hE : entropyN (P (p k) t) = x + tilt g (P (p k) 0) := by simp only [x]; rw [htilt]; ring
  rw [dist_comm,Real.dist_eq,hE]
  have hY : h t = y + entropy (associated f₀) := by simp only [y]; ring
  rw [hY]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The assembly: the limit theorem for one sequence of particle systems. -/
theorem sequence_limit (M : Motor γ K (associated f₀) B P) (h0 : Starts f₀ (fun k => P k 0)) (F : Fuel γ K S f₀) :
    (∀ k, ∀ t ≥ 0, FiniteN (P k t)) ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ SequenceLimit S (prodD γ K) B P p := by
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  let g := maxwellian 1 u θ
  have hH (k) : Herd (B k) g (P k) := by have := M.herd k; rwa [eg] at this
  have hfin (k) (t : ℝ) (ht : t ≥ 0) : FiniteN (P k t) := herd_finite hθ (hH k) (h0.fin k) ht
  refine ⟨hfin,?_⟩
  obtain ⟨C,hC,hL⟩ := h0.level hθ eg
  obtain ⟨p,hp,Q,hQc,hQw,hQl⟩ := M.converge hC (fun k => by rw [eg]; exact hL k)
  refine ⟨p,hp,?_⟩
  let μ₀ := seed f₀ h0.state
  have hQ0 : (Q 0 : Measure Cloud) = Measure.dirac μ₀ := by
    have := tendsto_nhds_unique (hQl 0 le_rfl) (h0.point.comp hp.tendsto_atTop)
    rw [this]; rfl
  have hdens (t : ℝ) (ht : t ≥ 0) := limit_density hθ (M.many.comp hp.tendsto_atTop) (fun k => (hH (p k)).sym t ht)
    (fun k => (herd_sober (hH (p k)) (hL (p k)) ht).level.1) (hQl t ht)
  have hac (t : ℝ) (ht : t ≥ 0) : ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀) := by
    filter_upwards [hdens t ht,sharp_warmth h0 hH hp.tendsto_atTop ht (hQl t ht)] with μ h₁ h₂
    exact ⟨h₁.2.1,h₂⟩
  let d (k : ℕ) (τ : ℝ) := productionN (B (p k)) (P (p k) τ)
  have hdm (k) : Measurable (d k) := productionN_meas (M.bmeas _) (hH (p k)).meas
  have hrel (k) {t : ℝ} (ht : 0 ≤ t) := relative_formula (u := u) hθ ((hH (p k)).sym t ht) (hfin (p k) t ht)
  have hd1 (k) : (∫⁻ τ in Ioi (0:ℝ), d k τ) ≤ ENNReal.ofReal (entropyN (P (p k) 0) - tilt g (P (p k) 0)) := by
    rw [← (hrel k le_rfl).1]
    exact half_le fun T hT => le_add_self.trans ((hH (p k)).drop 0 T le_rfl hT)
  let Dq (τ : ℝ) := ∫⁻ μ, prodD γ K (dens μ) ∂(Q τ : Measure Cloud)
  have hlow (τ : ℝ) (hτ : 0 ≤ τ) : Dq τ ≤ liminf (fun k => d k τ) atTop := M.lower p hp τ hτ (Q τ) (hQl τ hτ)
  have hDq : (∫⁻ τ in Ioi (0:ℝ), Dq τ) < ⊤ := by
    have h₁ : (∫⁻ τ in Ioi (0:ℝ), Dq τ) ≤ liminf (fun k => ∫⁻ τ in Ioi (0:ℝ), d k τ) atTop :=
      (setLIntegral_mono' measurableSet_Ioi fun τ hτ => hlow τ (le_of_lt hτ)).trans (lintegral_liminf_le hdm)
    refine (h₁.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently)).trans_lt (ENNReal.ofReal_lt_top (r := C))
    exact half_le fun T hT => spent (hH (p k)) (hL (p k)) le_rfl hT
  have heq := M.equation p hp Q hQl (energy f₀) hac fun T _ => (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hDq
  obtain ⟨Ω,mΩ,ρ,X,hρ,hX,hXl,hXg⟩ := F.random Q hQc μ₀ rfl hQ0 hac hDq heq
  have hXt (t : ℝ) : Measurable (fun ω => X ω t) := hX.comp measurable_prodMk_right
  have hS : ∀ᵐ ω ∂ρ, S (fun t => dens (X ω t)) := hXg.mono fun ω h => h.2
  let Dm (τ : ℝ) := ∫⁻ ω, prodD γ K (dens (X ω τ)) ∂ρ
  have hjoint : Measurable (fun q : Ω × ℝ => prodD γ K (dens (X q.1 q.2))) := M.dmeas.comp hX
  have hDmm : Measurable Dm := hjoint.lintegral_prod_left'
  have hDmq (τ : ℝ) (hτ : 0 ≤ τ) : Dm τ = Dq τ := by
    change _ = ∫⁻ μ, prodD γ K (dens μ) ∂(Q τ : Measure Cloud)
    rw [← hXl τ hτ,lintegral_map M.dmeas (hXt τ)]
  let h (t : ℝ) := ∫ ω, entropy (dens (X ω t)) ∂ρ
  have hem (t : ℝ) : Measurable (fun ω => entropy (dens (X ω t))) := entropy_dens_meas.comp (hXt t)
  have hzero : ∀ f, S f → entropy (f 0) = entropy f₀ := fun f hf => integral_congr_ae ((F.start f hf).mono fun v hv => by simp only [hv])
  have hent (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂ρ, 0 ≤ entropy (dens (X ω t)) - entropy (associated f₀) ∧
      entropy (dens (X ω t)) ≤ entropy f₀ := by
    filter_upwards [hS] with ω hω
    refine ⟨(F.tail hω ht).2.1,?_⟩
    obtain ⟨_,h₂⟩ := F.balance _ hω (t+1) (by linarith)
    have h₃ := (h₂ 0 t le_rfl ht (by linarith)).2
    rw [hzero _ hω] at h₃
    have := ENNReal.toReal_nonneg (a := total (prodD γ K ∘ fun t => dens (X ω t)) 0 t)
    change entropy (dens (X ω t)) + _ = _ at h₃
    linarith
  have hei (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω => entropy (dens (X ω t))) ρ := by
    refine Integrable.of_bound (hem t).aestronglyMeasurable (|entropy (associated f₀)| + |entropy f₀|) ?_
    filter_upwards [hent t ht] with ω hω
    have a₁ := neg_abs_le (entropy (associated f₀))
    have a₂ := le_abs_self (entropy f₀)
    have a₃ := abs_nonneg (entropy (associated f₀))
    have a₄ := abs_nonneg (entropy f₀)
    exact abs_le.mpr ⟨by linarith [hω.1],by linarith [hω.2]⟩
  have hblend : Blend True γ K f₀ Dm h := by
    refine ⟨fun t ht => ?_,fun t ht => ?_,?_⟩
    · have : h t - entropy (associated f₀) = ∫ ω, (entropy (dens (X ω t)) - entropy (associated f₀)) ∂ρ := by
        rw [integral_sub (hei t ht) (integrable_const _)]; simp [h]
      rw [this]
      exact integral_nonneg_of_ae ((hent t ht).mono fun ω h => h.1)
    · have h₁ : (∫⁻ τ in Ioi t, Dm τ) = ∫⁻ ω, (∫⁻ τ in Ioi t, prodD γ K (dens (X ω τ))) ∂ρ :=
        (lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioi t)) (f := fun ω τ => prodD γ K (dens (X ω τ))) hjoint.aemeasurable).symm
      have h₂ : (∫⁻ ω, (∫⁻ τ in Ioi t, prodD γ K (dens (X ω τ))) ∂ρ) = ∫⁻ ω, ENNReal.ofReal (entropy (dens (X ω t)) - entropy (associated f₀)) ∂ρ :=
        lintegral_congr_ae (hS.mono fun ω hω => (F.tail hω ht).2.2)
      have h₃ : h t - entropy (associated f₀) = ∫ ω, (entropy (dens (X ω t)) - entropy (associated f₀)) ∂ρ := by
        rw [integral_sub (hei t ht) (integrable_const _)]; simp [h]
      have h₄ : Integrable (fun ω => entropy (dens (X ω t)) - entropy (associated f₀)) ρ := (hei t ht).sub (integrable_const _)
      rw [h₁,h₂,h₃,ofReal_integral_eq_lintegral_ofReal h₄ ((hent t ht).mono fun ω h => h.1)]
    · have : h 0 = ∫ _ : Ω, entropy f₀ ∂ρ := integral_congr_ae (hS.mono fun ω hω => hzero _ hω)
      rw [this]; simp
  have hDmf : (∫⁻ τ in Ioi (0:ℝ), Dm τ) < ⊤ := by rw [hblend.tail 0 le_rfl]; exact ENNReal.ofReal_lt_top
  have hdfin (k) : (∫⁻ τ in Ioi (0:ℝ), d k τ) < ⊤ := (hd1 k).trans_lt ENNReal.ofReal_lt_top
  have hconv : Tendsto (fun k => ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal |(d k τ).toReal - (Dm τ).toReal|) atTop (𝓝 0) := by
    refine mean_convergence hdm hDmm.aemeasurable hDmf hdfin ?_ hd1 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [hDmq τ (le_of_lt hτ)]; exact hlow τ (le_of_lt hτ)
    · rw [hblend.tail 0 le_rfl,hblend.zero,eg]
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((h0.relative_limit hθ eg).comp hp.tendsto_atTop)
  have hIci : (volume : Measure ℝ).restrict (Ici 0) = volume.restrict (Ioi 0) := (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm
  refine ⟨Ω,mΩ,ρ,fun ω t => dens (X ω t),hρ,hS,?_,fun t ht => ⟨?_,?_,hei t ht,fun Φ hΦ => ?_⟩,
    uniform_entropy M h0 hp hDmm.aemeasurable hblend hconv,?_,fun k => ?_,?_,fun k => ?_,?_⟩
  · exact dens_meas.comp ((hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  · exact hS.mono fun ω hω => (F.tail hω ht).1
  · exact (M.dmeas.comp (hXt t)).aemeasurable
  · have hc := lawTest_cont hΦ
    obtain ⟨c,hcb⟩ := hΦ.1
    have hae : (fun ω => Φ (densityLaw (dens (X ω t)))) =ᵐ[ρ] fun ω => Φ ((X ω t : Cloud) : Measure Vel) := by
      filter_upwards [hXg] with ω hω
      rw [← dens_spec (hω.1 t ht).1]
    have hi : Integrable (fun ω => Φ ((X ω t : Cloud) : Measure Vel)) ρ :=
      Integrable.of_bound (hc.measurable.comp (hXt t)).aestronglyMeasurable c (ae_of_all _ fun ω => hcb _)
    refine ⟨hi.congr hae.symm,?_⟩
    have h₁ := law_limit (fun k => (hH (p k)).sym t ht) (hQl t ht) hc (fun μ => hcb _)
    have h₂ : (∫ μ : Cloud, Φ (μ : Measure Vel) ∂(Q t : Measure Cloud)) = stochasticTest ρ (fun ω => dens (X ω t)) Φ := by
      rw [← hXl t ht,integral_map (hXt t).aemeasurable hc.aestronglyMeasurable,stochasticTest]
      exact integral_congr_ae hae.symm
    rw [← h₂]
    refine h₁.congr fun k => ?_
    rw [microscopic]
    exact integral_congr_ae (ae_of_all _ fun V => mul_comm _ _)
  · exact hDmm.aemeasurable
  · exact (hdm k).aemeasurable
  · rw [hIci]; exact hDmf
  · rw [hIci]; exact hdfin k
  · rw [hIci]; exact hconv

end Kinetic.Kac
end
