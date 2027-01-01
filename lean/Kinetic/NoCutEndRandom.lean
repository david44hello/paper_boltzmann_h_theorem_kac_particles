module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutEndConverge
public import Kinetic.NoCutEndOne

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {C : ℝ → ℝ}

theorem gauge_borel (q : ℝ) : Measurable (gauge q) :=
  (Measure.measurable_lintegral (by fun_prop : Measurable fun v : Vel => ENNReal.ofReal (‖v‖ ^ q))).comp measurable_subtype_coe

theorem hardCut_borel (hb : Measurable b) (r : ℝ≥0∞) : Measurable (Function.uncurry (hardCut γ b r)) := by
  by_cases hr : r = ⊤
  · have := cutoff_meas (γ := γ) hb ⊤
    simpa [cutoff,hardCut,hr] using this
  · have e : Function.uncurry (hardCut γ b r) = fun p : Vel × Direction => ‖p.1‖ ^ γ * min (max 0 (b (angle p.1 p.2))) r.toReal := by
      ext p; simp [hardCut,hr,Function.uncurry]
    rw [e]
    have ha : Measurable fun p : Vel × Direction => b (angle p.1 p.2) := hb.comp angle_meas
    exact (by fun_prop : Measurable fun p : Vel × Direction => ‖p.1‖ ^ γ).mul ((measurable_const.max ha).min measurable_const)

theorem liminf_pair {x y : ℝ≥0∞} {p q : ℕ → ℝ≥0∞} (hx : x ≤ liminf p atTop) (hy : y ≤ liminf q atTop) :
    x + y ≤ liminf (fun k => p k + q k) atTop := by
  refine (add_le_add hx hy).trans ?_
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add_iSup_of_monotone]
  · exact iSup_mono fun i => le_iInf₂ fun j hj => add_le_add (iInf₂_le j hj) (iInf₂_le j hj)
  · exact fun i j hij => le_iInf₂ fun l hl => iInf₂_le l (hij.trans hl)
  · exact fun i j hij => le_iInf₂ fun l hl => iInf₂_le l (hij.trans hl)

theorem relativePoint_borel : Measurable (fun p : ℝ × ℝ => relativePoint p.1 p.2) := by
  unfold relativePoint
  refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) ?_ ?_
  · exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const measurable_const
  · exact (measurable_snd.mul (InformationTheory.measurable_klFun.comp (measurable_fst.div measurable_snd))).ennreal_ofReal

/-- The random solution in the limit, with the moments that it gains. -/
structure Random (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (C : ℝ → ℝ) {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) (X : Ω → ℝ → Cloud) : Prop where
  prob : IsProbabilityMeasure ρ
  meas : Measurable (Function.uncurry X)
  ac : ∀ᵐ ω ∂ρ, ∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume
  full : ∀ᵐ ω ∂ρ, Full γ b f₀ (fun t => dens (X ω t))
  gain : 0 < γ → ∀ q > 2, ∀ t > 0, (∫⁻ ω, gauge q (X ω t) ∂ρ) ≤ gainBound γ C q t

section
variable {n : ℕ → ℕ} {B : ℕ → Kernel} {P : ∀ k, ℝ → Law (n k + 2)}

/-- Convergence of the production in the mean gives uniform convergence of the entropy. -/
theorem uniform_sway (hH₀ : ∀ k, Herd (B k) (associated f₀) (P k)) (hB : ∀ k, Measurable (Function.uncurry (B k))) (h0 : Starts f₀ (fun k => P k 0)) {p : ℕ → ℕ} (hp : StrictMono p)
    {Dm : ℝ → ℝ≥0∞} (hDm : AEMeasurable Dm (volume.restrict (Ioi 0))) {h : ℝ → ℝ} (hb : Blend True 0 .landau f₀ Dm h)
    (hc : Tendsto (fun k => ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal |(productionN (B (p k)) (P (p k) τ)).toReal - (Dm τ).toReal|) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun k t => entropyN (P (p k) t)) h atTop (Ici 0) := by
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  let g := maxwellian 1 u θ
  have hH (k) : Herd (B k) g (P k) := by have := hH₀ k; rwa [eg] at this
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
  have hdm (k) : Measurable fun τ => productionN (B (p k)) (P (p k) τ) := productionN_meas (hB _) (hH (p k)).meas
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

end

/-- The limit theorem for one sequence of systems, with the random solution. -/
theorem core_limit {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P : ∀ k, ℝ → Law (n k + 2)} (hb : Measurable b) (M : Drive γ b f₀ C r P)
    (h0 : Starts f₀ (fun k => P k 0)) (carried : Carried γ b) (settles : Settles γ b) :
    (∀ k, ∀ t ≥ 0, FiniteN (P k t)) ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), Random γ b f₀ C ρ X ∧
        TendstoUniformlyOn (fun k t => entropyN (P (p k) t)) (fun t => ∫ ω, entropy (dens (X ω t)) ∂ρ) atTop (Ici 0) ∧
        SequenceLimit (Full γ b f₀) (productionB (power γ b)) (fun k => hardCut γ b (r k)) P p := by
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  let B (k : ℕ) := hardCut γ b (r k)
  have hB (k) : Measurable (Function.uncurry (B k)) := hardCut_borel hb _
  have hH₀ : ∀ k, Herd (B k) (associated f₀) (P k) := M.herd
  have hdmeas : Measurable (fun μ : Cloud => productionB (power γ b) (dens μ)) := production_cloud γ hb
  let g := maxwellian 1 u θ
  have hH (k) : Herd (B k) g (P k) := by have := M.herd k; rwa [eg] at this
  have hfin (k) (t : ℝ) (ht : t ≥ 0) : FiniteN (P k t) := herd_finite hθ (hH k) (h0.fin k) ht
  refine ⟨hfin,?_⟩
  obtain ⟨C₀,hC,hL⟩ := h0.level hθ eg
  obtain ⟨p,hp,Q,hQc,hQw,hQl⟩ := converge_sway hH M.sway hC hL
  refine ⟨p,hp,?_⟩
  let μ₀ := seed f₀ h0.state
  have hQ0 : (Q 0 : Measure Cloud) = Measure.dirac μ₀ := by
    have := tendsto_nhds_unique (hQl 0 le_rfl) (h0.point.comp hp.tendsto_atTop)
    rw [this]; rfl
  have hlev (k) (t : ℝ) (ht : t ≥ 0) := (herd_sober (hH (p k)) (hL (p k)) ht).level.1
  have hdens (t : ℝ) (ht : t ≥ 0) := limit_density hθ (M.many.comp hp.tendsto_atTop) (fun k => (hH (p k)).sym t ht)
    (fun k => hlev k t ht) (hQl t ht)
  have hac (t : ℝ) (ht : t ≥ 0) : ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀) := by
    filter_upwards [hdens t ht,sharp_warmth h0 hH hp.tendsto_atTop ht (hQl t ht)] with μ h₁ h₂
    exact ⟨h₁.2.1,h₂⟩
  have hrich (t : ℝ) (ht : t ≥ 0) : (∫⁻ μ : Cloud, (∫⁻ v, relativePoint (dens μ v) (g v)) ∂(Q t : Measure Cloud)) ≤
      liminf (fun k => relativeN (P (p k) t) g) atTop :=
    (lintegral_mono_ae ((hdens t ht).mono fun μ h => h.2.2)).trans
      (entropy_lower_dual hθ (M.many.comp hp.tendsto_atTop) (fun k => (hH (p k)).sym t ht) (hQl t ht))
  let d (k : ℕ) (τ : ℝ) := productionN (B (p k)) (P (p k) τ)
  have hdm (k) : Measurable (d k) := productionN_meas (hB _) (hH (p k)).meas
  have hrel (k) {t : ℝ} (ht : 0 ≤ t) := relative_formula (u := u) hθ ((hH (p k)).sym t ht) (hfin (p k) t ht)
  have hd1 (k) : (∫⁻ τ in Ioi (0:ℝ), d k τ) ≤ ENNReal.ofReal (entropyN (P (p k) 0) - tilt g (P (p k) 0)) := by
    rw [← (hrel k le_rfl).1]
    exact half_le fun T hT => le_add_self.trans ((hH (p k)).drop 0 T le_rfl hT)
  let Dq (τ : ℝ) := ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q τ : Measure Cloud)
  have hlow (τ : ℝ) (hτ : 0 ≤ τ) : Dq τ ≤ liminf (fun k => d k τ) atTop := M.lower p hp τ hτ (Q τ) (hQl τ hτ)
  have hDq : (∫⁻ τ in Ioi (0:ℝ), Dq τ) < ⊤ := by
    have h₁ : (∫⁻ τ in Ioi (0:ℝ), Dq τ) ≤ liminf (fun k => ∫⁻ τ in Ioi (0:ℝ), d k τ) atTop :=
      (setLIntegral_mono' measurableSet_Ioi fun τ hτ => hlow τ (le_of_lt hτ)).trans (lintegral_liminf_le hdm)
    refine (h₁.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently)).trans_lt (ENNReal.ofReal_lt_top (r := C₀))
    exact half_le fun T hT => spent (hH (p k)) (hL (p k)) le_rfl hT
  have hthick : Thick γ b f₀ Q := by
    refine ⟨hac,⟨C₀,fun t ht => ?_⟩,hDq⟩
    rw [eg]
    exact (hrich t ht).trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k => hlev k t ht).frequently)
  have hlaws := M.flow p hp Q hQl hthick
  obtain ⟨Ω,mΩ,ρ,X,hρ,hX,hXl,hXg⟩ := carried f₀ h0.state C Q hQc μ₀ rfl hQ0 hthick hlaws
  have hXt (t : ℝ) : Measurable (fun ω => X ω t) := hX.comp measurable_prodMk_right
  let Dm (τ : ℝ) := ∫⁻ ω, productionB (power γ b) (dens (X ω τ)) ∂ρ
  have hjoint : Measurable (fun q : Ω × ℝ => productionB (power γ b) (dens (X q.1 q.2))) := hdmeas.comp hX
  have hDmm : Measurable Dm := hjoint.lintegral_prod_left'
  have hDmq (τ : ℝ) (hτ : 0 ≤ τ) : Dm τ = Dq τ := by
    change _ = ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q τ : Measure Cloud)
    rw [← hXl τ hτ,lintegral_map hdmeas (hXt τ)]
  -- the particles give the other inequality in the mean, so no random curve loses entropy
  let K₀ := ENNReal.ofReal (entropy f₀ - entropy (associated f₀))
  have hloss (i : ℕ) : ∀ᵐ ω ∂ρ, ENNReal.ofReal (entropy (dens (X ω i)) - entropy (associated f₀)) +
      (∫⁻ τ in Ioc (0:ℝ) i, productionB (power γ b) (dens (X ω τ))) = K₀ := by
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have hm₁ : Measurable fun ω => ENNReal.ofReal (entropy (dens (X ω i)) - entropy (associated f₀)) :=
      ((entropy_dens_meas.comp (hXt i)).sub_const _).ennreal_ofReal
    have hm₂ : Measurable fun ω => ∫⁻ τ in Ioc (0:ℝ) i, productionB (power γ b) (dens (X ω τ)) := hjoint.lintegral_prod_right'
    have h₁ : (∫⁻ ω, ENNReal.ofReal (entropy (dens (X ω i)) - entropy (associated f₀)) ∂ρ) ≤ liminf (fun k => relativeN (P (p k) i) g) atTop := by
      refine le_trans (le_of_eq ?_) (hrich i hi)
      have hm : Measurable fun μ : Cloud => ∫⁻ v, relativePoint (dens μ v) (g v) := by
        have : Measurable fun q : Cloud × Vel => relativePoint (dens q.1 q.2) (g q.2) :=
          (relativePoint_borel).comp (dens_meas.prodMk ((maxwell_state u hθ).1.1.comp measurable_snd))
        exact this.lintegral_prod_right'
      rw [← hXl i hi,lintegral_map hm (hXt i)]
      refine lintegral_congr_ae ?_
      filter_upwards [hXg] with ω hω
      have hw := hω.2.weak.2.2.1 i hi
      have := (state_excess h0.state hw.1 hw.2.1 (hω.2.fin i hi) (weak_moments h0.state hω.2.weak hi)).1
      rw [eg] at this
      rw [eg]
      exact this.symm
    have h₂ : (∫⁻ ω, (∫⁻ τ in Ioc (0:ℝ) i, productionB (power γ b) (dens (X ω τ))) ∂ρ) ≤ liminf (fun k => ∫⁻ τ in Ioc (0:ℝ) i, d k τ) atTop := by
      rw [lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioc (0:ℝ) i)) (f := fun ω τ => productionB (power γ b) (dens (X ω τ))) hjoint.aemeasurable]
      refine (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_).trans (lintegral_liminf_le hdm)
      exact (hDmq τ hτ.1.le).le.trans (hlow τ hτ.1.le)
    have h₃ : (∫⁻ ω, (ENNReal.ofReal (entropy (dens (X ω i)) - entropy (associated f₀)) +
        (∫⁻ τ in Ioc (0:ℝ) i, productionB (power γ b) (dens (X ω τ)))) ∂ρ) ≤ K₀ := by
      rw [lintegral_add_left hm₁]
      refine (liminf_pair h₁ h₂).trans ?_
      have hl : Tendsto (fun k => relativeN (P (p k) 0) g) atTop (𝓝 K₀) := by
        have := (ENNReal.continuous_ofReal.tendsto _).comp ((h0.relative_limit hθ eg).comp hp.tendsto_atTop)
        simp only [K₀]
        rw [eg]
        exact this.congr fun k => ((hrel k le_rfl).1).symm
      rw [← hl.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun k => (hH (p k)).drop 0 i le_rfl hi)
    have h₄ : ∀ᵐ ω ∂ρ, K₀ ≤ ENNReal.ofReal (entropy (dens (X ω i)) - entropy (associated f₀)) +
        (∫⁻ τ in Ioc (0:ℝ) i, productionB (power γ b) (dens (X ω τ))) := by
      filter_upwards [hXg] with ω hω
      have hw := hω.2.weak.2.2.1 i hi
      have hn := (state_excess h0.state hw.1 hw.2.1 (hω.2.fin i hi) (weak_moments h0.state hω.2.weak hi)).2.1
      have hs := hω.2.start i hi
      have hf := candidate_total (t := (i:ℝ)) hω.2 le_rfl
      change _ ≤ _ + total (productionB (power γ b) ∘ fun t => dens (X ω t)) 0 i
      rw [← ENNReal.ofReal_toReal hf.ne,← ENNReal.ofReal_add hn ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h₅ := ae_eq_of_ae_le_of_lintegral_le h₄ (by simp [K₀]) (hm₁.add hm₂).aemeasurable (h₃.trans (by simp))
    exact h₅.mono fun ω h => h.symm
  have hS : ∀ᵐ ω ∂ρ, Full γ b f₀ (fun t => dens (X ω t)) := by
    filter_upwards [hXg,ae_all_iff.mpr hloss] with ω hω hl
    refine candidate_full hω.2 (settles f₀ h0.state _ hω.2) fun i _ => ?_
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have hw := hω.2.weak.2.2.1 i hi
    have hn := (state_excess h0.state hw.1 hw.2.1 (hω.2.fin i hi) (weak_moments h0.state hω.2.weak hi)).2.1
    have hf := candidate_total (t := (i:ℝ)) hω.2 le_rfl
    have h₁ := hl i
    change _ + total (productionB (power γ b) ∘ fun t => dens (X ω t)) 0 i = _ at h₁
    rw [← ENNReal.ofReal_toReal hf.ne,← ENNReal.ofReal_add hn ENNReal.toReal_nonneg] at h₁
    have h₀ : 0 ≤ entropy f₀ - entropy (associated f₀) :=
      (state_excess h0.state h0.state.1 h0.state.2.1 h0.state.2.2 ⟨rfl,rfl,rfl⟩).2.1
    have := (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hn ENNReal.toReal_nonneg) h₀).mp h₁
    linarith
  let h (t : ℝ) := ∫ ω, entropy (dens (X ω t)) ∂ρ
  have hem (t : ℝ) : Measurable (fun ω => entropy (dens (X ω t))) := entropy_dens_meas.comp (hXt t)
  have hzero : ∀ f, Full γ b f₀ f → entropy (f 0) = entropy f₀ := fun f hf => entropy_congr hf.1.1.1
  have hent (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂ρ, 0 ≤ entropy (dens (X ω t)) - entropy (associated f₀) ∧
      entropy (dens (X ω t)) ≤ entropy f₀ := by
    filter_upwards [hS] with ω hω
    refine ⟨(Full.tail h0.state hω ht).2.1,?_⟩
    obtain ⟨_,h₂⟩ := hω.1.2.1 (t+1) (by linarith)
    have h₃ := (h₂ 0 t le_rfl ht (by linarith)).2
    rw [hzero _ hω] at h₃
    have := ENNReal.toReal_nonneg (a := total (productionB (power γ b) ∘ fun t => dens (X ω t)) 0 t)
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
  have hblend : Blend True 0 .landau f₀ Dm h := by
    refine ⟨fun t ht => ?_,fun t ht => ?_,?_⟩
    · have : h t - entropy (associated f₀) = ∫ ω, (entropy (dens (X ω t)) - entropy (associated f₀)) ∂ρ := by
        rw [integral_sub (hei t ht) (integrable_const _)]; simp [h]
      rw [this]
      exact integral_nonneg_of_ae ((hent t ht).mono fun ω h => h.1)
    · have h₁ : (∫⁻ τ in Ioi t, Dm τ) = ∫⁻ ω, (∫⁻ τ in Ioi t, productionB (power γ b) (dens (X ω τ))) ∂ρ :=
        (lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioi t)) (f := fun ω τ => productionB (power γ b) (dens (X ω τ))) hjoint.aemeasurable).symm
      have h₂ : (∫⁻ ω, (∫⁻ τ in Ioi t, productionB (power γ b) (dens (X ω τ))) ∂ρ) = ∫⁻ ω, ENNReal.ofReal (entropy (dens (X ω t)) - entropy (associated f₀)) ∂ρ :=
        lintegral_congr_ae (hS.mono fun ω hω => (Full.tail h0.state hω ht).2.2)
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
  have hunif := uniform_sway hH₀ hB h0 hp hDmm.aemeasurable hblend hconv
  refine ⟨Ω,mΩ,ρ,X,⟨hρ,hX,hXg.mono fun ω h => h.1,hS,fun hg q hq t ht => ?_⟩,hunif,?_⟩
  · have e : (∫⁻ ω, gauge q (X ω t) ∂ρ) = ∫⁻ μ, gauge q μ ∂(Q t : Measure Cloud) := by
      rw [← hXl t (le_of_lt ht),lintegral_map (gauge_borel q) (hXt t)]
    rw [e]
    exact hlaws.gain hg q hq t ht
  refine ⟨Ω,mΩ,ρ,fun ω t => dens (X ω t),hρ,hS,?_,fun t ht => ⟨?_,?_,hei t ht,fun Φ hΦ => ?_⟩,
    hunif,?_,fun k => ?_,?_,fun k => ?_,?_⟩
  · exact dens_meas.comp ((hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  · exact hS.mono fun ω hω => (Full.tail h0.state hω ht).1
  · exact (hdmeas.comp (hXt t)).aemeasurable
  · have hc := lawTest_cont hΦ
    obtain ⟨c,hcb⟩ := hΦ.1
    have hae : (fun ω => Φ (densityLaw (dens (X ω t)))) =ᵐ[ρ] fun ω => Φ ((X ω t : Cloud) : Measure Vel) := by
      filter_upwards [hXg] with ω hω
      rw [← dens_spec (hω.1 t ht)]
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

end Kinetic.NoCut
end
