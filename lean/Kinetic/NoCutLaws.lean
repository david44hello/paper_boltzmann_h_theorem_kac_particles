module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsLimit
public import Kinetic.NoCutLawsStill
public import Kinetic.KacTheorems

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! ### The lower bound for the production -/

theorem cut_hard {γ : ℝ} (b : ℝ → ℝ) (r : ℝ≥0∞) (k : Vel) (σ : Direction) :
    0 ≤ cutoff γ b r k σ ∧ cutoff γ b r k σ ≤ hardCut γ b r k σ := by
  have hp : 0 ≤ ‖k‖^γ := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hr : r = ⊤
  · simp only [cutoff,hardCut,if_pos hr]
    exact ⟨mul_nonneg hp (le_max_left _ _),le_rfl⟩
  · simp only [cutoff,hardCut,if_neg hr]
    have hm : 0 ≤ min (max 0 (b (angle k σ))) r.toReal := le_min (le_max_left _ _) ENNReal.toReal_nonneg
    exact ⟨mul_nonneg (le_min hp ENNReal.toReal_nonneg) hm,mul_le_mul_of_nonneg_right (min_le_left _ _) hm⟩

theorem production_up {n : ℕ} (γ : ℝ) (b : ℝ → ℝ) (r : ℝ≥0∞) {Q : Law (n+2)} (h0 : ∀ V, 0 ≤ Q V) :
    productionN (cutoff γ b r) Q ≤ productionN (hardCut γ b r) Q := by
  unfold productionN
  rw [dif_pos (show 2 ≤ n+2 by omega),dif_pos (show 2 ≤ n+2 by omega)]
  refine ENNReal.div_le_div_right (lintegral_mono fun V => lintegral_mono fun σ => ?_) 4
  have h := cut_hard (γ := γ) b r (V ⟨0,by omega⟩ - V ⟨1,by omega⟩) σ
  exact Kac.Plane.diss_mono h.1 h.2 (h0 _) (h0 _)

/-! ### The equation with and without a cut-off -/

section equation
variable {m : ℕ} {γ κ q β E c c' C θ r₀ : ℝ} {b : ℝ → ℝ} {Γ : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P P' : ∀ k, ℝ → Law (n k + 2)} {Q : ℝ → ProbabilityMeasure Cloud} {f₀ : Density}

/-- A bound for short times, symmetric in the times. -/
theorem both_orders {F : ℝ → ℝ} {δ ε : ℝ} (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ s+δ → |F t - F s| ≤ ε) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : |x-y| ≤ δ) : |F x - F y| ≤ ε := by
  have h₁ := abs_le.mp hxy
  rcases le_total y x with h' | h'
  · exact h y x hy h' (by linarith)
  · rw [abs_sub_comm]
    exact h x y hx h' (by linarith)

/-- The limit equation for a sequence of systems, some of them without a cut-off. -/
theorem hard_version_equation (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hθ : 0 < θ) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hC : 0 ≤ C) (hΓ : ∀ x y : ℝ, 0 < x → x ≤ y → Γ y ≤ Γ x) (hF : Feeds γ b κ q β E c Γ r₀) (hn : Tendsto n atTop atTop)
    (hr0 : ∀ k, 0 < r k) (hr : Tendsto r atTop (𝓝 ⊤)) (hP : ∀ k, HardVersion γ b (maxwellian 1 u θ) (r k) (P k) (P' k))
    (hL : ∀ k, Level (maxwellian 1 u θ) C (P' k 0)) (hsp : Tendsto (fun k => spill E (P' k 0)) atTop (𝓝 0))
    (hQ : ∀ t ≥ 0, Tendsto (fun k => cloudLaw (P' k t)) atTop (𝓝 (Q t)))
    (hac : ∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀))
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    (hG : ∀ t > 0, (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal (c'*(1+t^(-β))))
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => Kac.avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud) := by
  classical
  obtain ⟨d,hd0,hd⟩ := time_seq
  have hex (k : ℕ) := (hP k).close ((Finset.range (k+1)).image d) (by
    intro t ht
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ht
    exact hd0 i) (1/((k:ℝ)+1)) (by positivity) k
  choose ρ hρ hρr U hU hW hUM hU0 hUc using hex
  have hρ' : Tendsto ρ atTop (𝓝 ⊤) := by
    have h₁ : Tendsto (fun k : ℕ => min (r k) (ENNReal.ofReal k)) atTop (𝓝 ⊤) := by
      have h₂ : Tendsto (fun k : ℕ => ENNReal.ofReal k) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
      simpa using hr.min h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds hρr fun _ => le_top
  have hUL (k) : Level (maxwellian 1 u θ) C (U k 0) := level_congr (hU0 k) (hL k)
  have hUsp : Tendsto (fun k => spill E (U k 0)) atTop (𝓝 0) := hsp.congr fun k => (spill_congr (hU0 k) E).symm
  have hUF : ∀ᶠ k in atTop, Fed γ κ q β E c Γ (U k) := by
    filter_upwards [hρ'.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := max r₀ 1)))] with k hk
    have h₁ : 0 < ENNReal.ofReal (max r₀ 1) := ENNReal.ofReal_pos.mpr (lt_max_of_lt_right one_pos)
    exact hF _ _ _ (hρ k).ne (h₁.trans hk) ((ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans hk.le) (hU k).sym (hUM k)
  have hrl : ∀ᶠ k in atTop, ENNReal.ofReal r₀ ≤ r k :=
    (hr.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r₀)))).mono fun k hk => hk.le
  -- the laws have the same limits
  have hlaw (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun k => cloudLaw (U k t)) atTop (𝓝 (Q t)) := by
    have hQw : (∫⁻ μ, warmth μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal (max (energy f₀) C) := by
      refine (lintegral_mono_ae ((hac t ht).mono fun μ hμ => hμ.2)).trans ?_
      rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine law_tendsto (C := max (energy f₀) C) (hC.trans (le_max_right _ _)) (fun k => (law_warmth (herd_sober (hU k) (hUL k) ht)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hQw fun m ψ hψ => ?_
    have hφ := firsts_test m
    obtain ⟨y,hy⟩ := cyl_bdd hψ hφ
    have hy0 : 0 ≤ y := (abs_nonneg _).trans (hy (cloud (n := 0) 0))
    have hmm := (cyl_cont hψ hφ).measurable
    have ha (k) : (∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (U k t) : Measure Cloud)) = ∫ V, U k t V * cyl ψ (firsts m) (cloud V) :=
      cloudLaw_integral ((hU k).sym t ht) hmm
    simp_rw [ha]
    have hp : Tendsto (fun k => ∫ V, P' k t V * cyl ψ (firsts m) (cloud V)) atTop (𝓝 (∫ μ, cyl ψ (firsts m) μ ∂(Q t : Measure Cloud))) :=
      average_limit (fun k => (hP k).herd.sym t ht) (hQ t ht) (cyl_cont hψ hφ) ⟨y,hy⟩
    rw [Metric.tendsto_nhds] at hp ⊢
    intro ε hε
    obtain ⟨δ₁,hδ₁,μ₁,hμ₁,m₁⟩ := near_sway hm hb hγ hψ hφ hc C E Γ (show 0 < ε/8 by positivity)
    obtain ⟨δ₂,hδ₂,μ₂,hμ₂,m₂⟩ := version_sway hm hb hγ hψ hφ hc C E hF (show 0 < ε/8 by positivity)
    obtain ⟨i,hi⟩ := hd t ht (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    have hgap : Tendsto (fun k : ℕ => y * (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul y
    filter_upwards [hp (ε/4) (by positivity),hgap.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
      eventually_ge_atTop i,hUF,hrl,hUsp.eventually (gt_mem_nhds hμ₁),hsp.eventually (gt_mem_nhds hμ₂)] with k h₃ h₄ h₅ e₁ e₂ e₃ e₄
    have h₆ : |(∫ V, U k (d i) V * cyl ψ (firsts m) (cloud V)) - ∫ V, P' k (d i) V * cyl ψ (firsts m) (cloud V)| ≤ y * (1/((k:ℝ)+1)) :=
      (mean_gap ((hU k).sym _ (hd0 i)) ((hP k).herd.sym _ (hd0 i)) hmm hy).trans
        (mul_le_mul_of_nonneg_left (hUc k _ (Finset.mem_image_of_mem d (Finset.mem_range.mpr (by omega)))) hy0)
    have h₇ := both_orders (F := fun τ => ∫ V, U k τ V * cyl ψ (firsts m) (cloud V))
      (m₁ _ _ _ _ (hρ k).ne (hU k) (hW k) (hUL k) e₁ e₃.le) (hd0 i) ht (hi.le.trans (min_le_left _ _))
    have h₈ := both_orders (F := fun τ => ∫ V, P' k τ V * cyl ψ (firsts m) (cloud V))
      (m₂ _ _ _ _ _ (hr0 k) e₂ (hP k) (hL k) e₄.le) (hd0 i) ht (hi.le.trans (min_le_right _ _))
    rw [Real.dist_eq] at h₃ ⊢
    have k₁ := abs_le.mp h₆
    have k₂ := abs_le.mp h₇
    have k₃ := abs_le.mp h₈
    have k₄ := abs_lt.mp h₃
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  -- continuity at the time zero
  have h00 : Tendsto (fun s => ∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) (𝓝[>] 0) (𝓝 (∫ μ, cyl ψ φ μ ∂(Q 0 : Measure Cloud))) := by
    obtain ⟨y,hy⟩ := cyl_bdd hψ hφ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,μ,hμ,m₂⟩ := version_sway hm hb hγ hψ hφ hc C E hF (show 0 < ε/2 by positivity)
    filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
    have l₁ := average_limit (fun k => (hP k).herd.sym x hx.1.le) (hQ x hx.1.le) (cyl_cont hψ hφ) ⟨y,hy⟩
    have l₂ := average_limit (fun k => (hP k).herd.sym 0 le_rfl) (hQ 0 le_rfl) (cyl_cont hψ hφ) ⟨y,hy⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (le_of_tendsto (l₁.sub l₂).abs ?_) (half_lt_self hε)
    filter_upwards [hrl,hsp.eventually (gt_mem_nhds hμ)] with k e₂ e₄
    exact m₂ _ _ _ _ _ (hr0 k) e₂ (hP k) (hL k) e₄.le 0 x le_rfl hx.1.le (by rw [zero_add]; exact hx.2)
  exact hard_equation hm hb hγ hθ hc hc' hΓ hUF hn (fun k => (hρ k).ne) hρ' hU hW hUL hUsp hlaw hac hD hG hψ hφ h00 hs hst

end equation

/-! ### All facts about one sequence -/

theorem gauge_two (μ : Cloud) {p : ℝ} (h0 : 0 ≤ p) (h2 : p ≤ 2) : gauge p μ ≤ 1 + warmth μ := by
  have hc : (1:ℝ≥0∞) = ∫⁻ _, 1 ∂(μ : Measure Vel) := by simp
  unfold gauge warmth
  nth_rewrite 1 [hc]
  rw [← lintegral_add_left measurable_const]
  refine lintegral_mono fun v => ?_
  dsimp only
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx := norm_nonneg v
  rcases le_total ‖v‖ 1 with h' | h'
  · exact (Real.rpow_le_one hx h' h0).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le h' h2).trans (le_add_of_nonneg_left zero_le_one)

theorem drives_hard {γ : ℝ} {b : ℝ → ℝ} (h : Steep γ b) (hv : Versions γ b) (hg : 0 < γ → Gains γ b) : Drives γ b := by
  intro E₀
  let E := E₀ + 1
  obtain ⟨C,r₀,hC⟩ : ∃ C : ℝ → ℝ, ∃ r₀ : ℝ, 0 < γ → ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)),
      0 < r → ENNReal.ofReal r₀ ≤ r → Moves (hardCut γ b) r P → ∀ q > 2, ∀ t > 0,
        (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (P t)) ≤ gainBound γ C q t := by
    by_cases hγ : 0 < γ
    · obtain ⟨C,r₀,h⟩ := hg hγ E
      exact ⟨C,r₀,fun _ => h⟩
    · exact ⟨fun _ => 0,0,fun h => absurd h hγ⟩
  refine ⟨C,fun f₀ h0 hE₀ n r P hn hr hr' hS hM => ?_⟩
  have hE : energy f₀ + 1 ≤ E := by simp only [E]; linarith
  have he0 : 0 ≤ energy f₀ := integral_nonneg fun v => mul_nonneg (by positivity) (h0.1.2.1 v)
  obtain ⟨κ,q,β,c,Γ,hm,hc,hΓ,hpos,hzero,hF⟩ := menu_exists h E hC
  obtain ⟨u,θ,hθ,eg,-⟩ := associated_state h0
  obtain ⟨Cl,hCl,hL⟩ := hS.level hθ eg
  choose P' hP using fun k => hv (n k) (r k) (P k) (hr k) (hM k) u θ hθ ((hL k).1.trans_lt ENNReal.ofReal_lt_top)
    ((hL k).2.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top))
  have hb := h.ang.1
  have hH (k) := (hP k).herd
  have hL' (k) : Level (maxwellian 1 u θ) Cl (P' k 0) := level_congr ((hP k).same 0 le_rfl) (hL k)
  have hS' : Starts f₀ (fun k => P' k 0) := starts_congr (fun k => (hP k).same 0 le_rfl) (fun k => (hH k).sym 0 le_rfl) hS
  have hsp := spill_limit hS' hE
  have hrl : ∀ᶠ k in atTop, ENNReal.ofReal r₀ ≤ r k :=
    (hr'.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r₀)))).mono fun k hk => hk.le
  have hgain (hγ : 0 < γ) (q : ℝ) (hq : q > 2) (t : ℝ) (ht : t > 0) : ∀ᶠ k in atTop,
      (∫⁻ V in calmSet (n k) E, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (P' k t)) ≤ gainBound γ C q t := by
    filter_upwards [hrl] with k hk
    have e : lawOf (P' k t) = lawOf (P k t) :=
      withDensity_congr_ae (((hP k).same t (le_of_lt ht)).mono fun V hV => by dsimp only; rw [hV])
    rw [e]
    exact hC hγ _ _ _ (hr k) hk (hM k) q hq t ht
  refine ⟨P',fun k => (hP k).same,hn,fun k => by rw [eg]; exact hH k,fun m ψ φ hψ hφ ε hε => ?_,fun p hp t ht R hR => ?_,
    fun p hp Q hQ hT => ?_⟩
  · obtain ⟨δ,hδ,μ,hμ,h'⟩ := version_sway hm hb h.lo hψ hφ hc Cl E hF hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hrl,hsp.eventually (gt_mem_nhds hμ)] with k h₁ h₂
    exact h' _ _ _ _ _ (hr k) h₁ (hP k) (hL' k) h₂.le
  · refine (production_lower hb hθ (hn.comp hp.tendsto_atTop) (hr'.comp hp.tendsto_atTop) (fun k => (hH (p k)).sym t ht)
      (fun k => (herd_sober (hH (p k)) (hL' (p k)) ht).level.1) hR).trans ?_
    exact liminf_le_liminf (Eventually.of_forall fun k => production_up γ b _ ((hH (p k)).sym t ht).2.1)
  · have hpt := hp.tendsto_atTop
    have hSp := starts_comp hS' hpt
    have hspp := hsp.comp hpt
    have hw (t : ℝ) (ht : t ≥ 0) : ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), warmth μ ≤ ENNReal.ofReal (energy f₀) :=
      (hT.dens t ht).mono fun μ hμ => hμ.2
    have hspt (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun k => spill E (P' (p k) t)) atTop (𝓝 0) :=
      hspp.congr fun k => (spill_same (hH (p k)) E ht).symm
    have gain (hγ : 0 < γ) (q : ℝ) (hq : q > 2) (t : ℝ) (ht : t > 0) :
        (∫⁻ μ, gauge q μ ∂(Q t : Measure Cloud)) ≤ gainBound γ C q t :=
      gain_limit (by linarith) (fun k => (hH (p k)).sym t (le_of_lt ht)) (hQ t (le_of_lt ht)) (hspt t (le_of_lt ht))
        (hpt.eventually (hgain hγ q hq t ht))
    refine ⟨fun t ht => still_limit (P := fun k => P' (p k)) hSp (fun k => hH (p k)) hE ht (hQ t ht) (hw t ht),gain,fun hγ t ht => ?_,
      fun m ψ φ hψ hφ s t hs hst => ?_⟩
    · exact warm_limit (P := fun k => P' (p k)) hSp (fun k => hH (p k)) hE (le_of_lt ht) (hQ t (le_of_lt ht)) ENNReal.ofReal_ne_top
        (hpt.eventually (hgain hγ 3 (by norm_num) t ht)) (hw t (le_of_lt ht))
    · obtain ⟨c',hc',hG⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ ∀ t > 0, (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal (c'*(1+t^(-β))) := by
        rcases h.lo.eq_or_lt with h₀ | h₀
        · refine ⟨1+energy f₀,by positivity,fun t ht => ?_⟩
          have hk : γ+κ ≤ 2 := by rw [← h₀,zero_add]; exact hm.k2
          have h₁ : (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ ∫⁻ _ : Cloud, ENNReal.ofReal (1+energy f₀) ∂(Q t : Measure Cloud) := by
            refine lintegral_mono_ae ((hw t (le_of_lt ht)).mono fun μ hμ => (gauge_two μ (add_nonneg h.lo hm.k0) hk).trans ?_)
            rw [ENNReal.ofReal_add zero_le_one he0,ENNReal.ofReal_one]
            exact add_le_add le_rfl hμ
          refine h₁.trans ?_
          rw [lintegral_const,measure_univ,mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ t^(-β) := Real.rpow_nonneg (le_of_lt ht) _
          nlinarith
        · obtain ⟨hp2,hβ⟩ := hpos h₀
          refine ⟨|C (γ+κ)|,abs_nonneg _,fun t ht => (gain h₀ _ hp2 t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
          have e : -(γ+κ-2)/γ = -β := by rw [hβ]; exact neg_div _ _
          rw [e]
          have : 0 ≤ t^(-β) := Real.rpow_nonneg (le_of_lt ht) _
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      exact hard_version_equation (P := fun k => P (p k)) (P' := fun k => P' (p k)) hm hb h.lo hθ hc hc' hCl hΓ hF (hn.comp hpt)
        (fun k => hr (p k)) (hr'.comp hpt) (fun k => hP (p k)) (fun k => hL' (p k)) hspp hQ hT.dens hT.prod hG hψ hφ hs hst

end Kinetic.NoCut
end
