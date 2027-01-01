module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPrintedA

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {n : ℕ → ℝ≥0∞} {F : Ensemble} {N : ℕ → ℕ}
  {P : ℝ → ProbabilityMeasure (ProbabilityMeasure Vel)}

/-! ### The systems of the setting and their limit -/

/-- Versions of the systems with all properties that the proofs use. -/
theorem Setting.motor (h : Setting γ b f₀ n F N P) : ∃ (m : ℕ → ℕ) (r : ℕ → ℝ≥0∞) (P' : ∀ k, ℝ → Law (m k + 2)),
    Motor γ (.boltzmann b) (associated f₀) (fun k => cutoff γ b (r k)) P' ∧ Starts f₀ (fun k => P' k 0) ∧
      ∀ t ≥ 0, Tendsto (fun k => cloudLaw (P' k t)) atTop (𝓝 (P t)) := by
  obtain ⟨hl,hu,hb,hp,hs⟩ := h.soft
  let m (k : ℕ) := N (k+2) - 2
  have hge (k : ℕ) : k+2 ≤ N (k+2) := h.sub.id_le _
  have hm (k : ℕ) : N (k+2) = m k + 2 := by have := hge k; simp only [m]; omega
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun k => by
    have h₁ := hge k
    have h₂ := hm k
    change k ≤ m k
    omega) tendsto_id
  let r (k : ℕ) := n (m k + 2)
  have hr : Tendsto r atTop (𝓝 ⊤) := h.levels.2.comp (tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hmt)
  have hM (k) : Moves (cutoff γ b) (r k) (F (m k + 2)) := h.evolution (m k + 2) (by omega)
  have h0 := ensemble_starts h.initial hmt
  obtain ⟨u,θ,hθ,eg,-⟩ := associated_state hs
  obtain ⟨P',hae,⟨C,hC,hL⟩,hH,hmod,heq⟩ := mixed_inputs (P := fun k => F (m k + 2)) hl hu hb hmt hr h0 hM
  have hstart : Starts f₀ (fun k => P' k 0) := starts_congr (fun k => hae k 0 le_rfl) (fun k => (hH k).sym 0 le_rfl) h0
  refine ⟨m,r,P',⟨hmt,fun k => cutoff_meas hb.1 _,hH,hmod,fun p hp t ht R hR => ?_,heq,production_cloud γ hb.1⟩,hstart,fun t ht => ?_⟩
  · exact production_lower hb.1 hθ (hmt.comp hp.tendsto_atTop) (hr.comp hp.tendsto_atTop) (fun k => (hH (p k)).sym t ht)
      (fun k => by rw [← eg]; exact (herd_sober (hH (p k)) (hL (p k)) ht).level.1) hR
  · refine LawLimit.tends (n := m) (fun k => (hH k).sym t ht) fun Φ hΦ => ?_
    refine ((h.limit t ht Φ hΦ).comp (tendsto_add_atTop_nat 2)).congr fun k => ?_
    change microscopic (F (N (k+2)) t) Φ = microscopic (P' k t) Φ
    rw [micro_congr (hae k t ht) Φ,hm k]

/-- The limit laws have densities, no more energy than the initial state, and a finite mean production. -/
theorem motor_facts {m : ℕ → ℕ} {B : ℕ → Kernel} {P' : ∀ k, ℝ → Law (m k + 2)}
    (M : Motor γ (.boltzmann b) (associated f₀) B P') (h0 : Starts f₀ (fun k => P' k 0))
    (hP : ∀ t ≥ 0, Tendsto (fun k => cloudLaw (P' k t)) atTop (𝓝 (P t))) :
    (∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀)) ∧
    (∫⁻ τ in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (dens μ) ∂(P τ : Measure Cloud)) < ⊤ := by
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  have hH (k) : Herd (B k) (maxwellian 1 u θ) (P' k) := by have := M.herd k; rwa [eg] at this
  obtain ⟨C,hC,hL⟩ := h0.level hθ eg
  refine ⟨fun t ht => ?_,?_⟩
  · have h₁ := limit_density hθ M.many (fun k => (hH k).sym t ht) (fun k => (herd_sober (hH k) (hL k) ht).level.1) (hP t ht)
    filter_upwards [h₁,sharp_warmth (p := id) h0 hH tendsto_id ht (hP t ht)] with μ h₁ h₂
    exact ⟨h₁.2.1,h₂⟩
  · have hdm (k) : Measurable fun τ => productionN (B k) (P' k τ) := productionN_meas (M.bmeas _) (hH k).meas
    have h₁ : (∫⁻ τ in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (dens μ) ∂(P τ : Measure Cloud)) ≤
        liminf (fun k => ∫⁻ τ in Ioi (0:ℝ), productionN (B k) (P' k τ)) atTop :=
      (setLIntegral_mono' measurableSet_Ioi fun τ hτ => M.lower id strictMono_id τ (le_of_lt hτ) (P τ) (hP τ (le_of_lt hτ))).trans
        (lintegral_liminf_le hdm)
    refine (h₁.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently)).trans_lt (ENNReal.ofReal_lt_top (r := C))
    exact half_le fun T hT => spent (hH k) (hL k) le_rfl hT

/-! ### Proposition 11.1 -/

/-- The right side of the paper and the one of the proofs agree where the production is finite. -/
theorem rate_same {m : ℕ} {ψ : (Fin m → ℝ) → ℝ} {φ : Fin m → Density} {μ : Cloud} (h₁ : (μ : Measure Vel) ≪ volume)
    (h₂ : warmth μ < ⊤) (h₃ : productionB (power γ b) (dens μ) < ⊤) :
    rateOf γ b ψ φ μ = fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) := by
  have hd := density_dens h₁
  have hc : (μ : Measure Vel) ≪ volume ∧ (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂(μ : Measure Vel)) < ⊤ ∧
      productionB (power γ b) (density μ) < ⊤ := ⟨h₁,h₂,by rw [productionB_same γ b hd]; exact h₃⟩
  rw [slope_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e₁ : rightSide γ b (φ i) μ = pairingB γ b (φ i) (dens μ) := by
    rw [rightSide,if_pos hc,pairingB_same γ b (φ i) hd]
  have e₂ : (Pi.single i 1 : Fin m → ℝ) = fun j => if i = j then 1 else 0 := by
    funext j
    rw [Pi.single_apply]
    simp only [eq_comm]
  rw [e₁,mul_comm,e₂]
  rfl

theorem equation_proposition : propCont := by
  intro γ b f₀ n F N P h m ψ φ hψ _ hφ s t hs hst
  obtain ⟨hl,hu,hb,-,-⟩ := h.soft
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  obtain ⟨k,r,P',M,h0,hP⟩ := h.motor
  obtain ⟨hac,hD⟩ := motor_facts M h0 hP
  have hpm := production_cloud γ hb.1
  have heq := M.equation id strictMono_id P hP (energy f₀) hac
    (fun T _ => (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hD) m ψ φ hψ1 hφ s t hs hst.le
  let d (τ : ℝ) := ∫⁻ μ, productionB (power γ b) (dens μ) ∂(P τ : Measure Cloud)
  -- almost all times have a finite mean production
  have hmt : Measurable (fun t => (P (max t 0) : Measure Cloud)) :=
    law_meas (fun k => (M.herd k).meas) (fun k τ hτ => (M.herd k).sym τ hτ) hP
  have hdm : AEMeasurable d (volume.restrict (Ioi 0)) := by
    have h₁ : Measurable fun τ => ∫⁻ μ, productionB (power γ b) (dens μ) ∂(lawKernel P hmt τ) := hpm.lintegral_kernel
    refine h₁.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [lawKernel_at hmt (le_of_lt hτ)]
  have hgood : ∀ᵐ τ ∂volume.restrict (Ioc s t), ∀ᵐ μ : Cloud ∂(P τ : Measure Cloud), (μ : Measure Vel) ≪ volume ∧
      warmth μ ≤ ENNReal.ofReal (energy f₀) ∧ productionB (power γ b) (dens μ) < ⊤ := by
    have hsub : Ioc s t ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt hs hx.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hD.ne),ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    filter_upwards [hac τ (hs.trans h₂.1.le),ae_lt_top hpm h₁.ne] with μ h₃ h₄
    exact ⟨h₃.1,h₃.2,h₄⟩
  refine ⟨?_,heq.trans (integral_congr_ae ?_)⟩
  · obtain ⟨A,hA,hb'⟩ := side_bound hl hu hb hψ1 hφ (energy f₀)
    have h₁ : (∫⁻ τ in Ioc s t, ∫⁻ μ, ENNReal.ofReal |rateOf γ b ψ φ μ| ∂(P τ : Measure Cloud)) ≤
        ∫⁻ τ in Ioc s t, (ENNReal.ofReal A + ENNReal.ofReal A * d τ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hgood] with τ hτ
      rw [← lintegral_const_mul _ hpm]
      have hc : ENNReal.ofReal A = ∫⁻ _ : Cloud, ENNReal.ofReal A ∂(P τ : Measure Cloud) := by simp
      nth_rewrite 1 [hc]
      rw [← lintegral_add_left measurable_const]
      refine lintegral_mono_ae ?_
      filter_upwards [hτ] with μ hμ
      rw [rate_same hμ.1 (hμ.2.1.trans_lt ENNReal.ofReal_lt_top) hμ.2.2]
      refine (ENNReal.ofReal_le_ofReal (hb' μ hμ.1 hμ.2.1 hμ.2.2).2.1).trans (le_of_eq ?_)
      rw [mul_add,mul_one,ENNReal.ofReal_add hA (mul_nonneg hA ENNReal.toReal_nonneg),ENNReal.ofReal_mul hA,
        ENNReal.ofReal_toReal hμ.2.2.ne]
    refine h₁.trans_lt ?_
    rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.add_lt_top.mpr ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    · simp [ENNReal.mul_lt_top]
    · exact (lintegral_mono_set (show Ioc s t ⊆ Ioi 0 from fun x hx => lt_of_le_of_lt hs hx.1)).trans_lt hD
  · filter_upwards [hgood] with τ hτ
    refine integral_congr_ae ?_
    filter_upwards [hτ] with μ hμ
    exact (rate_same hμ.1 (hμ.2.1.trans_lt ENNReal.ofReal_lt_top) hμ.2.2).symm

/-! ### Proposition 11.3 -/

/-- An H-solution is a continuous curve of probability measures. -/
theorem curve_continuous {X : ℝ → Cloud} (hac : ∀ t ≥ 0, (X t : Measure Vel) ≪ volume)
    (h : globalB (power γ b) f₀ (fun t => dens (X t))) : Continuous (fun t : ℝ≥0 => X t) := by
  rw [coords_inducing.continuous_iff]
  refine continuous_pi fun j => ?_
  let φ := tests j
  have hφ : IsTest φ := tests_test j
  have key (T : ℝ) (hT : 0 < T) : ContinuousOn (fun t => Kac.avg φ (X t)) (Icc 0 T) := by
    have hS := h.2 T hT
    have hc := hS.2.2.2
    have hint : IntegrableOn (fun τ => ∫ z, naturalFlux (power γ b) (fun t => dens (X t)) τ z * jump φ z ∂collisionLaw) (Ioc 0 T) := by
      let := collision_sigma_finite
      exact (hc 0 T le_rfl hT le_rfl φ hφ).1.integral_prod_left
    have hp : ContinuousOn (fun x => Kac.avg φ (X 0) + (∫ τ in Ioc 0 x, ∫ z, naturalFlux (power γ b) (fun t => dens (X t)) τ z *
        jump φ z ∂collisionLaw)/4) (Icc 0 T) :=
      continuousOn_const.add ((intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hint)).div_const 4)
    refine hp.congr fun t ht => ?_
    rcases ht.1.eq_or_lt with h' | h'
    · rw [← h']
      simp
    · have h₁ := (hc 0 t le_rfl h' ht.2 φ hφ).2
      have hi (r : ℝ) (hr : r ∈ Icc 0 T) := (hS.1.2.2.1 r hr).2.2.1
      rw [test_difference hφ (hi t ht) (hi 0 ⟨le_rfl,hT.le⟩),← avg_dens (hac t ht.1),← avg_dens (hac 0 le_rfl)] at h₁
      dsimp only
      linarith
  rw [continuous_iff_continuousAt]
  intro t
  have h₁ := key (t+1) (by positivity)
  have h₂ : ContinuousWithinAt (fun t => Kac.avg φ (X t)) (Icc 0 ((t:ℝ)+1)) t := h₁ t ⟨t.2,by linarith⟩
  refine h₂.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.tendsto t,?_⟩)
  filter_upwards [(NNReal.continuous_coe.tendsto t).eventually (Iio_mem_nhds (show (t:ℝ) < t+1 by linarith))] with x hx
  exact ⟨x.2,le_of_lt hx⟩

theorem superposition_proposition (sp : Superposition) : propSuper := by
  classical
  intro γ b f₀ n F N P h
  obtain ⟨k,r,P',M,h0,hP⟩ := h.motor
  obtain ⟨hac,hD⟩ := motor_facts M h0 hP
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  obtain ⟨C,hC,hL⟩ := h0.level hθ eg
  obtain ⟨p,hp,Q,hQc,-,hQl⟩ := M.converge hC (fun k => by rw [eg]; exact hL k)
  have hPQ (t : ℝ) (ht : t ≥ 0) : P t = Q t := tendsto_nhds_unique ((hP t ht).comp hp.tendsto_atTop) (hQl t ht)
  have hPc : ContinuousOn P (Ici 0) := hQc.congr fun t ht => hPQ t ht
  let μ₀ := seed f₀ h0.state
  have hP0 : (P 0 : Measure Cloud) = Measure.dirac μ₀ := by
    rw [tendsto_nhds_unique (hP 0 le_rfl) h0.point]
    rfl
  have heq := M.equation id strictMono_id P hP (energy f₀) hac (fun T _ => (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hD)
  obtain ⟨Ω,mΩ,ρ,X,hρ,hX,hXl,hXg⟩ := (fuel_boltzmann sp h.soft).random P hPc μ₀ rfl hP0 hac hD heq
  obtain ⟨W,hW,hWm,hWg⟩ := hXg.exists_measurable_mem
  let Y (x : Ω) : C(ℝ≥0, ProbabilityMeasure Vel) := if hx : x ∈ W then
    ⟨fun t => X x t,curve_continuous (fun t ht => ((hWg x hx).1 t ht).1) (hWg x hx).2⟩ else ContinuousMap.const _ μ₀
  have hY (x : Ω) (hx : x ∈ W) (t : ℝ≥0) : Y x t = X x t := by simp only [Y,dif_pos hx]; rfl
  have hXt (t : ℝ) : Measurable (fun x => X x t) := hX.comp measurable_prodMk_right
  refine ⟨Ω,mΩ,ρ,Y,hρ,fun t => ?_,fun t => ?_,?_⟩
  · have e : (fun x => Y x t) = fun x => if x ∈ W then X x t else μ₀ := by
      funext x
      by_cases hx : x ∈ W
      · rw [hY x hx,if_pos hx]
      · simp only [Y,dif_neg hx,if_neg hx]
        rfl
    rw [e]
    exact Measurable.ite hWm (hXt t) measurable_const
  · rw [← hXl t t.2]
    exact Measure.map_congr (by filter_upwards [hW] with x hx using hY x hx t)
  · filter_upwards [hW] with x hx
    refine ⟨fun t => dens (X x t),(hWg x hx).2,fun t => ?_⟩
    rw [hY x hx]
    exact dens_spec ((hWg x hx).1 t t.2).1

end Kinetic.Printed
end
