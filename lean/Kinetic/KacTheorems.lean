module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSequence
public import Kinetic.KacRelax
public import Kinetic.KacChaos
public import Kinetic.KacEnd
public import Kinetic.KacGrazeMotor
public import Kinetic.KacSuperLandau
public import Kinetic.LandauComplete
public import Kinetic.EquilibriumResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density}

/-- Every solution for all times has an entropy that tends to the one of the Maxwellian. -/
theorem settle_of_global (hl : -4 ≤ γ) (hu : γ < 0) {K : Dynamics} (hK : Active K) (h0 : ProbState f₀) {f : Path}
    (hf : fromData f₀ f) (hg : Global γ K f) : Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀))) := by
  have hm : 0 < mass (f 0) := by
    have : mass (f 0) = mass f₀ := integral_congr_ae hf
    rw [this,h0.2.1]; exact one_pos
  have h := (equilibrium_result γ hl hu K hK f hg hm).2.1
  rwa [associated_congr hf] at h

theorem fuel_boltzmann (sp : Superposition) (h : Soft γ b f₀) : Fuel γ (.boltzmann b) (globalB (power γ b) f₀) f₀ := by
  obtain ⟨hl,hu,hb,hp,h0⟩ := h
  refine ⟨fun P hP μ₀ hμ₀ hP0 hac hD heq => ?_,fun f hf T hT => boltzmann_balance hl hu hb (hf.2 T hT),
    fun f hf => settle_of_global hl hu (K := .boltzmann b) ⟨hb,hp⟩ h0 hf.1 (fun T hT => hf.2 T hT),fun f hf => hf.1⟩
  obtain ⟨χ,hχ⟩ := exists_rich
  refine random_boltzmann sp hl hu hb h0 hP hμ₀ hP0 (fun t ht => (hac t ht).mono fun μ h => h.2) ?_ hD hχ
    fun m ψ hψ s t hs hst => heq m ψ (fun i => χ i) hψ (fun i => hχ.test i) s t hs hst
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hac t (le_of_lt ht)).mono fun μ h => h.1

theorem fuel_landau (sp : Superposition) (hl : -4 ≤ γ) (hu : γ < 0) (h0 : ProbState f₀) : Fuel γ .landau (globalL γ f₀) f₀ := by
  refine ⟨fun P hP μ₀ hμ₀ hP0 hac hD heq => ?_,fun f hf T hT => (entropy_balance γ hl hu T hT).2 f (hf.2 T hT),
    fun f hf => settle_of_global hl hu (K := .landau) trivial h0 hf.1 (fun T hT => hf.2 T hT),fun f hf => hf.1⟩
  obtain ⟨χ,hχ⟩ := exists_rich
  refine random_landau sp hl hu h0 hP hμ₀ hP0 (fun t ht => (hac t ht).mono fun μ h => h.2) ?_ hD hχ
    fun m ψ hψ s t hs hst => heq m ψ (fun i => χ i) hψ (fun i => hχ.test i) s t hs hst
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hac t (le_of_lt ht)).mono fun μ h => h.1

/-! ### Passage between two versions of the particle densities -/

theorem production_congr {n : ℕ} {B : Kernel} (hB : Measurable (Function.uncurry B)) {F G : Law (n+2)} (hF : Measurable F)
    (hG : Measurable G) (h : F =ᵐ[volume] G) : productionN B F = productionN B G := by
  rw [production_join hB hF,production_join hB hG]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Flow.before_ae h,Flow.after_ae h] with q h₁ h₂
  rw [h₁,h₂]

theorem finite_congr {N : ℕ} {F G : Law N} (h : F =ᵐ[volume] G) (hF : FiniteN F) : FiniteN G :=
  ⟨hF.1.congr (h.mono fun V hV => by simp only [hV]),hF.2.congr (h.mono fun V hV => by simp only [hV])⟩

theorem micro_congr {N : ℕ} {F G : Law N} (h : F =ᵐ[volume] G) (Φ : Distribution → ℝ) : microscopic F Φ = microscopic G Φ :=
  integral_congr_ae (h.mono fun V hV => by simp only [hV])

theorem entropyN_congr {N : ℕ} {F G : Law N} (h : F =ᵐ[volume] G) : entropyN F = entropyN G := by
  unfold entropyN
  rw [integral_congr_ae (h.mono fun V hV => by simp only [hV] : (fun V => F V * Real.log (F V)) =ᵐ[volume] fun V => G V * Real.log (G V))]

theorem energyN_congr {N : ℕ} {F G : Law N} (h : F =ᵐ[volume] G) : energyN F = energyN G := by
  unfold energyN
  rw [integral_congr_ae (h.mono fun V hV => by simp only [hV] : (fun V => (∑ i, ‖V i‖^2) * F V) =ᵐ[volume] fun V => (∑ i, ‖V i‖^2) * G V)]

theorem starts_congr {n : ℕ → ℕ} {A A' : ∀ k, Law (n k + 2)} (h : ∀ k, A' k =ᵐ[volume] A k) (hs : ∀ k, SymmetricProb (A' k))
    (hA : Starts f₀ A) : Starts f₀ A' := by
  refine ⟨hA.state,hs,fun k => finite_congr (h k).symm (hA.fin k),fun Φ hΦ => ?_,?_,?_⟩
  · exact (hA.law Φ hΦ).congr fun k => micro_congr (h k).symm Φ
  · exact hA.heat.congr fun k => energyN_congr (h k).symm
  · exact hA.ent.congr fun k => entropyN_congr (h k).symm

theorem sequence_congr {S : SolClass} {D : Dissipation} {n : ℕ → ℕ} {B : ℕ → Kernel} {P P' : ∀ k, ℝ → Law (n k + 2)} {p : ℕ → ℕ}
    (hB : ∀ k, Measurable (Function.uncurry (B k))) (hm : ∀ k t, 0 ≤ t → Measurable (P k t)) (hm' : ∀ k t, 0 ≤ t → Measurable (P' k t))
    (h : ∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) (hS : SequenceLimit S D B P' p) : SequenceLimit S D B P p := by
  obtain ⟨Ω,mΩ,μ,f,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hS
  have hp (k) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : productionN (B (p k)) (P' (p k) t) = productionN (B (p k)) (P (p k) t) :=
    production_congr (hB _) (hm' _ t ht) (hm _ t ht) (h _ t ht)
  have hae (k) : (fun t => productionN (B (p k)) (P' (p k) t)) =ᵐ[volume.restrict (Ici 0)] fun t => productionN (B (p k)) (P (p k) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact hp k t ht
  refine ⟨Ω,mΩ,μ,f,h₁,h₂,h₃,fun t ht => ⟨(h₄ t ht).1,(h₄ t ht).2.1,(h₄ t ht).2.2.1,fun Φ hΦ => ⟨((h₄ t ht).2.2.2 Φ hΦ).1,?_⟩⟩,?_,h₆,
    fun k => (h₇ k).congr (hae k),h₈,fun k => ?_,?_⟩
  · exact ((h₄ t ht).2.2.2 Φ hΦ).2.congr fun k => micro_congr (h _ t ht) Φ
  · exact h₅.congr (Eventually.of_forall fun k t ht => entropyN_congr (h _ t ht))
  · rw [← lintegral_congr_ae (hae k)]; exact h₉ k
  · refine h₁₀.congr fun k => lintegral_congr_ae ?_
    filter_upwards [hae k] with t ht
    rw [ht]

theorem moves_sym {R : ℝ≥0∞ → Kernel} {r : ℝ≥0∞} {N : ℕ} {P : ℝ → Law N} (h : Moves R r P) {t : ℝ} (ht : 0 ≤ t) : SymmetricProb (P t) := by
  unfold Moves at h
  split_ifs at h
  · exact h.1 t ht
  · exact (h.2 t ht).1

/-- Theorem 1.4 for free sequences of particle systems. -/
theorem sequence_theorem (sp : Superposition) (h : Soft γ b f₀) : SequenceTheorem γ b f₀ := by
  intro n r P hn _ hr h0 hM
  obtain ⟨hl,hu,hb,hp,hs⟩ := h
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state hs
  obtain ⟨P',hae,⟨C,hC,hL⟩,hH,hmod,heq⟩ := mixed_inputs hl hu hb hn hr h0 hM
  have hstart : Starts f₀ (fun k => P' k 0) := starts_congr (fun k => hae k 0 le_rfl) (fun k => (hH k).sym 0 le_rfl) h0
  have M : Motor γ (.boltzmann b) (associated f₀) (fun k => cutoff γ b (r k)) P' := by
    refine ⟨hn,fun k => cutoff_meas hb.1 _,hH,hmod,fun p hp t ht R hR => ?_,heq,production_cloud γ hb.1⟩
    exact production_lower hb.1 hθ (hn.comp hp.tendsto_atTop) (hr.comp hp.tendsto_atTop) (fun k => (hH (p k)).sym t ht)
      (fun k => by rw [← eg]; exact (herd_sober (hH (p k)) (hL (p k)) ht).level.1) hR
  obtain ⟨h₁,p,hp,h₂⟩ := sequence_limit M hstart (fuel_boltzmann sp ⟨hl,hu,hb,‹0 < angularMoment b 2›,hs⟩)
  exact ⟨fun k t ht => finite_congr (hae k t ht) (h₁ k t ht),p,hp,
    sequence_congr (fun k => cutoff_meas hb.1 _) (fun k t ht => (moves_sym (hM k) ht).1) (fun k t ht => ((hH k).sym t ht).1) hae h₂⟩

/-- Theorem 1.4. -/
theorem limit_result (sp : Superposition) : thmLimit := limit_of_core fun _ _ _ h => sequence_theorem sp h

/-- Theorem 1.3. -/
theorem relax_result (sp : Superposition) : thmRelax := relaxation_of_core fun _ _ _ h => sequence_theorem sp h

/-- Theorem 1.5. -/
theorem chaos_result (sp : Superposition) : thmChaos := chaos_of_core fun _ _ _ h => sequence_theorem sp h

end Kinetic.Kac
end
