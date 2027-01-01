module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeTime
public import Kinetic.KacFreeEngine
public import Kinetic.KacSequence
public import Kinetic.KacChaos
public import Kinetic.KacEnd
public import Kinetic.RadialTransfer
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path} {P : Ensemble}

/-- The facts about the limit equation with one initial state. -/
structure Bed (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) : Prop where
  state : ProbState f₀
  course : ∀ f, conservative (power γ b) f₀ f → Course γ b f₀ f
  one : ∀ f g, conservative (power γ b) f₀ f → conservative (power γ b) f₀ g → ∀ t ≥ 0, f t =ᵐ[volume] g t
  settle : ∀ f, conservative (power γ b) f₀ f → Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀)))
  tract : ∀ f, conservative (power γ b) f₀ f → ∀ (u : Vel) (θ : ℝ), 0 < θ → associated f₀ = maxwellian 1 u θ → Tract (maxwellian 1 u θ) f

theorem bed_of (hU : UniqueKept) (hM : MomentsKept) (hW : γ = 0 → WarmFree b) (hh : Kinetic.Hard γ b) (h0 : ProbState f₀)
    (hB : ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) : Bed γ b f₀ where
  state := h0
  course f hf := ⟨hf,hB f hf⟩
  one f g hf hg := unique_free hU hh h0 hf hg
  settle f hf := settle_free hM hW hh h0 ⟨hf,hB f hf⟩
  tract f hf u θ hθ hg := tract_free hM hW hh h0 ⟨hf,hB f hf⟩ hθ hg

theorem fuel_free (sp : Superposition) (hh : Kinetic.Hard γ b) (B : Bed γ b f₀) :
    Fuel γ (.boltzmann b) (conservative (power γ b) f₀) f₀ := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  exact ⟨fun Q hQ μ₀ hμ₀ hQ0 hac _ heq => random_hard sp hA B.state Q hQ μ₀ hμ₀ hQ0 hac heq,
    fun f hf => (B.course f hf).bal,B.settle,fun f hf => hf.1⟩

section ensemble
variable (sp : Superposition) (hh : Kinetic.Hard γ b) (B : Bed γ b f₀) (hI : Initial f₀ P) (hM : Master (fun _ => power γ b) P)

include hh hI hM in
theorem herd_ensemble {u : Vel} {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : Herd (power γ b) (maxwellian 1 u θ) (P (k+2)) :=
  herd_free hh.1 hh.2.1 hh.2.2.1.1 hh.2.2.2.2 (hM (k+2) (by omega)) hθ

include hh hI hM in
theorem finite_ensemble : ∀ N ≥ 2, ∀ t ≥ 0, FiniteN (P N t) := by
  intro N hN t ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨u,θ,hθ,-⟩ := associated_state hI.1
  exact herd_finite (u := u) hθ (herd_ensemble hh hI hM hθ k) (hI.2.1 (k+2) (by omega)).2 ht

include hh hI hM in
theorem sym_ensemble : ∀ N ≥ 2, ∀ t ≥ 0, SymmetricProb (P N t) := by
  intro N hN t ht
  exact (hM N hN).2 t ht |>.1

include hh hI hM in
theorem motor_ensemble {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Motor γ (.boltzmann b) (associated f₀) (fun _ => power γ b) (fun k => P (n k + 2)) := by
  obtain ⟨u,θ,hθ,hass,-,-,-⟩ := associated_state hI.1
  obtain ⟨C,_,hL⟩ := (ensemble_starts hI hn).level hθ hass
  have := free_motor hh hθ hn (P := fun k => P (n k + 2)) (fun k => hM (n k + 2) (by omega)) hL
  rwa [← hass] at this

include sp hh B hI hM in
theorem limit_free {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) : ∃ p : ℕ → ℕ, StrictMono p ∧
    SequenceLimit (conservative (power γ b) f₀) (productionB (power γ b)) (fun _ => power γ b) (fun k => P (n k + 2)) p :=
  (sequence_limit (motor_ensemble hh hI hM hn) (ensemble_starts hI hn) (fuel_free sp hh B)).2

include sp hh B hI hM in
theorem solution_exists : ∃ f, conservative (power γ b) f₀ f := by
  obtain ⟨_,_,Ω,_,μ,F,hμ,hF,_⟩ := limit_free sp hh B hI hM tendsto_id
  obtain ⟨ω,hω⟩ := hF.exists
  exact ⟨F ω,hω⟩

include sp hh B hI hM in
/-- Theorem 1.7(a): the entropy and the marginals. -/
theorem chaos_free (hf : conservative (power γ b) f₀ f) : Chaos P f ⊤ := by
  obtain ⟨u,θ,hθ,hg,-,-,-⟩ := associated_state hI.1
  have hF := B.tract f hf u θ hθ hg
  have hfin := finite_ensemble hh hI hM
  have hsym := sym_ensemble hh hI hM
  refine chaos_assembled hF hsym hfin fun j m hmt => ?_
  have s₁ := ensemble_starts hI hmt
  obtain ⟨p,hp,hlim⟩ := limit_free sp hh B hI hM hmt
  have hmot := motor_ensemble hh hI hM hmt
  obtain ⟨C,hC,hL⟩ := s₁.level hθ hg
  refine ⟨p,hp,fun t ht => chaos_along hθ hg hmt s₁ (fun _ _ _ => Filter.EventuallyEq.rfl) hC hL
    (fun k => herd_ensemble hh hI hM hθ (m k)) hmot.modulus (fun k => hfin _ (by omega)) (fun k => hsym _ (by omega))
    hp hlim (fun f₁ h₁ f₂ h₂ t ht => B.one f₁ f₂ h₁ h₂ t ht.1) hf hF ht j⟩

theorem production_same' (K : Kernel) {f g : Density} (h : f =ᵐ[volume] g) : productionB K f = productionB K g := by
  unfold productionB
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Radial.collision_congr h] with z hz
  rw [hz.1,hz.2]

include sp hh B hI hM in
/-- Theorem 1.7(a): the entropy production. -/
theorem production_free (hf : conservative (power γ b) f₀ f) :
    ProductionLimit P (fun _ => power γ b) id (productionB (power γ b) ∘ f) := by
  obtain ⟨u,θ,hθ,hg,-,-,-⟩ := associated_state hI.1
  have hbm : Measurable (Function.uncurry (power γ b)) := (motor_ensemble hh hI hM tendsto_id).bmeas 0
  -- one sequence
  have seq (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) : (∫⁻ t in Ici (0:ℝ), (productionB (power γ b) ∘ f) t) < ⊤ ∧
      ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ k, (∫⁻ t in Ici (0 : ℝ), productionN (power γ b) (P (n (p k) + 2) t)) < ⊤) ∧
      Tendsto (fun k => ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
        |(productionN (power γ b) (P (n (p k) + 2) t)).toReal - ((productionB (power γ b) ∘ f) t).toReal|) atTop (𝓝 0) := by
    obtain ⟨p,hp,Ω,_,μ,F,hμ,hF,_,_,_,_,_,h₁,h₂,h₃⟩ := limit_free sp hh B hI hM hn
    have he : ∀ t ≥ 0, (∫⁻ ω, productionB (power γ b) (F ω t) ∂μ) = productionB (power γ b) (f t) := by
      intro t ht
      have : ∀ᵐ ω ∂μ, productionB (power γ b) (F ω t) = productionB (power γ b) (f t) :=
        hF.mono fun ω hω => production_same' _ (B.one _ _ hω hf t ht)
      rw [lintegral_congr_ae this,lintegral_const,measure_univ,mul_one]
    refine ⟨?_,p,hp,h₂,h₃.congr fun k => ?_⟩
    · rw [setLIntegral_congr_fun measurableSet_Ici (fun t ht => he t ht)] at h₁
      exact h₁
    · refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      simp only [he t ht]
      rfl
  refine ⟨(productionB_meas hh.2.2.1.1 hf.2.1).aemeasurable,?_,(seq id tendsto_id).1,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 2] with N hN
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact (productionN_meas hbm (herd_ensemble (u := u) hh hI hM hθ k).meas).aemeasurable
  · by_contra hcon
    have hfreq : ∃ᶠ N in atTop, 2 ≤ N ∧ ¬ (∫⁻ t in Ici (0 : ℝ), productionN (power γ b) (P N t)) < ⊤ :=
      ((not_eventually.mp hcon).and_eventually (eventually_ge_atTop 2)).mono fun N hN => ⟨hN.2,hN.1⟩
    obtain ⟨q,hq,hqb⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨_,p,_,hp,_⟩ := seq (fun k => q k - 2) ((tendsto_sub_atTop_nat 2).comp hq.tendsto_atTop)
    have h₁ := hp 0
    rw [Nat.sub_add_cancel (hqb (p 0)).1] at h₁
    exact (hqb (p 0)).2 h₁
  · refine tendsto_of_subseq_tendsto fun q hq => ?_
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hq.eventually (eventually_ge_atTop 2))
    have hq' : Tendsto (fun k => q (k+K) - 2) atTop atTop := (tendsto_sub_atTop_nat 2).comp (hq.comp (tendsto_add_atTop_nat K))
    obtain ⟨_,p,_,_,h⟩ := seq _ hq'
    refine ⟨fun k => p k + K,h.congr fun k => ?_⟩
    rw [Nat.sub_add_cancel (hK (p k + K) (Nat.le_add_left _ _))]
    rfl

include hh hI hM in
/-- Theorem 1.7(b) from the time at which the entropy of the solution is small. -/
theorem relax_free (hc : Chaos P f ⊤) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hs : entropy (f T) ≤ entropy (associated f₀) + ε/2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ T, relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal ε := by
  obtain ⟨u,θ,hθ,hg,-,-,-⟩ := associated_state hI.1
  have hTs : T ∈ timeSet ⊤ := ⟨hT,le_top⟩
  have h₁ : Tendsto (fun N => entropyN (P N T)) atTop (𝓝 (entropy (f T))) := by
    have h₂ := (hc.2.2.2 1 one_pos).tendsto_at hTs
    have h₃ : Tendsto (fun N => entropyN (P N T) - entropy (f T)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) h₂
      exact le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)
    simpa using h₃.add_const (entropy (f T))
  have h₂ := (ensemble_starts hI tendsto_id).tilt_limit hθ hg
  have h₃ : Tendsto (fun k => entropyN (P (k+2) T) - tilt (maxwellian 1 u θ) (P (k+2) 0)) atTop
      (𝓝 (entropy (f T) - entropy (maxwellian 1 u θ))) := (h₁.comp (tendsto_add_atTop_nat 2)).sub h₂
  rw [hg] at hs
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h₃.eventually (gt_mem_nhds (show _ < ε by linarith)))
  refine ⟨K+2,fun N hN t ht => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hH := herd_ensemble (u := u) hh hI hM hθ k
  rw [hg]
  refine (le_self_add.trans (hH.drop T t hT ht)).trans ?_
  rw [(relative_formula hθ (hH.sym T hT) (finite_ensemble hh hI hM (k+2) (by omega) T hT)).1,herd_tilt hθ hH hT]
  exact ENNReal.ofReal_le_ofReal (hK k (by omega)).le

end ensemble

/-- Theorem 1.7(b), from the entropy identity for the solutions that belong to particle systems. -/
theorem relaxation_free (sp : Superposition) (hU : UniqueKept) (hMo : MomentsKept) (hW : ∀ b, Kinetic.Hard 0 b → WarmFree b)
    (hB : ∀ (γ : ℝ) (b : ℝ → ℝ), Kinetic.Hard γ b → ∀ f₀ P, Initial f₀ P → Master (fun _ => power γ b) P →
      ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) : HardRelaxation := by
  intro γ b hh
  have bed (f₀) (P) (hI : Initial f₀ P) (hM : Master (fun _ => power γ b) P) : Bed γ b f₀ :=
    bed_of hU hMo (fun hz => by subst hz; exact hW b hh) hh hI.1 (hB γ b hh f₀ P hI hM)
  refine ⟨fun f₀ h0 ε hε => ?_,fun hγ E H ε hε => ?_⟩
  · by_cases hex : ∃ P, Initial f₀ P ∧ Master (fun _ => power γ b) P
    swap
    · exact ⟨0,le_rfl,fun P hI hM => absurd ⟨P,hI,hM⟩ hex⟩
    obtain ⟨P₀,hI₀,hM₀⟩ := hex
    have B := bed f₀ P₀ hI₀ hM₀
    obtain ⟨f,hf⟩ := solution_exists sp hh B hI₀ hM₀
    obtain ⟨T,hT,h⟩ := late hMo (fun hz => by subst hz; exact hW b hh) hh h0 (B.course f hf) (half_pos hε)
    exact ⟨T,hT,fun P hI hM => relax_free hh hI hM (chaos_free sp hh B hI hM hf) hT hε (h T le_rfl)⟩
  · obtain ⟨T,hT,h⟩ := late_uniform hMo hh hγ E H (half_pos hε)
    refine ⟨T,hT,fun f₀ h0 P hI hM => ?_⟩
    have B := bed f₀ P hI hM
    obtain ⟨f,hf⟩ := solution_exists sp hh B hI hM
    exact relax_free hh hI hM (chaos_free sp hh B hI hM hf) hT hε (h f₀ h0 f (B.course f hf) T le_rfl)

end Kinetic.Kac.Free
end
