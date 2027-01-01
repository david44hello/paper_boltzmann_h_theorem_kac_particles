module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardDecay
public import Kinetic.KacHardFuel
public import Kinetic.KacFreeEngine
public import Kinetic.KacSequence
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {P : Ensemble}

/-- The facts about the limit equation for hard potentials. -/
theorem hard_fuel (sp : Superposition) (hR : RateKept) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hb : TwoSided b)
    (h0 : ProbState f₀) (hbal : ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) : Fuel γ (.boltzmann b) (conservative (power γ b) f₀) f₀ := by
  obtain ⟨A,hcap⟩ := cap_of hγ.le hγ₁ hb
  refine ⟨fun Q hQ μ₀ hμ₀ hQ0 hac _ heq => random_hard sp hcap h0 Q hQ μ₀ hμ₀ hQ0 hac heq,fun f hf => ?_,fun f hf => ?_,fun f hf => hf.1⟩
  · exact hbal f hf
  · obtain ⟨C,_,c,hc,h⟩ := hard_decay_of hR hγ hγ₁ hb (energy f₀) (entropy f₀)
    have h₁ := h f₀ ⟨h0,le_rfl,le_rfl⟩ f hf (hbal f hf)
    obtain ⟨u,hθ,hass,hsm,_⟩ := maxwell_of h0
    have hkept := kept_of hcap h0 hf
    have hmom := momentum_fixed hcap h0 hf
    have hlow (t : ℝ) (ht : t ≥ 0) : 0 ≤ entropy (f t) - entropy (associated f₀) := by
      have hfin := (hbal f hf (t+1) (by linarith)).1 t ⟨ht,by linarith⟩
      obtain ⟨a₁,a₂,_⟩ := hf.2.2.1 t ht
      rw [hass]
      exact (relative_one hθ a₁ hfin ⟨by rw [a₂,← hsm.1,h0.2.1],by rw [hmom t ht]; exact hsm.2.1,
        by rw [hkept.2 t ht]; exact hsm.2.2⟩).2
    have hz : Tendsto (fun t : ℝ => C * Real.exp (-c*t)) atTop (𝓝 0) := by
      have h₂ : Tendsto (fun t : ℝ => -c*t) atTop atBot := (tendsto_const_mul_atBot_of_neg (by linarith)).mpr tendsto_id
      have := (Real.tendsto_exp_atBot.comp h₂).const_mul C
      rwa [mul_zero] at this
    have h₃ : Tendsto (fun t => entropy (f t) - entropy (associated f₀)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
        (by filter_upwards [eventually_ge_atTop 0] with t ht using hlow t ht)
        (by filter_upwards [eventually_ge_atTop 0] with t ht using h₁ t ht)
    have := h₃.add_const (entropy (associated f₀))
    simpa using this

/-- The initial states of a sequence of systems from one ensemble. -/
theorem starts_seq (h : Initial f₀ P) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) : Starts f₀ (fun k => P (n k + 2) 0) := by
  have hN : Tendsto (fun k => n k + 2) atTop atTop := (tendsto_add_atTop_nat 2).comp hn
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨h₀,fun k => (h₁ (n k + 2) (by omega)).1,fun k => (h₁ (n k + 2) (by omega)).2,fun Φ hΦ => (h₂ Φ hΦ).comp hN,
    h₃.comp hN,h₄.comp hN⟩

section systems
variable (sp : Superposition) (hU : UniqueKept) (hR : RateKept)
  (hbal : ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T)
  (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hb : TwoSided b) (hI : Initial f₀ P) (hM : Master (fun _ => power γ b) P)

include sp hR hbal hγ hγ₁ hb hI hM in
/-- One sequence of systems has a subsequence with a random limit. -/
theorem hard_sequence {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) : ∃ p : ℕ → ℕ, StrictMono p ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : Ω → Path), IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂μ, conservative (power γ b) f₀ (F ω)) ∧
      TendstoUniformlyOn (fun k t => entropyN (P (n (p k) + 2) t)) (fun t => ∫ ω, entropy (F ω t) ∂μ) atTop (Ici 0) := by
  have h0 := starts_seq hI hn
  obtain ⟨u,θ,hθ,hass,-,-,-⟩ := associated_state hI.1
  obtain ⟨C,_,hL⟩ := h0.level hθ hass
  have hmot := Free.free_motor (two_sided_hard γ b hγ hγ₁ hb) hθ hn (P := fun k => P (n k + 2)) (fun k => hM (n k + 2) (by omega)) hL
  rw [← hass] at hmot
  obtain ⟨_,p,hp,Ω,mΩ,μ,F,h₁,h₂,_,_,h₃,_⟩ := sequence_limit hmot h0 (hard_fuel sp hR hγ hγ₁ hb hI.1 hbal)
  exact ⟨p,hp,Ω,mΩ,μ,F,h₁,h₂,h₃⟩

include sp hU hR hbal hγ hγ₁ hb hI hM in
/-- The entropy per particle converges uniformly in time to the entropy of the solution. -/
theorem hard_entropy : ∃ f, conservative (power γ b) f₀ f ∧
    TendstoUniformlyOn (fun N t => entropyN (P N t)) (fun t => entropy (f t)) atTop (Ici 0) := by
  obtain ⟨A,hcap⟩ := cap_of hγ.le hγ₁ hb
  have hhard := two_sided_hard γ b hγ hγ₁ hb
  obtain ⟨_,_,Ω₀,_,μ₀,F₀,_,hF₀,_⟩ := hard_sequence sp hR hbal hγ hγ₁ hb hI hM tendsto_id
  obtain ⟨ω₀,hω₀⟩ := hF₀.exists
  refine ⟨F₀ ω₀,hω₀,?_⟩
  by_contra hcon
  rw [Metric.tendstoUniformlyOn_iff] at hcon
  push Not at hcon
  obtain ⟨ε,hε,hbad⟩ := hcon
  have hfreq : ∃ᶠ N in atTop, 2 ≤ N ∧ ∃ t ∈ Ici (0:ℝ), ε ≤ dist (entropy (F₀ ω₀ t)) (entropyN (P N t)) := by
    refine (hbad.and_eventually (eventually_ge_atTop 2)).mono fun N hN => ⟨hN.2,?_⟩
    exact hN.1
  obtain ⟨q,hq,hqb⟩ := extraction_of_frequently_atTop hfreq
  let n (k : ℕ) := q k - 2
  have hnq (k) : n k + 2 = q k := Nat.sub_add_cancel (hqb k).1
  have hn : Tendsto n atTop atTop := (tendsto_sub_atTop_nat 2).comp hq.tendsto_atTop
  obtain ⟨p,hp,Ω,_,μ,F,_,hF,hlim⟩ := hard_sequence sp hR hbal hγ hγ₁ hb hI hM hn
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hlim ε hε).exists
  obtain ⟨_,t,ht,hd⟩ := hqb (p k)
  have h₁ := hk t ht
  have h₂ : (∫ ω, entropy (F ω t) ∂μ) = entropy (F₀ ω₀ t) := by
    have h₃ : ∀ᵐ ω ∂μ, entropy (F ω t) = entropy (F₀ ω₀ t) := by
      filter_upwards [hF] with ω hω
      have := hU γ b hγ hhard f₀ hI.1 _ _ (kept_of hcap hI.1 hω) (kept_of hcap hI.1 hω₀) t ht
      exact integral_congr_ae (this.mono fun v hv => by simp only [hv])
    rw [integral_congr_ae h₃]
    simp
  rw [h₂,hnq (p k)] at h₁
  linarith

include hγ hγ₁ hb hI hM in
/-- The relative entropy per particle is the entropy per particle up to a number that does not depend on the time. -/
theorem hard_offset : ParticleOffset P f₀ ∧ ∀ N ≥ 2, BddAbove ((fun t => entropyN (P N t)) '' Ici 0) := by
  have hhard := two_sided_hard γ b hγ hγ₁ hb
  obtain ⟨u,θ,hθ,hass,-,-,-⟩ := associated_state hI.1
  let g := maxwellian 1 u θ
  have hH (k : ℕ) : Herd (power γ b) g (P (k+2)) := herd_hard hγ.le hγ₁ hb (hM (k+2) (by omega)) hθ
  have hfin (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : FiniteN (P (k+2) t) := herd_finite hθ (hH k) (hI.2.1 (k+2) (by omega)).2 ht
  have hrel (k : ℕ) (t : ℝ) (ht : 0 ≤ t) := relative_formula (u := u) hθ ((hH k).sym t ht) (hfin k t ht)
  let a (N : ℕ) : ℝ := match N with
    | k+2 => tilt g (P (k+2) 0)
    | _ => 0
  constructor
  · refine ⟨a,?_,fun N hN t ht => ?_⟩
    · rw [← tendsto_add_atTop_iff_nat 2,hass]
      exact (starts_seq hI tendsto_id).tilt_limit hθ hass
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [hass,(hrel k t ht).1,herd_tilt hθ (hH k) ht]
  · intro N hN
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
    refine ⟨entropyN (P (k+2) 0),?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have h₁ := le_self_add.trans ((hH k).drop 0 t le_rfl ht)
    rw [(hrel k t ht).1,(hrel k 0 le_rfl).1,herd_tilt hθ (hH k) ht] at h₁
    have h₂ := (hrel k 0 le_rfl).2
    have := (ENNReal.ofReal_le_ofReal_iff h₂).mp h₁
    change entropyN (P (k+2) t) ≤ entropyN (P (k+2) 0)
    linarith

end systems

/-- Theorem 1.8 from the entropy identity for the solutions that belong to particle systems. -/
theorem rate_of (sp : Superposition) (hU : UniqueKept) (hR : RateKept)
    (hB : ∀ (γ : ℝ) (b : ℝ → ℝ), 0 < γ → γ ≤ 1 → TwoSided b → ∀ f₀ P, Initial f₀ P → Master (fun _ => power γ b) P →
      ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) : thmRate := by
  intro γ hγ hγ₁ b hb E H
  obtain ⟨C,hC,c,hc,hr⟩ := hard_decay_of hR hγ hγ₁ hb E H
  obtain ⟨K,hK,ht⟩ := waiting_time hC hc
  refine ⟨C,hC,c,hc,K,hK,fun f₀ hf₀ => ?_⟩
  have envelope (P : Ensemble) (hI : Initial f₀ P) (hM : Master (fun _ => power γ b) P) :
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ N, 0 ≤ δ N) ∧ ∀ N ≥ 2, ∀ t ≥ 0,
        relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal (C * Real.exp (-c*t) + δ N) := by
    obtain ⟨⟨a,ha,he⟩,hbdd⟩ := hard_offset hγ hγ₁ hb hI hM
    have hbal := hB γ b hγ hγ₁ hb f₀ P hI hM
    obtain ⟨f,hf,hh⟩ := hard_entropy sp hU hR hbal hγ hγ₁ hb hI hM
    let u := fun N t => entropyN (P (max N 2) t)
    have hu : TendstoUniformlyOn u (fun t => entropy (f t)) atTop (Ici 0) := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh ε hε, eventually_ge_atTop 2] with N hn hN
      unfold u
      rw [show max N 2 = N from Nat.max_eq_left hN]
      exact hn
    obtain ⟨δ,hδ,hδ₀,hrate⟩ := rate_transfer hC.le ha hu (fun N => hbdd _ (le_max_right N 2)) (hr f₀ hf₀ f hf (hbal f hf))
    refine ⟨δ,hδ,hδ₀,fun N hN t h₀ => ?_⟩
    rw [he N hN t h₀]
    have haux := hrate N t h₀
    unfold u at haux
    rw [show max N 2 = N from Nat.max_eq_left hN] at haux
    exact ENNReal.ofReal_le_ofReal haux
  refine ⟨envelope,fun ε hε P hI hM => ?_⟩
  obtain ⟨δ,hδ,_,hbnd⟩ := envelope P hI hM
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (ht ε hε δ hδ)
  refine ⟨max N₀ 2,fun N hN t hT => ?_⟩
  have h₀ : 0 ≤ t := le_trans (by positivity) hT
  exact (hbnd N (le_trans (le_max_right _ _) hN) t h₀).trans
    (ENNReal.ofReal_le_ofReal (hN₀ N (le_trans (le_max_left _ _) hN) t hT))

/-- Theorem 1.8, from the superposition principle and three published theorems on the conservative solutions. -/
theorem rate_result (sp : Superposition) (hU : UniqueKept) (hE : EntropyKept) (hR : RateKept) : thmRate :=
  rate_of sp hU hR fun γ b hγ hγ₁ hb f₀ _ hI _ f hf => by
    obtain ⟨_,hcap⟩ := cap_of hγ.le hγ₁ hb
    exact hE γ b (two_sided_hard γ b hγ hγ₁ hb) f₀ hI.1 f (kept_of hcap hI.1 hf)

end Kinetic.Kac.Hard
end
