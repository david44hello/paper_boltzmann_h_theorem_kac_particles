module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacMixed
public import Kinetic.AllTimesResult
public import Kinetic.EquilibriumResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density}

theorem associated_congr {f g : Density} (h : f =ᵐ[volume] g) : associated f = associated g := by
  have h₁ : mass f = mass g := integral_congr_ae h
  have h₂ : momentum f = momentum g := integral_congr_ae (h.mono fun v hv => by simp only [hv])
  have h₃ : energy f = energy g := integral_congr_ae (h.mono fun v hv => by simp only [hv])
  unfold associated
  rw [h₁,h₂,h₃]

theorem entropy_congr {f g : Density} (h : f =ᵐ[volume] g) : entropy f = entropy g :=
  integral_congr_ae (h.mono fun v hv => by simp only [hv])

theorem densityLaw_congr {f g : Density} (h : f =ᵐ[volume] g) : densityLaw f = densityLaw g :=
  withDensity_congr_ae (h.mono fun v hv => by simp only [hv])

/-- The entropies of all solutions with one initial state tend to their limit uniformly. -/
theorem uniform_settling (hS : Soft γ b f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0:ℝ), ∀ f, globalB (power γ b) f₀ f → entropy (f T) ≤ entropy (associated f₀) + ε := by
  obtain ⟨hl,hu,hb,hm,hf₀⟩ := hS
  by_contra hcon
  push_neg at hcon
  choose u hu₁ hu₂ using fun n : ℕ => hcon n (Nat.cast_nonneg n)
  have h0 (n) : u n 0 =ᵐ[volume] f₀ := (hu₁ n).1
  have he (n) : energy (u n 0) = energy f₀ := integral_congr_ae ((h0 n).mono fun v hv => by simp only [hv])
  have hin : InitialLimit u f₀ := by
    refine ⟨hf₀.1,hf₀.2.2,fun φ _ _ => ?_,⟨energy f₀,?_⟩,?_⟩
    · simp only [densityLaw_congr (h0 _)]
      exact tendsto_const_nhds
    · rintro _ ⟨n,rfl⟩
      exact (he n).le
    · simp only [entropy_congr (h0 _)]
      exact tendsto_const_nhds
  obtain ⟨p,hp,f,hf,hfg,hlim,-⟩ := all_times_result γ hl hu u f₀ hin (by rw [hf₀.2.1]; exact one_pos)
    (by simp only [he]; exact tendsto_const_nhds) (.boltzmann b) (fun _ => .boltzmann b)
    (Or.inl ⟨⟨hb,hm⟩,fun _ => rfl⟩) (fun n T hT => (hu₁ n).2 T hT)
  have hmass : 0 < mass (f 0) := by
    have : mass (f 0) = mass f₀ := integral_congr_ae hfg
    rw [this,hf₀.2.1]
    exact one_pos
  have hset := (equilibrium_result γ hl hu (.boltzmann b) ⟨hb,hm⟩ f hf hmass).2.1
  rw [associated_congr hfg] at hset
  have hpt : Tendsto (fun n => ((p n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendstoUniformlyOn_iff.mp hlim (ε/2) (by positivity)).and
    ((hset.comp hpt).eventually (gt_mem_nhds (show entropy (associated f₀) < entropy (associated f₀) + ε/2 by linarith)))).exists
  have h₃ := h₁ (p n) (Nat.cast_nonneg _)
  rw [Real.dist_eq,zero_sub,abs_neg] at h₃
  have h₄ := (le_abs_self _).trans_lt h₃
  have h₅ : 0 ≤ L1error ((u ∘ p) n (p n)) (f (p n)) true := Tail.error_nn _ _ _
  have h₆ := le_abs_self (entropy ((u ∘ p) n (p n)) - entropy (f (p n)))
  have h₇ := hu₂ (p n)
  simp only [Function.comp_apply] at h₂ h₄ h₅ h₆
  linarith

/-- Along one sequence of systems the relative entropy becomes small at the common time. -/
theorem sequence_settling (core : SequenceTheorem γ b f₀) (hS : Soft γ b f₀) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hset : ∀ f, globalB (power γ b) f₀ f → entropy (f T) ≤ entropy (associated f₀) + ε/2)
    {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P : ∀ k, ℝ → Law (n k + 2)} (hn : Tendsto n atTop atTop) (hr0 : ∀ k, 0 < r k)
    (hr : Tendsto r atTop (𝓝 ⊤)) (h0 : Starts f₀ (fun k => P k 0)) (hM : ∀ k, Moves (cutoff γ b) (r k) (P k)) :
    ∃ k, ∀ t ≥ T, SymmetricProb (P k t) ∧ relativeN (P k t) (associated f₀) ≤ ENNReal.ofReal ε := by
  obtain ⟨u,θ,hθ,hg,-⟩ := associated_state h0.state
  obtain ⟨hfin,p,hp,Ω,_,μ,f,hμ,hfS,-,hall,hent,-⟩ := core n r P hn hr0 hr h0 hM
  obtain ⟨P',hP',-,hH,-⟩ := mixed_inputs hS.1 hS.2.1 hS.2.2.1 hn hr h0 hM
  rw [hg] at hset hH ⊢
  have hPS (k t) (ht : 0 ≤ t) : SymmetricProb (P k t) := by
    have hm := hM k
    unfold Moves at hm
    split_ifs at hm
    · exact hm.1 t ht
    · exact (hm.2 t ht).1
  -- the mean entropy of the limit
  have hlim : (∫ ω, entropy (f ω T) ∂μ) ≤ entropy (maxwellian 1 u θ) + ε/2 := by
    have h₁ := (hall T hT).2.2.1
    have := integral_mono_ae h₁ (integrable_const (μ := μ) (entropy (maxwellian 1 u θ) + ε/2)) (hfS.mono fun ω hω => hset _ hω)
    simpa using this
  have h₂ : Tendsto (fun k => entropyN (P (p k) T)) atTop (𝓝 (∫ ω, entropy (f ω T) ∂μ)) := hent.tendsto_at hT
  have hrel {k : ℕ} {t : ℝ} (ht : 0 ≤ t) : relativeN (P' k t) (maxwellian 1 u θ) = relativeN (P k t) (maxwellian 1 u θ) := by
    unfold relativeN
    congr 1
    exact lintegral_congr_ae ((hP' k t ht).mono fun V hV => by simp only [hV])
  have htilt (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : tilt (maxwellian 1 u θ) (P k t) = tilt (maxwellian 1 u θ) (P k 0) := by
    have hc (s : ℝ) (hs : 0 ≤ s) : tilt (maxwellian 1 u θ) (P' k s) = tilt (maxwellian 1 u θ) (P k s) := by
      unfold tilt
      congr 1
      exact integral_congr_ae ((hP' k s hs).mono fun V hV => by simp only [hV])
    rw [← hc t ht,← hc 0 le_rfl]
    exact herd_tilt hθ (hH k) ht
  have h₃ : Tendsto (fun k => entropyN (P (p k) T) - tilt (maxwellian 1 u θ) (P (p k) T)) atTop
      (𝓝 ((∫ ω, entropy (f ω T) ∂μ) - entropy (maxwellian 1 u θ))) := by
    refine h₂.sub (((h0.tilt_limit hθ hg).comp hp.tendsto_atTop).congr fun k => ?_)
    exact (htilt (p k) T hT).symm
  obtain ⟨k,hk⟩ := (h₃.eventually (gt_mem_nhds (show _ < ε by linarith))).exists
  refine ⟨p k,fun t ht => ⟨hPS _ t (hT.trans ht),?_⟩⟩
  rw [← hrel (hT.trans ht)]
  refine (le_self_add.trans ((hH (p k)).drop T t hT ht)).trans ?_
  rw [hrel hT,(relative_formula hθ (hPS _ T hT) (hfin _ T hT)).1]
  exact ENNReal.ofReal_le_ofReal hk.le

/-- Theorem 1.3 from the limit theorem for free sequences. -/
theorem relaxation_of_core (core : ∀ γ b f₀, Soft γ b f₀ → SequenceTheorem γ b f₀) : SoftRelaxation := by
  intro γ b f₀ hS ε hε
  obtain ⟨T,hT,hset⟩ := uniform_settling hS (show 0 < ε/2 by positivity)
  refine ⟨T,hT,fun A => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hbad (k : ℕ) : ∃ (m : ℕ) (P : Ensemble) (l : ℕ → ℝ≥0∞), k ≤ m ∧ ENNReal.ofReal k ≤ l (m+2) ∧ Initial f₀ P ∧
      (∀ N, P N 0 = A N) ∧ Levels l ∧ Evolution (cutoff γ b) l P ∧ ∃ t ≥ T, ¬ Near f₀ P (m+2) t ε := by
    obtain ⟨P,l,h₁,h₂,h₃,h₄,N,h₅,h₆,t,h₇,h₈⟩ := hcon (k+2) k
    obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
    exact ⟨m,P,l,by omega,h₆,h₁,h₂,h₃,h₄,t,h₇,h₈⟩
  choose m P l hkm hkl hin hPA hlev hev hnot using hbad
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono hkm tendsto_id
  have hm2 : Tendsto (fun k => m k + 2) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hm
  have hr : Tendsto (fun k => l k (m k + 2)) atTop (𝓝 ⊤) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop)
      tendsto_const_nhds hkl fun _ => le_top
  have h0 : Starts f₀ (fun k => P k (m k + 2) 0) := by
    obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := hin 0
    simp only [hPA] at i₂ i₃ i₄ i₅ ⊢
    exact ⟨i₁,fun k => (i₂ _ (by omega)).1,fun k => ⟨(i₂ _ (by omega)).2.1,(i₂ _ (by omega)).2.2⟩,
      fun Φ hΦ => (i₃ Φ hΦ).comp hm2,i₄.comp hm2,i₅.comp hm2⟩
  obtain ⟨k,hk⟩ := sequence_settling (core γ b f₀ hS) hS hε hT hset (P := fun k => P k (m k + 2)) hm
    (fun k => (hlev k).1 _ (by omega)) hr h0 (fun k => hev k _ (by omega))
  obtain ⟨t,ht,hn⟩ := hnot k
  exact hn (near_of_relative h0.state (by omega) (hk t ht).1 hε.le (hk t ht).2)

end Kinetic.Kac
end
