module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacEnd
public import Kinetic.KacChaos
public import Kinetic.KacGrazeFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {γ θ : ℝ} {f₀ : Density} {u : Vel}

/-- The limit theorem for particles with grazing kernels, for sequences whose number and initial states vary freely. -/
def GrazeTheorem (γ : ℝ) (f₀ : Density) : Prop :=
  ∀ N : ℕ → ℝ, Truncation N → ∀ b : ℕ → ℝ → ℝ, grazes b → (∀ N, ∃ C, ∀ θ, b N θ ≤ C) →
    ∀ (n : ℕ → ℕ) (P : ∀ k, ℝ → Law (n k + 2)), Tendsto n atTop atTop → Starts f₀ (fun k => P k 0) →
    (∀ k, MasterAt (fun v σ => min (‖v‖ ^ γ) (N (n k + 2)) * b (n k + 2) (angle v σ)) (P k)) →
    (∀ k, ∀ t ≥ 0, FiniteN (P k t)) ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
      SequenceLimit (globalL γ f₀) (productionL γ)
        (fun k v σ => min (‖v‖ ^ γ) (N (n k + 2)) * b (n k + 2) (angle v σ)) P p

/-- The entropies of all solutions with one initial state tend to their limit uniformly, for both equations. -/
theorem global_settling (hl : -4 ≤ γ) (hu : γ < 0) {K : Dynamics} (hK : Active K) (hf₀ : ProbState f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0:ℝ), ∀ f, fromData f₀ f → Global γ K f → entropy (f T) ≤ entropy (associated f₀) + ε := by
  by_contra hcon
  push_neg at hcon
  choose u h0 hu₁ hu₂ using fun n : ℕ => hcon n (Nat.cast_nonneg n)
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
    (by simp only [he]; exact tendsto_const_nhds) K (fun _ => K) (Or.inl ⟨hK,fun _ => rfl⟩) hu₁
  have hmass : 0 < mass (f 0) := by
    have : mass (f 0) = mass f₀ := integral_congr_ae hfg
    rw [this,hf₀.2.1]
    exact one_pos
  have hset := (equilibrium_result γ hl hu K hK f hf hmass).2.1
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

/-- The relative entropy becomes small at a common time along a sequence with a limit. -/
theorem settle_of_limit {S : SolClass} {D : Dissipation} {B : ℕ → Kernel} {n : ℕ → ℕ} {P : ∀ k, ℝ → Law (n k + 2)}
    (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ) (h0 : Starts f₀ (fun k => P k 0))
    (hH : ∀ k, Herd (B k) (maxwellian 1 u θ) (P k)) (hfin : ∀ k, ∀ t ≥ 0, FiniteN (P k t)) {p : ℕ → ℕ} (hp : StrictMono p)
    (hlim : SequenceLimit S D B P p) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hset : ∀ f, S f → entropy (f T) ≤ entropy (maxwellian 1 u θ) + ε/2) :
    ∃ k, ∀ t ≥ T, relativeN (P k t) (maxwellian 1 u θ) ≤ ENNReal.ofReal ε := by
  obtain ⟨Ω,_,μ,f,hμ,hfS,-,hall,hent,-⟩ := hlim
  have h₀ : (∫ ω, entropy (f ω T) ∂μ) ≤ entropy (maxwellian 1 u θ) + ε/2 := by
    have := integral_mono_ae (hall T hT).2.2.1 (integrable_const (μ := μ) (entropy (maxwellian 1 u θ) + ε/2))
      (hfS.mono fun ω hω => hset _ hω)
    simpa using this
  have h₂ : Tendsto (fun k => entropyN (P (p k) T)) atTop (𝓝 (∫ ω, entropy (f ω T) ∂μ)) := hent.tendsto_at hT
  have h₃ : Tendsto (fun k => entropyN (P (p k) T) - tilt (maxwellian 1 u θ) (P (p k) T)) atTop
      (𝓝 ((∫ ω, entropy (f ω T) ∂μ) - entropy (maxwellian 1 u θ))) := by
    refine h₂.sub (((h0.tilt_limit hθ hg).comp hp.tendsto_atTop).congr fun k => ?_)
    exact (herd_tilt hθ (hH (p k)) hT).symm
  obtain ⟨k,hk⟩ := (h₃.eventually (gt_mem_nhds (show _ < ε by linarith))).exists
  refine ⟨p k,fun t ht => (le_self_add.trans ((hH (p k)).drop T t hT ht)).trans ?_⟩
  rw [(relative_formula hθ ((hH (p k)).sym T hT) (hfin _ T hT)).1]
  exact ENNReal.ofReal_le_ofReal hk.le

/-- Theorem 1.6 from the limit theorem for free sequences. -/
theorem grazing_of_core (core : ∀ γ f₀, -4 ≤ γ → γ < 0 → ProbState f₀ → GrazeTheorem γ f₀) : GrazingParticles := by
  intro γ hl hu f₀ hf₀ ε hε
  obtain ⟨u,θ,hθ,hg,-⟩ := associated_state hf₀
  obtain ⟨T,hT,hset⟩ := global_settling hl hu (K := .landau) trivial hf₀ (show 0 < ε/2 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN b hb hc R P hP hM
  have hcore := core γ f₀ hl hu hf₀ N hN b hb hc
  -- one sequence of numbers
  have hMk (m : ℕ) : MasterAt (grazeKernel γ (N (m+2)) (b (m+2))) (P (m+2)) := hM (m+2) (by omega)
  have hN0 (m : ℕ) : 0 ≤ N (m+2) := (hN.1 _ (by omega)).le
  have hH (m : ℕ) := herd_of_master (graze_mild γ (hN0 m) (hb.1 (m+2)).1 (hb.1 (m+2)).2 (hc _)) (hMk m) (u := u) hθ
  have hsym (M : ℕ) (hM2 : M ≥ 2) (t : ℝ) (ht : t ≥ 0) : SymmetricProb (P M t) := ((hM M hM2).2 t ht).1
  have seq (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) := hcore m (fun k => P (m k + 2)) hm (ensemble_starts hP hm)
    fun k => hMk (m k)
  have hfin (M : ℕ) (hM2 : M ≥ 2) (t : ℝ) (ht : t ≥ 0) : FiniteN (P M t) := by
    obtain ⟨m,rfl⟩ : ∃ m, M = m+2 := ⟨M-2,by omega⟩
    exact (seq id tendsto_id).1 m t ht
  refine ⟨noLoss_of_sequences hfin fun m hm => (seq m hm).2,fun T' hT' huniq f hf => ?_,?_⟩
  · have hF := tract_of_global hl hu (K := .landau) trivial hθ hf₀ hg hf.1 hf.2
    refine chaos_assembled hF hsym hfin fun j m hm => ?_
    obtain ⟨-,p,hp,hlim⟩ := seq m hm
    have h0 := ensemble_starts hP hm
    obtain ⟨C,hC,hL⟩ := h0.level hθ hg
    refine ⟨p,hp,fun t ht => chaos_along hθ hg hm h0 (fun _ _ _ => EventuallyEq.rfl) hC hL
      (B := fun k => grazeKernel γ (N (m k + 2)) (b (m k + 2))) (fun k => (hH (m k)).1) (fun i ψ φ hψ hφ => ?_)
      (fun k => hfin _ (by omega)) (fun k => hsym _ (by omega)) hp hlim huniq hf hF ht j⟩
    obtain ⟨L,hL0,h⟩ := graze_modulus hl hu hb hc u θ C hψ hφ
    exact ⟨L,hL0,fun k => h (m k + 2) (m k) _ (P (m k + 2)) (hN0 _) (hH (m k)).1 (hH (m k)).2 (hL k)⟩
  · by_contra hcon
    push_neg at hcon
    have hbad (k : ℕ) : ∃ m, k ≤ m ∧ ∃ t ≥ T, ¬ Near f₀ P (m+2) t ε := by
      obtain ⟨M,hM2,t,ht,h⟩ := hcon (k+2)
      obtain ⟨m,rfl⟩ : ∃ m, M = m+2 := ⟨M-2,by omega⟩
      exact ⟨m,by omega,t,ht,h⟩
    choose m hkm hnot using hbad
    have hm : Tendsto m atTop atTop := tendsto_atTop_mono hkm tendsto_id
    obtain ⟨-,p,hp,hlim⟩ := seq m hm
    rw [hg] at hset
    obtain ⟨k,hk⟩ := settle_of_limit hθ hg (ensemble_starts hP hm)
      (B := fun k => grazeKernel γ (N (m k + 2)) (b (m k + 2))) (fun k => (hH (m k)).1) (fun k => hfin _ (by omega))
      hp hlim hε hT (fun f hf => hset f hf.1 hf.2)
    obtain ⟨t,ht,hn⟩ := hnot k
    exact hn (near_of_relative hf₀ (by omega) (hsym _ (by omega) t (hT.trans ht)) hε.le (by rw [hg]; exact hk t ht))

end Kinetic.Kac
end
