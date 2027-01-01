module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutEndTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {C : ℝ → ℝ}

theorem relativeN_ae {N : ℕ} {F G : Law N} (h : F =ᵐ[volume] G) (g : Density) : relativeN F g = relativeN G g := by
  unfold relativeN
  congr 1
  exact lintegral_congr_ae (h.mono fun V hV => by simp only [hV])

/-- The mean entropy of each random solution is small at the time `T`. -/
def Timely (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (C : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), Random γ b f₀ C ρ X →
    (∫ ω, entropy (dens (X ω T)) ∂ρ) ≤ entropy (associated f₀) + ε

/-- Along one sequence of systems the relative entropy becomes small at the common time. -/
theorem settle_along (hb : Measurable b) (carried : Carried γ b) (settles : Settles γ b) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hset : Timely γ b f₀ C T (ε/2)) {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P P' : ∀ k, ℝ → Law (n k + 2)}
    (h0 : Starts f₀ (fun k => P k 0)) (hP : ∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) (M : Drive γ b f₀ C r P') :
    ∃ k, ∀ t ≥ T, relativeN (P k t) (associated f₀) ≤ ENNReal.ofReal ε := by
  have h0' : Starts f₀ (fun k => P' k 0) := starts_congr (fun k => hP k 0 le_rfl) (fun k => (M.herd k).sym 0 le_rfl) h0
  obtain ⟨hfin,p,hp,Ω,mΩ,ρ,X,hR,hent,-⟩ := core_limit hb M h0' carried settles
  have hlim := hset Ω mΩ ρ X hR
  obtain ⟨u,θ,hθ,hg,-⟩ := associated_state h0.state
  have hH := M.herd
  rw [hg] at hlim hH ⊢
  have h₂ : Tendsto (fun k => entropyN (P' (p k) T)) atTop (𝓝 (∫ ω, entropy (dens (X ω T)) ∂ρ)) := hent.tendsto_at hT
  have h₃ : Tendsto (fun k => entropyN (P' (p k) T) - tilt (maxwellian 1 u θ) (P' (p k) T)) atTop
      (𝓝 ((∫ ω, entropy (dens (X ω T)) ∂ρ) - entropy (maxwellian 1 u θ))) := by
    refine h₂.sub (((h0'.tilt_limit hθ hg).comp hp.tendsto_atTop).congr fun k => ?_)
    exact (herd_tilt hθ (hH (p k)) hT).symm
  obtain ⟨k,hk⟩ := (h₃.eventually (gt_mem_nhds (show _ < ε by linarith))).exists
  refine ⟨p k,fun t ht => ?_⟩
  rw [← relativeN_ae (hP (p k) t (hT.trans ht))]
  refine (le_self_add.trans ((hH (p k)).drop T t hT ht)).trans ?_
  rw [(relative_formula hθ ((hH (p k)).sym T hT) (hfin _ T hT)).1]
  exact ENNReal.ofReal_le_ofReal hk.le

/-- One time for an initial state serves all sequences of systems. -/
theorem near_all (hb : Measurable b) (carried : Carried γ b) (settles : Settles γ b) {E : ℝ}
    (hC : ∀ f₀, ProbState f₀ → energy f₀ ≤ E → ∀ (n : ℕ → ℕ) (r : ℕ → ℝ≥0∞) (P : ∀ k, ℝ → Law (n k + 2)), Tendsto n atTop atTop →
      (∀ k, 0 < r k) → Tendsto r atTop (𝓝 ⊤) → Starts f₀ (fun k => P k 0) → (∀ k, Moves (hardCut γ b) (r k) (P k)) →
      ∃ P' : ∀ k, ℝ → Law (n k + 2), (∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) ∧ Drive γ b f₀ C r P')
    (hf₀ : ProbState f₀) (hE : energy f₀ ≤ E) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hset : Timely γ b f₀ C T (ε/2)) :
    ∀ A : ∀ N, Law N, ∃ N₀ : ℕ, ∃ r₀ : ℝ, ∀ P n, Initial f₀ P → (∀ N, P N 0 = A N) → Levels n → Evolution (hardCut γ b) n P →
      ∀ N ≥ N₀, ENNReal.ofReal r₀ ≤ n N → ∀ t ≥ T, Near f₀ P N t ε := by
  intro A
  by_contra hcon
  push_neg at hcon
  have hbad (k : ℕ) : ∃ (m : ℕ) (P : Ensemble) (l : ℕ → ℝ≥0∞), k ≤ m ∧ ENNReal.ofReal k ≤ l (m+2) ∧ Initial f₀ P ∧
      (∀ N, P N 0 = A N) ∧ Levels l ∧ Evolution (hardCut γ b) l P ∧ ∃ t ≥ T, ¬ Near f₀ P (m+2) t ε := by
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
  have hM (k : ℕ) : Moves (hardCut γ b) (l k (m k + 2)) (P k (m k + 2)) := hev k _ (by omega)
  obtain ⟨P',hP',M⟩ := hC f₀ hf₀ hE m (fun k => l k (m k + 2)) (fun k => P k (m k + 2)) hm (fun k => (hlev k).1 _ (by omega)) hr h0 hM
  obtain ⟨k,hk⟩ := settle_along hb carried settles hε hT hset h0 hP' M
  obtain ⟨t,ht,hn⟩ := hnot k
  exact hn (near_of_relative h0.state (by omega) (moves_sym (hM k) (hT.trans ht)) hε.le (hk t ht))

/-- The uniform relaxation for hard potentials. -/
theorem relax_uniform (hb : Measurable b) (hg : 0 < γ) (drives : Drives γ b) (carried : Carried γ b) (settles : Settles γ b)
    (static : Static γ b) (E H : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ T ≥ (0:ℝ), ∀ f₀, BoundedData E H f₀ →
      ∀ A : ∀ N, Law N, ∃ N₀ : ℕ, ∃ r₀ : ℝ, ∀ P n, Initial f₀ P → (∀ N, P N 0 = A N) → Levels n → Evolution (hardCut γ b) n P →
        ∀ N ≥ N₀, ENNReal.ofReal r₀ ≤ n N → ∀ t ≥ T, Near f₀ P N t ε := by
  obtain ⟨C,hC⟩ := drives E
  obtain ⟨T,hT,hset⟩ := uniform_time hb hg static C E H (show 0 < ε/2 by positivity)
  exact ⟨T,hT,fun f₀ h₀ => near_all hb carried settles hC h₀.1 h₀.2.1 hε hT (hset f₀ h₀)⟩

/-- Relaxation for Maxwell molecules, where the solution is unique. -/
theorem relax_maxwell (hb : Measurable b) (drives : Drives 0 b) (carried : Carried 0 b) (settles : Settles 0 b)
    (hf₀ : ProbState f₀) (huniq : UniqueThrough (noncutoff 0 b f₀) ⊤) : Relaxes (hardCut 0 b) f₀ := by
  intro ε hε
  obtain ⟨C,hC⟩ := drives (energy f₀)
  suffices h : ∃ T ≥ (0:ℝ), Timely 0 b f₀ C T (ε/2) by
    obtain ⟨T,hT,hset⟩ := h
    exact ⟨T,hT,near_all hb carried settles hC hf₀ le_rfl hε hT hset⟩
  by_cases hex : ∃ f, Full 0 b f₀ f
  · obtain ⟨f,hf⟩ := hex
    obtain ⟨T,h₁,hT⟩ := ((hf.2.eventually (gt_mem_nhds (show entropy (associated f₀) < entropy (associated f₀) + ε/2 by linarith))).and
      (eventually_ge_atTop (0:ℝ))).exists
    refine ⟨T,hT,fun Ω _ ρ X hR => ?_⟩
    have hρ := hR.prob
    have : (∫ ω, entropy (dens (X ω T)) ∂ρ) = ∫ _ω, entropy (f T) ∂ρ := integral_congr_ae (hR.full.mono fun ω hω =>
      entropy_congr (huniq _ hω.1 _ hf.1 T ⟨hT,le_top⟩))
    rw [this]
    simpa using h₁.le
  · refine ⟨0,le_rfl,fun Ω _ ρ X hR => ?_⟩
    have hρ := hR.prob
    obtain ⟨ω,hω⟩ := hR.full.exists
    exact absurd ⟨_,hω⟩ hex

end Kinetic.NoCut
end
