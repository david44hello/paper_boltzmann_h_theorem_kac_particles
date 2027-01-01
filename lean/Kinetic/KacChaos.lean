module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacChaosAlong

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {u : Vel} {θ γ : ℝ} {f₀ : Density}

/-- The error in the propagation of chaos. -/
def chaosError (P : Ensemble) (f : Path) (j N : ℕ) (t : ℝ) : ℝ :=
  |entropyN (P N t) - entropy (f t)| + marginalDist j (P N t) (f t)

theorem chaosError_nn (P : Ensemble) (f : Path) (j N : ℕ) (t : ℝ) : 0 ≤ chaosError P f j N t :=
  add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

/-- Uniform convergence from the convergence along subsequences for all choices of the times. -/
theorem chaos_uniform {P : Ensemble} {f : Path} {T : ℝ≥0∞} {j : ℕ}
    (h : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ t : ℕ → ℝ, (∀ k, t k ∈ timeSet T) →
      ∃ q : ℕ → ℕ, StrictMono q ∧ Tendsto (fun k => chaosError P f j (m (p (q k)) + 2) (t (q k))) atTop (𝓝 0)) :
    TendstoUniformlyOn (chaosError P f j) (fun _ => 0) atTop (timeSet T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε,hε,hf⟩ := hcon
  have hbad (k : ℕ) : ∃ (m : ℕ) (t : ℝ), k ≤ m ∧ t ∈ timeSet T ∧ ε ≤ chaosError P f j (m+2) t := by
    obtain ⟨N,hN,t,ht,h₁⟩ := frequently_atTop.mp hf (k+2)
    obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
    refine ⟨m,t,by omega,ht,?_⟩
    rwa [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (chaosError_nn _ _ _ _ _)] at h₁
  choose m t hm ht hbig using hbad
  obtain ⟨p,-,hp⟩ := h m (tendsto_atTop_mono hm tendsto_id)
  obtain ⟨q,-,hq⟩ := hp (fun k => t (p k)) fun k => ht _
  obtain ⟨k,hk⟩ := (hq.eventually (gt_mem_nhds hε)).exists
  exact absurd hk (not_lt.mpr (hbig _))

/-- All parts of the propagation of chaos from the convergence along subsequences. -/
theorem chaos_assembled {P : Ensemble} {f : Path} {T : ℝ≥0∞} {g : Density} (hF : Tract g f)
    (hsym : ∀ N ≥ 2, ∀ t ≥ 0, SymmetricProb (P N t)) (hfin : ∀ N ≥ 2, ∀ t ≥ 0, FiniteN (P N t))
    (h : ∀ (j : ℕ) (m : ℕ → ℕ), Tendsto m atTop atTop → ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ t : ℕ → ℝ, (∀ k, t k ∈ timeSet T) →
      ∃ q : ℕ → ℕ, StrictMono q ∧ Tendsto (fun k => chaosError P f j (m (p (q k)) + 2) (t (q k))) atTop (𝓝 0)) :
    Chaos P f T := by
  refine ⟨fun N hN t ht => hfin N hN t ht.1,fun t ht => hF.ent t ht.1,fun j _ N hj hN t ht => ?_,
    fun j _ => chaos_uniform (h j)⟩
  obtain ⟨q,-,-,h₃,-,-,h₄,h₅,-⟩ := marginal_state (hsym N hN t ht.1) hj
  refine ⟨h₄,?_⟩
  have hi := (Marg.tensor_one (hF.adm t ht.1).1 (hF.adm t ht.1).2.1 (hF.adm t ht.1).2.2.1 (hF.one t ht.1) j).1
  exact (h₃.sub hi).abs.congr (h₅.mono fun W hW => by simp only [hW,Pi.sub_apply])

/-- Theorem 1.5 from the limit theorem for free sequences. -/
theorem chaos_of_core (core : ∀ γ b f₀, Soft γ b f₀ → SequenceTheorem γ b f₀) : SoftChaos := by
  intro γ b f₀ hS n hn P hP hE T hT huniq f hf
  obtain ⟨hl,hu,hb,hm,hf₀⟩ := hS
  obtain ⟨u,θ,hθ,hg,-⟩ := associated_state hf₀
  have hF := tract_of_global hl hu (K := .boltzmann b) ⟨hb,hm⟩ hθ hf₀ hg hf.1 hf.2
  have hsym (N : ℕ) (hN : N ≥ 2) (t : ℝ) (ht : t ≥ 0) : SymmetricProb (P N t) := by
    have h := hE N hN
    split_ifs at h
    · exact h.1 t ht
    · exact (h.2 t ht).1
  -- one sequence of numbers
  have seq (m : ℕ → ℕ) (hmt : Tendsto m atTop atTop) : Starts f₀ (fun k => P (m k + 2) 0) ∧
      Tendsto (fun k => n (m k + 2)) atTop (𝓝 ⊤) ∧ (∀ k, 0 < n (m k + 2)) ∧
      ∀ k, Moves (cutoff γ b) (n (m k + 2)) (P (m k + 2)) := by
    have hm2 : Tendsto (fun k => m k + 2) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hmt
    obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := hP
    exact ⟨⟨i₁,fun k => (i₂ _ (by omega)).1,fun k => ⟨(i₂ _ (by omega)).2.1,(i₂ _ (by omega)).2.2⟩,
      fun Φ hΦ => (i₃ Φ hΦ).comp hm2,i₄.comp hm2,i₅.comp hm2⟩,hn.2.comp hm2,fun k => hn.1 _ (by omega),
      fun k => hE _ (by omega)⟩
  have hfin (N : ℕ) (hN : N ≥ 2) (t : ℝ) (ht : t ≥ 0) : FiniteN (P N t) := by
    obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
    obtain ⟨s₁,s₂,s₃,s₄⟩ := seq id tendsto_id
    exact (core γ b f₀ ⟨hl,hu,hb,hm,hf₀⟩ id _ (fun k => P (k+2)) tendsto_id s₃ s₂ s₁ s₄).1 m t ht
  refine chaos_assembled hF hsym hfin fun j m hmt => ?_
  obtain ⟨s₁,s₂,s₃,s₄⟩ := seq m hmt
  obtain ⟨-,p,hp,hlim⟩ := core γ b f₀ ⟨hl,hu,hb,hm,hf₀⟩ m _ (fun k => P (m k + 2)) hmt s₃ s₂ s₁ s₄
  obtain ⟨P',h₁,⟨C,hC,h₂⟩,h₃,h₄,-⟩ := mixed_inputs hl hu hb hmt s₂ s₁ s₄
  rw [hg] at h₂ h₃
  exact ⟨p,hp,fun t ht => chaos_along hθ hg hmt s₁ h₁ hC h₂ h₃ h₄ (fun k => hfin _ (by omega)) (fun k => hsym _ (by omega))
    hp hlim huniq hf hF ht j⟩

end Kinetic.Kac
end
