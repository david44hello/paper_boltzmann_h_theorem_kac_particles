module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutEndRelax
public import Kinetic.NoCutEndAlong
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density}

theorem sequence_mono {S S' : SolClass} (h : ∀ f, S f → S' f) {D : Dissipation} {n : ℕ → ℕ} {B : ℕ → Kernel}
    {P : ∀ k, ℝ → Law (n k + 2)} {p : ℕ → ℕ} (hl : SequenceLimit S D B P p) : SequenceLimit S' D B P p := by
  obtain ⟨Ω,mΩ,μ,f,h₁,h₂,h₃⟩ := hl
  exact ⟨Ω,mΩ,μ,f,h₁,h₂.mono fun ω => h _,h₃⟩

/-- The limit theorem for a sequence of systems whose number, cut-off and initial states vary freely. -/
theorem sequence_full (hb : Measurable b) (drives : Drives γ b) (carried : Carried γ b) (settles : Settles γ b)
    {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P : ∀ k, ℝ → Law (n k + 2)} (hn : Tendsto n atTop atTop) (hr0 : ∀ k, 0 < r k)
    (hr : Tendsto r atTop (𝓝 ⊤)) (h0 : Starts f₀ (fun k => P k 0)) (hM : ∀ k, Moves (hardCut γ b) (r k) (P k)) :
    (∀ k, ∀ t ≥ 0, FiniteN (P k t)) ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
      SequenceLimit (Full γ b f₀) (productionB (power γ b)) (fun k => hardCut γ b (r k)) P p := by
  obtain ⟨C,hC⟩ := drives (energy f₀)
  obtain ⟨P',hP,M⟩ := hC f₀ h0.state le_rfl n r P hn hr0 hr h0 hM
  have h0' : Starts f₀ (fun k => P' k 0) := starts_congr (fun k => hP k 0 le_rfl) (fun k => (M.herd k).sym 0 le_rfl) h0
  obtain ⟨hfin,p,hp,-,-,-,-,-,-,hlim⟩ := core_limit hb M h0' carried settles
  exact ⟨fun k t ht => finite_congr (hP k t ht) (hfin k t ht),p,hp,
    sequence_congr (fun k => hardCut_borel hb _) (fun k t ht => (moves_sym (hM k) ht).1) (fun k t ht => ((M.herd k).sym t ht).1) hP hlim⟩

theorem tensor_ae {f g : Density} (h : f =ᵐ[volume] g) (j : ℕ) : tensor f j =ᵐ[volume] tensor g j := by
  have : ∀ᵐ V : State j, ∀ i, f (V i) = g (V i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin j => (volume : Measure Vel)) i).ae h
  filter_upwards [this] with V hV
  exact Finset.prod_congr rfl fun i _ => hV i

/-- The propagation of chaos depends only on the densities up to null sets. -/
theorem chaos_congr {P : Ensemble} {f g : Path} {T : ℝ≥0∞} (h : ∀ t ∈ timeSet T, f t =ᵐ[volume] g t) (hc : Chaos P f T) : Chaos P g T := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have he {t : ℝ} (ht : t ∈ timeSet T) : entropy (f t) = entropy (g t) := entropy_congr (h t ht)
  have hd {j N : ℕ} {t : ℝ} (ht : t ∈ timeSet T) : marginalDist j (P N t) (f t) = marginalDist j (P N t) (g t) :=
    integral_congr_ae ((tensor_ae (h t ht) j).mono fun W hW => by simp only [hW])
  refine ⟨h₁,fun t ht => (h₂ t ht).congr ((h t ht).mono fun v hv => by simp only [hv]),fun j hj N hN hN' t ht => ?_,fun j hj => ?_⟩
  · obtain ⟨h₅,h₆⟩ := h₃ j hj N hN hN' t ht
    exact ⟨h₅,h₆.congr ((tensor_ae (h t ht) j).mono fun W hW => by simp only [hW])⟩
  · exact (h₄ j hj).congr (Eventually.of_forall fun N t ht => by simp only [he ht,hd ht])

/-- Chaos propagates as long as the solution is unique. -/
theorem chaos_unique (hb : Measurable b) (drives : Drives γ b) (carried : Carried γ b) (settles : Settles γ b)
    {n : ℕ → ℝ≥0∞} {P : Ensemble} (hn : Levels n) (hP : Initial f₀ P) (hE : Evolution (hardCut γ b) n P) :
    Propagates (noncutoff γ b f₀) P := by
  intro T hT huniq f hf
  have hf₀ := hP.1
  obtain ⟨u,θ,hθ,hg,-⟩ := associated_state hf₀
  have hsym (N : ℕ) (hN : N ≥ 2) (t : ℝ) (ht : t ≥ 0) : SymmetricProb (P N t) := by
    have h := hE N hN
    split_ifs at h
    · exact h.1 t ht
    · exact (h.2 t ht).1
  have seq (m : ℕ → ℕ) (hmt : Tendsto m atTop atTop) : Starts f₀ (fun k => P (m k + 2) 0) ∧
      Tendsto (fun k => n (m k + 2)) atTop (𝓝 ⊤) ∧ (∀ k, 0 < n (m k + 2)) ∧
      ∀ k, Moves (hardCut γ b) (n (m k + 2)) (P (m k + 2)) :=
    ⟨ensemble_starts hP hmt,hn.2.comp (tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hmt),fun k => hn.1 _ (by omega),
      fun k => hE _ (by omega)⟩
  obtain ⟨s₁,s₂,s₃,s₄⟩ := seq id tendsto_id
  obtain ⟨hfin₀,p₀,-,Ω,mΩ,ρ,ff,hρ,hfull,-⟩ := sequence_full hb drives carried settles (n := id) (P := fun k => P (k+2)) tendsto_id s₃ s₂ s₁ s₄
  have hfin (N : ℕ) (hN : N ≥ 2) (t : ℝ) (ht : t ≥ 0) : FiniteN (P N t) := by
    obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
    exact hfin₀ m t ht
  -- one of the random solutions stands for the given one
  obtain ⟨ω,hω⟩ := hfull.exists
  refine chaos_congr (f := ff ω) (fun t ht => huniq _ hω.1 _ hf t ht) ?_
  have hF := full_tract hf₀ hω
  refine chaos_assembled hF hsym hfin fun j m hmt => ?_
  obtain ⟨s₁,s₂,s₃,s₄⟩ := seq m hmt
  obtain ⟨-,p,hp,hlim⟩ := sequence_full hb drives carried settles (P := fun k => P (m k + 2)) hmt s₃ s₂ s₁ s₄
  obtain ⟨C,hC⟩ := drives (energy f₀)
  obtain ⟨P',h₁,M⟩ := hC f₀ hf₀ le_rfl m (fun k => n (m k + 2)) (fun k => P (m k + 2)) hmt s₃ s₂ s₁ s₄
  have h0' : Starts f₀ (fun k => P' k 0) := starts_congr (fun k => h₁ k 0 le_rfl) (fun k => (M.herd k).sym 0 le_rfl) s₁
  obtain ⟨C₀,hC₀,h₂⟩ := h0'.level hθ hg
  have h₃ := M.herd
  rw [hg] at hF h₃
  exact ⟨p,hp,fun t ht => chaos_sway hθ hg hmt s₁ h₁ hC₀ h₂ h₃ M.sway (fun k => hfin _ (by omega)) (fun k => hsym _ (by omega))
    hp (sequence_mono (fun _ h => h.1) hlim) huniq hω.1 hF ht j⟩

/-- No entropy is lost in the limit. -/
theorem no_loss (hb : Measurable b) (drives : Drives γ b) (carried : Carried γ b) (settles : Settles γ b)
    {n : ℕ → ℝ≥0∞} {P : Ensemble} (hn : Levels n) (hP : Initial f₀ P) (hE : Evolution (hardCut γ b) n P) :
    NoLoss (noncutoff γ b f₀) (productionB (power γ b)) (fun N => hardCut γ b (n N)) P := by
  have seq (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) := sequence_full (f₀ := f₀) hb drives carried settles (n := m) (r := fun k => n (m k + 2))
    (P := fun k => P (m k + 2)) hm (fun k => hn.1 _ (by omega)) (hn.2.comp (tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hm))
    (ensemble_starts hP hm) (fun k => hE _ (by omega))
  refine noLoss_of_sequences (fun N hN t ht => ?_) fun m hm => ?_
  · obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
    exact (seq id tendsto_id).1 m t ht
  · obtain ⟨-,p,hp,hlim⟩ := seq m hm
    exact ⟨p,hp,sequence_mono (fun _ h => h.1) hlim⟩

/-- Theorem 1.9 from its parts. -/
theorem nocut_of_parts (drives : ∀ γ b, Steep γ b → Drives γ b) (carried : ∀ γ b, Steep γ b → Carried γ b)
    (settles : ∀ γ b, Steep γ b → Settles γ b) (static : ∀ γ b, Steep γ b → Static γ b)
    (umax : ∀ b, Steep 0 b → ∀ f₀, ProbState f₀ → UniqueThrough (noncutoff 0 b f₀) ⊤)
    (uhey : ∀ γ b, Steep γ b → 0 < γ → HeydeckerKernel b → ∃ q ≥ (2:ℝ), ∀ f₀, ProbState f₀ → HighMoment q f₀ →
      UniqueThrough (noncutoff γ b f₀) ⊤) : thmNoCut := by
  intro γ hl hu b hb hm hw
  have h : Steep γ b := ⟨hl,hu,hb,hm,hw⟩
  have hD := drives γ b h
  have hC := carried γ b h
  have hS := settles γ b h
  refine ⟨fun f₀ hf₀ => ?_,fun hg E H ε hε => relax_uniform hb.1 hg hD hC hS (static γ b h) E H hε,?_⟩
  · rcases hl.eq_or_lt with hg | hg
    · subst hg
      exact relax_maxwell hb.1 hD hC hS hf₀ (umax b h f₀ hf₀)
    · intro ε hε
      obtain ⟨T,hT,hall⟩ := relax_uniform hb.1 hg hD hC hS (static γ b h) (energy f₀) (entropy f₀) hε
      exact ⟨T,hT,hall f₀ ⟨hf₀,le_rfl,le_rfl⟩⟩
  · obtain ⟨q,hq,huniq⟩ : ∃ q ≥ (2:ℝ), ∀ f₀, ProbState f₀ → (γ = 0 ∨ (0 < γ ∧ HeydeckerKernel b ∧ HighMoment q f₀)) →
        UniqueThrough (noncutoff γ b f₀) ⊤ := by
      by_cases hk : 0 < γ ∧ HeydeckerKernel b
      · obtain ⟨q,hq,hall⟩ := uhey γ b h hk.1 hk.2
        refine ⟨q,hq,fun f₀ hf₀ hc => ?_⟩
        rcases hc with hc | hc
        · exact absurd hc hk.1.ne'
        · exact hall f₀ hf₀ hc.2.2
      · refine ⟨2,le_rfl,fun f₀ hf₀ hc => ?_⟩
        rcases hc with hc | hc
        · subst hc
          exact umax b h f₀ hf₀
        · exact absurd ⟨hc.1,hc.2.1⟩ hk
    refine ⟨q,hq,fun f₀ n P hn hP hE => ?_⟩
    have hprop := chaos_unique hb.1 hD hC hS hn hP hE
    refine ⟨no_loss hb.1 hD hC hS hn hP hE,hprop,fun hc => ?_⟩
    have hun := huniq f₀ hP.1 hc
    exact ⟨hun,fun f hf => hprop ⊤ ENNReal.zero_lt_top hun f hf⟩

end Kinetic.NoCut
end
