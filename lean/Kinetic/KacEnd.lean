module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {f₀ : Density}

/-- The numbers of the particles in an ensemble can be chosen freely. -/
theorem ensemble_starts {P : Ensemble} (hP : Initial f₀ P) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Starts f₀ (fun k => P (m k + 2) 0) := by
  have hm2 : Tendsto (fun k => m k + 2) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hm
  obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := hP
  exact ⟨i₁,fun k => (i₂ _ (by omega)).1,fun k => ⟨(i₂ _ (by omega)).2.1,(i₂ _ (by omega)).2.2⟩,
    fun Φ hΦ => (i₃ Φ hΦ).comp hm2,i₄.comp hm2,i₅.comp hm2⟩

/-- The limit for one sequence in the form of the theorem for an ensemble. -/
theorem random_of_sequence {S : SolClass} {D : Dissipation} {R : Rates} {P : Ensemble}
    (hfin : ∀ N ≥ 2, ∀ t ≥ 0, FiniteN (P N t)) {n p : ℕ → ℕ}
    (h : SequenceLimit S D (fun k => R (n k + 2)) (fun k => P (n k + 2)) p) :
    RandomLimit S D R P (fun k => n (p k) + 2) := by
  obtain ⟨Ω,mΩ,μ,f,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  exact ⟨Ω,mΩ,μ,f,h₁,h₂,h₃,hfin,h₄,h₅,h₆,Eventually.of_forall h₇,h₈,Eventually.of_forall h₉,h₁₀⟩

theorem noLoss_of_sequences {S : SolClass} {D : Dissipation} {R : Rates} {P : Ensemble}
    (hfin : ∀ N ≥ 2, ∀ t ≥ 0, FiniteN (P N t))
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∃ p : ℕ → ℕ, StrictMono p ∧
      SequenceLimit S D (fun k => R (n k + 2)) (fun k => P (n k + 2)) p) : NoLoss S D R P := by
  intro N hN
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 2))
  let n (k : ℕ) := N (k+K) - 2
  have hn (k : ℕ) : N (k+K) = n k + 2 := by
    have := hK (k+K) (Nat.le_add_left _ _)
    simp only [n]
    omega
  have hs : Tendsto (fun k => N (k+K)) atTop atTop := hN.comp (tendsto_add_atTop_nat K)
  have hnt : Tendsto n atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hs.eventually (eventually_ge_atTop (b+2))] with k hk
    rw [hn] at hk
    omega
  obtain ⟨p,hp,hlim⟩ := h n hnt
  refine ⟨fun k => p k + K,fun a b hab => Nat.add_lt_add_right (hp hab) K,?_⟩
  have e : N ∘ (fun k => p k + K) = fun k => n (p k) + 2 := funext fun k => hn (p k)
  rw [e]
  exact random_of_sequence hfin hlim

/-- Theorem 1.4 from the limit theorem for free sequences. -/
theorem limit_of_core (core : ∀ γ b f₀, Soft γ b f₀ → SequenceTheorem γ b f₀) : SoftLimit := by
  intro γ b f₀ hS n hn P hP hE
  have seq (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) := core γ b f₀ hS m (fun k => n (m k + 2)) (fun k => P (m k + 2)) hm
    (fun k => hn.1 _ (by omega)) (hn.2.comp (tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hm))
    (ensemble_starts hP hm) (fun k => hE _ (by omega))
  refine noLoss_of_sequences (fun N hN t ht => ?_) fun m hm => (seq m hm).2
  obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
  exact (seq id tendsto_id).1 m t ht

end Kinetic.Kac
end
