module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FactsPrintedSystems
public import Kinetic.KacFixedLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac Kac.Flow Build

/-- A change of the state at the time zero on a null set does not matter for an evolution without a cut-off. -/
theorem approx_restart {N : ℕ} {R : ℝ≥0∞ → Kernel} {P : ℝ → Law N} {Q : Law N} (h : ApproxEvolution R P) (hQ : SymmetricProb Q)
    (e : P 0 =ᵐ[volume] Q) : ApproxEvolution R (Function.update P 0 Q) := by
  obtain ⟨h₁,U,h₂,h₃⟩ := h
  refine ⟨fun t ht => ?_,U,fun r hr => ⟨?_,(h₂ r hr).2⟩,fun t ht => ?_⟩
  · by_cases hz : t = 0
    · subst hz; rw [Function.update_self]; exact hQ
    · rw [Function.update_of_ne hz]; exact h₁ t ht
  · rw [Function.update_self]; exact (h₂ r hr).1.trans e
  · by_cases hz : t = 0
    · subst hz
      rw [Function.update_self]
      refine (h₃ 0 le_rfl).congr fun r => integral_congr_ae ?_
      filter_upwards [e] with V a
      rw [a]
    · rw [Function.update_of_ne hz]; exact h₃ t ht

/-- The particle systems of Theorems 1.3 to 1.5 exist for each initial state with a finite energy and entropy and for
all levels of the cut-off, also without any cut-off. At the time zero the particles are independent. -/
theorem levels_exist {f₀ : Density} (h0 : ProbState f₀) (γ : ℝ) (b : ℝ → ℝ) (n : ℕ → ℝ≥0∞) (hb : Measurable b) :
    ∃ P : Ensemble, Initial f₀ P ∧ (∀ N, P N 0 = tensor f₀ N) ∧ Evolution (cutoff γ b) n P := by
  have key (N : ℕ) : ∃ P : ℝ → Law N, P 0 = tensor f₀ N ∧
      (2 ≤ N → if n N = ⊤ then ApproxEvolution (cutoff γ b) P else MasterAt (cutoff γ b (n N)) P) := by
    by_cases hN : 2 ≤ N
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
      obtain ⟨hs,hp⟩ := tensor_sym h0 (m+2)
      by_cases hn : n (m+2) = ⊤
      · obtain ⟨P,hP0,hP⟩ := Kac.Fixed.approx_exists (γ := γ) hb hs
        exact ⟨Function.update P 0 (tensor f₀ (m+2)),Function.update_self _ _ _,fun _ => by rw [if_pos hn]; exact approx_restart hP hs hP0⟩
      · obtain ⟨A,hA⟩ := rate_cutoff (γ := γ) hb hn
        obtain ⟨h₁,h₂,h₃,h₄,-⟩ := hs
        obtain ⟨P,hP,hP0⟩ := system_exists hA h₁ h₂ h₃ h₄ hp
        exact ⟨P,hP0,fun _ => by rw [if_neg hn]; exact hP⟩
    · exact ⟨fun _ => tensor f₀ N,rfl,fun h => absurd h hN⟩
  choose P hP₀ hP using key
  exact ⟨P,independent_initial h0 hP₀,hP₀,hP⟩

end Kinetic.Printed
end
