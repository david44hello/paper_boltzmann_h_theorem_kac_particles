module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeZero
public import Kinetic.NoCutWarmKept

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

/-- No energy of a Maxwell gas escapes to large velocities, uniformly in the time. -/
theorem warm_free {b : ℝ → ℝ} (hh : Kinetic.Hard 0 b) : WarmFree b :=
  fun _ h0 _ hf => NoCut.kept_tails hh h0 hf.sol

/-- The entropy identity for the solutions that belong to particle systems. -/
def Balanced : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ), Kinetic.Hard γ b → ∀ f₀ P, Initial f₀ P → Master (fun _ => power γ b) P →
    ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T

theorem balanced_of_kept (hE : EntropyKept) : Balanced := fun γ b hh f₀ _ hI _ f hf => by
  obtain ⟨_,hA⟩ := ample_of_hard hh
  exact hE γ b hh f₀ hI.1 f (kept_free hA hI.1 hf)

/-- The entropy identity from the particles and the chain rule. -/
theorem balanced_of_chain (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept)
    (hc : ∀ γ b, Kinetic.Hard γ b → NoCut.HardChain γ b) : Balanced := fun γ b hh f₀ P hI hP f hf => by
  obtain ⟨_,hA⟩ := ample_of_hard hh
  have hk := kept_free hA hI.1 hf
  refine Hard.identity_hard sp hh (hc γ b hh) hI hP hk (momentum_fixed hA hI.1 hf) ?_
    fun g hg => unique_free hU hh hI.1 hg hf
  rcases hh.1.eq_or_lt with hz|hz
  · subst hz
    exact Hard.moments_flat hk
  · exact Hard.moments_hard hM hh hz hI.1 hk

/-- Theorem 1.7(a) and (c). -/
theorem chaos_result (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) (hB : Balanced) (hL : FloorLate) : HardChaos := by
  intro γ b hh f₀ P hI hP
  have B : Bed γ b f₀ := bed_of hU hM (fun hz => by subst hz; exact warm_free hh) hh hI.1 (hB γ b hh f₀ P hI hP)
  refine ⟨solution_exists sp hh B hI hP,fun f hf => ?_⟩
  have hc := chaos_free sp hh B hI hP hf
  have hH (t : ℝ) (ht : t ≥ 0) : EntropyFinite (f t) ∧ entropy (f t) ≤ entropy f₀ :=
    ⟨((B.course f hf).state ht).2.2,((B.course f hf).decrease le_rfl ht).trans (B.course f hf).start.le⟩
  refine ⟨hc,production_free sp hh B hI hP hf,fun hb => ?_⟩
  have hl := hL γ b hh hb f₀ hI.1 f hf _ hH ⟨_,tends_maxwell hh B hf⟩
  obtain ⟨_,hA⟩ := ample_of_hard hh
  exact ⟨fun t₀ ht₀ => strong_free hh B hI hP hf hc ht₀.le (hl t₀ ht₀),
    fun hg => strong_free hh B hI hP hf hc le_rfl (floor_zero hA hI.1 hf hg (hl 1 one_pos))⟩

/-- Theorem 1.7. -/
theorem hard_result (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) (hB : Balanced) (hL : FloorLate) : thmHard :=
  ⟨chaos_result sp hU hM hB hL,relaxation_free sp hU hM (fun _ hh => warm_free hh) hB⟩

end Kinetic.Kac.Free
end
