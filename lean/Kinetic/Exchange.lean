module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Particles
public import Kinetic.Energy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem sum_eq_of_pair_eq {N : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin N) (hne : i ≠ j) (f g : Fin N → M)
    (hpair : f i + f j = g i + g j)
    (hrest : ∀ a, a ≠ i → a ≠ j → f a = g a) :
    (∑ a, f a) = ∑ a, g a := by
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ f hi, ← Finset.add_sum_erase _ g hi,
      ← Finset.add_sum_erase _ f hj, ← Finset.add_sum_erase _ g hj,
      ← add_assoc (f i) (f j), ← add_assoc (g i) (g j), hpair]
  apply congrArg ((g i + g j) + ·)
  refine Finset.sum_congr rfl ?_
  intro a ha
  obtain ⟨haj, ha'⟩ := Finset.mem_erase.mp ha
  exact hrest a (Finset.mem_erase.mp ha').1 haj

theorem particle_jump_inv {N : ℕ} (i j : Fin N) (hne : i ≠ j) (V : State N) (σ : Direction) :
    let W := jumpState i j V σ
    (∑ a, W a) = ∑ a, V a ∧ (∑ a, ‖W a‖^2) = ∑ a, ‖V a‖^2 := by
  intro W
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hpair : W i + W j = V i + V j ∧
      ‖W i‖^2 + ‖W j‖^2 = ‖V i‖^2 + ‖V j‖^2 := by
    simp only [W, jumpState, Function.update_of_ne hne, Function.update_self]
    exact collision_invariants (V i) (V j) σ.val hσ
  have hrest : ∀ a, a ≠ i → a ≠ j → W a = V a := by
    intro a hai haj
    simp only [W, jumpState, Function.update_of_ne haj, Function.update_of_ne hai]
  constructor
  · exact sum_eq_of_pair_eq i j hne W V hpair.1 hrest
  · refine sum_eq_of_pair_eq i j hne (fun a => ‖W a‖^2)
      (fun a => ‖V a‖^2) hpair.2 ?_
    intro a hai haj
    rw [hrest a hai haj]

end Kinetic
end
