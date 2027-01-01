module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma norm_sq_vel (v : Vel) : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma quadratic_of_ne_zero {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    quadratic u x = ENNReal.ofReal (u ^ 2 / x) := by
  unfold quadratic
  by_cases hu : u = 0
  · simp [hu]
  · simp [hu, hx]

private lemma quadratic_sum_aux {x : ℝ} (hx : 0 ≤ x) (v : Vel) :
    quadratic ‖v‖ x = ∑ i : Fin 3, quadratic (v i) x := by
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hv : ‖v‖ = 0
    · have h0 : ∀ i : Fin 3, v i = 0 := by
        have hsum : ∑ i : Fin 3, (v i) ^ 2 = 0 := by
          rw [← norm_sq_vel, hv]
          simp
        rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum
        · intro i
          exact sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))
        · intro j _
          exact sq_nonneg (v j)
      simp [quadratic, hv, h0]
    · have hne : ∃ i : Fin 3, v i ≠ 0 := by
        by_contra h
        have h0 : ∀ i : Fin 3, v i = 0 := fun i => by
          by_contra hi
          exact h ⟨i, hi⟩
        have hsq : ‖v‖ ^ 2 = 0 := by
          rw [norm_sq_vel]
          simp [h0]
        exact hv (sq_eq_zero_iff.mp hsq)
      obtain ⟨i, hi⟩ := hne
      have hlhs : quadratic ‖v‖ 0 = ⊤ := by simp [quadratic, hv]
      have hi_top : quadratic (v i) 0 = ⊤ := by simp [quadratic, hi]
      rw [hlhs]
      refine le_antisymm ?_ le_top
      calc (⊤ : ℝ≥0∞) = quadratic (v i) 0 := hi_top.symm
        _ ≤ ∑ j : Fin 3, quadratic (v j) 0 :=
          Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ quadratic (v j) 0)) (Finset.mem_univ i)
  · simp_rw [quadratic_of_ne_zero hx0]
    rw [norm_sq_vel, Finset.sum_div]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (sq_nonneg (v i)) hx

theorem quadratic_component {x : ℝ} (hx : 0 ≤ x) (v : Vel) (i : Fin 3) :
    quadratic (v i) x ≤ quadratic ‖v‖ x := by
  rw [quadratic_sum_aux hx v]
  exact Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ quadratic (v j) x)) (Finset.mem_univ i)

theorem quadratic_sum {x : ℝ} (hx : 0 ≤ x) (v : Vel) :
    quadratic ‖v‖ x = ∑ i : Fin 3, quadratic (v i) x :=
  quadratic_sum_aux hx v

end Kinetic
end
