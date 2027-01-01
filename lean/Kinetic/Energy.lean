module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Momentum and energy for one binary collision with any unit outgoing direction. -/
theorem collision_invariants (v w σ : Space3) (hσ : ‖σ‖ = 1) :
    let c := (1/2 : ℝ) • (v+w)
    let d := (‖v-w‖/2) • σ
    (c+d) + (c-d) = v+w ∧ ‖c+d‖^2 + ‖c-d‖^2 = ‖v‖^2 + ‖w‖^2 := by
  intro c d
  constructor
  · calc
      (c+d) + (c-d) = c + c := by abel
      _ = v+w := by
        unfold c
        rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
  · have hc : ‖c‖ = ‖v+w‖ / 2 := by
      unfold c
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      ring
    have hd : ‖d‖ = ‖v-w‖ / 2 := by
      unfold d
      rw [norm_smul, hσ, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_add_sq_real c d, norm_sub_sq_real c d, hc, hd,
      div_pow, div_pow, norm_add_sq_real v w, norm_sub_sq_real v w]
    ring

end Kinetic
end
