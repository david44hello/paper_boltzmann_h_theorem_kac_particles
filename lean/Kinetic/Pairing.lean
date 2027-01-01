module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Passage in a strong–weak product with uniform norm control. -/
theorem strong_weak_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : ℕ → E} {u v : E} {C : ℝ} (hx : Tendsto x atTop (𝓝 u))
    (hy : ∀ n, ‖y n‖ ≤ C)
    (hw : ∀ z : E, Tendsto (fun n => inner ℝ z (y n)) atTop (𝓝 (inner ℝ z v))) :
    Tendsto (fun n => inner ℝ (x n) (y n)) atTop (𝓝 (inner ℝ u v)) := by
  have hsub : Tendsto (fun n => x n - u) atTop (𝓝 (u - u)) :=
    hx.sub tendsto_const_nhds
  have hlim : Tendsto (fun n => ‖x n - u‖ * C) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using hsub.norm.mul_const C
  have hdiff : Tendsto
      (fun n => inner ℝ (x n) (y n) - inner ℝ u (y n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [← inner_sub_left]
    calc
      ‖inner ℝ (x n - u) (y n)‖ ≤ ‖x n - u‖ * ‖y n‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖x n - u‖ * C :=
        mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hw u)

end Kinetic
end
