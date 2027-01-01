module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.GaussianSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma relative_moment_bound {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    Real.exp (-t^2 / (4 * δ^2)) * t ≤
      (1 + 8 * δ^2) * Real.exp (-(1 / (8 * δ^2)) * t^2) := by
  have ha : 0 < 8 * δ^2 := by positivity
  have hx : 0 ≤ t^2 / (8 * δ^2) := by positivity
  have he := Real.add_one_le_exp (t^2 / (8 * δ^2))
  have h1 : 1 ≤ Real.exp (t^2 / (8 * δ^2)) :=
    (le_add_of_nonneg_left hx).trans he
  have h2 : t^2 ≤ Real.exp (t^2 / (8 * δ^2)) * (8 * δ^2) :=
    (div_le_iff₀ ha).mp ((le_add_of_nonneg_right zero_le_one).trans he)
  have ht : t ≤ (1 + 8 * δ^2) * Real.exp (t^2 / (8 * δ^2)) := by
    rw [add_mul, one_mul, mul_comm (8 * δ^2)]
    have ht' : t ≤ 1 + t^2 := by
      nlinarith [sq_nonneg (2 * t - 1)]
    exact ht'.trans (add_le_add h1 h2)
  have heq : -t^2 / (4 * δ^2) + t^2 / (8 * δ^2) =
      -(1 / (8 * δ^2)) * t^2 := by
    field_simp [hd.ne'] <;> ring
  calc
    Real.exp (-t^2 / (4 * δ^2)) * t
        ≤ Real.exp (-t^2 / (4 * δ^2)) *
          ((1 + 8 * δ^2) * Real.exp (t^2 / (8 * δ^2))) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = (1 + 8 * δ^2) * Real.exp (-(1 / (8 * δ^2)) * t^2) := by
      rw [mul_left_comm, ← Real.exp_add, heq]

theorem relative_first_moment {δ : ℝ} (hd : 0 < δ) :
    Integrable (fun k : Vel => gRel δ k * ‖k‖) := by
  have hg := gaussian_space (b := 1 / (8 * δ^2)) (by positivity)
  have hi : Integrable (fun k : Vel =>
      Real.exp (-‖k‖^2 / (4 * δ^2)) * ‖k‖) := by
    refine (hg.const_mul (1 + 8 * δ^2)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · filter_upwards with k
      have hn : 0 ≤ Real.exp (-‖k‖^2 / (4 * δ^2)) * ‖k‖ := by
        positivity
      rw [Real.norm_of_nonneg hn]
      exact relative_moment_bound hd ‖k‖
  simpa only [gRel, mul_assoc] using
    hi.const_mul ((4 * (Real.pi * δ^2)) ^ (-3/2 : ℝ))

end Kinetic
end
