module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open Real in
theorem exponential_tangent {X Y x y t : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Real.exp (t * Real.log x + (1-t) * Real.log y) ≤
      (Real.exp (t * Real.log X + (1-t) * Real.log Y) * t / X) * x +
      (Real.exp (t * Real.log X + (1-t) * Real.log Y) * (1-t) / Y) * y := by
  have h := convexOn_exp.2
    (Set.mem_univ (Real.log x - Real.log X))
    (Set.mem_univ (Real.log y - Real.log Y))
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul, Real.exp_sub, Real.exp_log hx, Real.exp_log hy,
    Real.exp_log hX, Real.exp_log hY] at h
  calc
    Real.exp (t * Real.log x + (1-t) * Real.log y) =
        Real.exp (t * Real.log X + (1-t) * Real.log Y) *
          Real.exp (t * (Real.log x - Real.log X) +
            (1-t) * (Real.log y - Real.log Y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (t * Real.log X + (1-t) * Real.log Y) *
          (t * (x / X) + (1-t) * (y / Y)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = (Real.exp (t * Real.log X + (1-t) * Real.log Y) * t / X) * x +
        (Real.exp (t * Real.log X + (1-t) * Real.log Y) * (1-t) / Y) * y := by
      ring

end Kinetic
end
