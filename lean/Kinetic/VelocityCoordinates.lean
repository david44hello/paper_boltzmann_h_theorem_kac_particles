module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def velocities (z : Pair) : Pair :=
  (z.1 + (1/2:ℝ) • z.2, z.1 - (1/2:ℝ) • z.2)

def centerRelative (z : Pair) : Pair := ((1/2:ℝ) • (z.1 + z.2), z.1 - z.2)

theorem velocities_inverse (z : Pair) : velocities (centerRelative z) = z := by
  apply Prod.ext <;> simp only [velocities, centerRelative] <;> module

theorem centerRelative_inverse (z : Pair) : centerRelative (velocities z) = z := by
  apply Prod.ext <;> simp only [velocities, centerRelative] <;> module

def velocityEquiv : Pair ≃ᵐ Pair where
  toFun := velocities
  invFun := centerRelative
  left_inv := centerRelative_inverse
  right_inv := velocities_inverse
  measurable_toFun := by change Measurable velocities; unfold velocities; fun_prop
  measurable_invFun := by change Measurable centerRelative; unfold centerRelative; fun_prop

def binaryDensity (f : Density) (z : Pair) : ℝ := pairValue f z.1 z.2

theorem binary_even (f : Density) : evenPair (binaryDensity f) := by
  intro c k
  simp [binaryDensity, pairValue, sub_eq_add_neg, mul_comm]

end Kinetic
end
