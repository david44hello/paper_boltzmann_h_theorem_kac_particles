module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.VelocityBounds
public import Kinetic.TangentRotations
public import Kinetic.TestRotLimit
public import Kinetic.AngularTest
public import Kinetic.LandauBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

theorem angular_test_limit {φ : ℕ → Density} {g : Density}
    (hg : ContDiff ℝ ∞ g) (hφ : ∀ n, IsTest (φ n))
    (h : ∀ v, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 v] g) (z : Pair) :
    ∀ᶠ n in atTop, testL (φ n) z = testL g z := by
  filter_upwards [h (z.1 + (1/2:ℝ) • z.2), h (z.1 - (1/2:ℝ) • z.2)] with n hp hm
  ext i
  rw [testL_component (hφ n).1, testL_component hg, hp.fderiv_eq, hm.fderiv_eq]

end Kinetic
end
