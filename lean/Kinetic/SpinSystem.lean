module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AngularFactor
public import Kinetic.TurnSystem

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem spinAngle_move (r : Spin) (k : Vel) :
    ‖k - spin r k‖ ≤ spinAngle r * ‖k‖ := by
  by_cases h : r.1 ∈ Icc (0:ℝ) 1
  · have hi : Real.cos (spinAngle r) = 1 - 2*r.1 :=
      Real.cos_arccos (by linarith [h.2]) (by linarith [h.1])
    have hc : 1 - spinAngle r^2/2 ≤ Real.cos (spinAngle r) := Real.one_sub_sq_div_two_le_cos
    refine (spin_move r k).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply le_of_sq_le_sq _ (Real.arccos_nonneg _)
    rw [mul_pow,Real.sq_sqrt h.1]
    unfold spinAngle deflectionAngle at hi hc
    linarith
  · rw [spin_apply,spinPlane,dite_eq_right h]
    change ‖k - frameAction r.2 (frameAction r.2⁻¹ k)‖ ≤ _
    rw [← frame_mul,mul_inv_cancel,frame_one,sub_self,norm_zero]
    exact mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)

namespace AngleFactor
variable {b : ℝ → ℝ} (A : AngleFactor b) {μ : Measure ℝ}

def liftFlux (V : Flux) (x : ℝ × Spin) (z : Pair) :=
  V x.1 (spinCollision (x.2,z)) / A.density (spinCollision (x.2,z))

theorem liftFlux_meas {V : Flux} (hv : Measurable (Function.uncurry V)) :
    Measurable (Function.uncurry (A.liftFlux V)) := by
  have hm : Measurable (fun p : (ℝ × Spin) × Pair => (p.1.2,p.2)) := by fun_prop
  have hj : Measurable (fun p : (ℝ × Spin) × Pair => spinCollision (p.1.2,p.2)) :=
    spinCollision_meas.comp hm
  have he : Measurable (fun p : (ℝ × Spin) × Pair => (p.1.1,spinCollision (p.1.2,p.2))) :=
    (measurable_fst.comp measurable_fst).prodMk hj
  exact (hv.comp he).div (A.density_meas.comp hj)

def system (hm : AngularMixture A.base μ) (a : ℝ) {V : Flux}
    (hv : Measurable (Function.uncurry V)) : TurnSystem Spin (spinLaw μ) a A.bound where
  R := spin
  ψ := spinAngle
  w := A.weight a
  U := A.liftFlux V
  measR := spin_measurable
  measψ := deflectionAngle_meas.comp measurable_fst
  measW := A.weight_meas a
  measU := A.liftFlux_meas hv
  nonneg := fun _ => Real.arccos_nonneg _
  moment := hm.moment_finite
  move := spinAngle_move
  weight := A.weight_bounds a
  one_le := A.one_le

end AngleFactor

end Kinetic
end
