module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.SymmetryKernel
public import Kinetic.KernelUnit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gVel_unit {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    (∫⁻ v : Vel, ENNReal.ofReal (gVel δ (v-x))) = 1 := by
  have ha : 0 < 2 * δ^2 := by positivity
  have hd' : 0 < Real.sqrt (2 * δ^2) := Real.sqrt_pos.mpr ha
  have h : 2 * Real.pi * δ^2 = Real.pi * (2 * δ^2) := by ring
  simpa only [gVel, gCenter, Real.sq_sqrt ha.le, h] using center_unit hd' x

private lemma gauss_poly_deriv (C a i n d : ℝ) (hd : d ≠ 0) :
    HasDerivAt
      (fun t : ℝ => C * Real.exp (-(a + t * (2 * i) + t^2 * n) / (2 * d)))
      (-i / d * (C * Real.exp (-a / (2 * d)))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * (2 * i)) (2 * i) 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul_const (2 * i)).congr_deriv (one_mul _)
  have h2 : HasDerivAt (fun t : ℝ => t^2 * n) 0 0 :=
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const n).congr_deriv (by simp)
  have h3 : HasDerivAt (fun t : ℝ => a + t * (2 * i)) (2 * i) 0 :=
    h1.const_add a
  have h4 : HasDerivAt (fun t : ℝ => a + t * (2 * i) + t^2 * n) (2 * i + 0) 0 :=
    h3.add h2
  have h5 : HasDerivAt (fun t : ℝ => -(a + t * (2 * i) + t^2 * n))
      (-(2 * i + 0)) 0 := h4.neg
  have h6 : HasDerivAt (fun t : ℝ => -(a + t * (2 * i) + t^2 * n) / (2 * d))
      (-(2 * i + 0) / (2 * d)) 0 := h5.div_const (2 * d)
  have h7 : HasDerivAt
      (fun t : ℝ => C * Real.exp (-(a + t * (2 * i) + t^2 * n) / (2 * d)))
      (C * (Real.exp (-(a + 0 * (2 * i) + (0:ℝ)^2 * n) / (2 * d)) *
        (-(2 * i + 0) / (2 * d)))) 0 := h6.exp.const_mul C
  have e1 : -(a + 0 * (2 * i) + (0:ℝ)^2 * n) / (2 * d) = -a / (2 * d) := by
    first
    | (simp; done)
    | ring
  have e2 : -(2 * i + 0) / (2 * d) = -i / d := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hd) hd]
    ring
  refine h7.congr_deriv ?_
  rw [e1, e2]
  ring

theorem gVel_derivative {δ : ℝ} (hd : 0 < δ) (v u : Vel) :
    HasDerivAt (fun t : ℝ => gVel δ (v+t • u))
      (-(inner ℝ v u) / δ^2 * gVel δ v) 0 := by
  have h := gauss_poly_deriv ((2 * Real.pi * δ^2) ^ (-3/2 : ℝ))
    (‖v‖^2) (inner ℝ v u) (‖u‖^2) (δ^2) (pow_ne_zero 2 hd.ne')
  have hfun : (fun t : ℝ => gVel δ (v+t • u)) = fun t : ℝ =>
      (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) *
        Real.exp (-(‖v‖^2 + t * (2 * inner ℝ v u) + t^2 * ‖u‖^2) / (2 * δ^2)) := by
    funext t
    have hsq : ‖v + t • u‖^2 =
        ‖v‖^2 + t * (2 * inner ℝ v u) + t^2 * ‖u‖^2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    unfold gVel
    rw [hsq]
  rw [hfun]
  exact h

end Kinetic
end
