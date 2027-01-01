module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_space {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel => Real.exp (-b * ‖v‖^2)) := by
  have hb' : 0 < (b : ℂ).re := hb
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (c := 0) (w := (0 : Vel)) hb'
  simpa only [zero_mul, mul_zero, add_zero, zero_add, Complex.norm_exp,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re] using h.norm

end Kinetic
end
