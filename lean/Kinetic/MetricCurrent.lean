module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricRiesz

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}
variable {H : Space T}

def current (B : Kernel) (g : Path) (m : ℝ → ℝ) (H : Space T) : Flux :=
  fun t z => 2 * amp B g m (t,z) * H (t,z)

theorem current_cost {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (y : ℝ) :
    quadratic (2 * Real.sqrt (r*w) * y) w ≤ ENNReal.ofReal (4*r * y^2) := by
  rcases hw.eq_or_lt with hw|hw
  · subst w
    simp [quadratic]
  rw [quadratic_pos_formula hw]
  apply le_of_eq
  congr 1
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hr hw.le)]
  field_simp
  <;> ring

theorem Lift.action_bound (P : Lift γ b E T f g m)
    (hH : ∀ᵐ t ∂times T, fiber H t ≤ rootSpeed m t) :
    ∀ᵐ t ∂times T, actionPath (power γ b) g (current (power γ b) g m H) t ≤
      ENNReal.ofReal (m t) ^ 2 := by
  filter_upwards [hH,P.nonneg,slice_mem H,ae_restrict_mem measurableSet_Ioc]
    with t ht hmt hi h
  have hg := (P.ball t (Ioc_subset_Icc_self h)).1
  have he : fiber H t ^ 2 ≤ m t := (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2).trans_eq
    (Real.sq_sqrt hmt)
  rw [fiber_sq] at he
  have h₁ : (∫⁻ z, quadratic (current (power γ b) g m H t z) (mobility (power γ b) g t z)
      ∂collisionLaw) ≤ ∫⁻ z, ENNReal.ofReal (4*m t * H (t,z)^2) ∂collisionLaw :=
    lintegral_mono fun z => current_cost hmt (mobility_nn hg γ b z) _
  refine (ENNReal.div_le_div_right h₁ 4).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrable_sq.const_mul (4*m t))
    (ae_of_all _ fun z => mul_nonneg (by positivity) (sq_nonneg _)),integral_const_mul,
    ← ENNReal.ofReal_pow hmt,← ENNReal.ofReal_ofNat (n := 4),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith only [mul_le_mul_of_nonneg_left he hmt]

theorem Lift.length_finite (P : Lift γ b E T f g m)
    (hH : ∀ᵐ t ∂times T, fiber H t ≤ rootSpeed m t) :
    total (lengthRate (power γ b) g (current (power γ b) g m H)) 0 T < ⊤ := by
  have hfin : (∫⁻ t, ENNReal.ofReal (m t) ∂times T) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal P.int P.nonneg]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [P.action_bound hH] with t ht
  refine (ENNReal.rpow_le_rpow ht (show (0:ℝ) ≤ 1/2 by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

end Transport

end Kinetic
end
