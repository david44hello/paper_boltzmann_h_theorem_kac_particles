module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Turn

/-! ### The mean of a negative power over a Gaussian -/

theorem dim_three : Module.finrank ℝ Vel = 3 := by simp

/-- The singular power in the unit ball. -/
def pole (k : Vel) : ℝ := (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖ ^ (-1:ℝ)) k

theorem pole_int : Integrable pole := by
  refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr ?_
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by rw [dim_three]; norm_num)
    (by rw [dim_three]; norm_num) (ae_of_all _ fun k => ?_)
    (by fun_prop : Measurable fun k : Vel => ‖k‖ ^ (-1:ℝ)).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]

theorem pole_nn (k : Vel) : 0 ≤ pole k := indicator_nonneg (fun _ _ => by positivity) k

/-- The bound of the mean. -/
def holeConst : ℝ := 2 + Real.exp 36 * ∫ k, pole k

theorem holeConst_nn : 0 ≤ holeConst := by
  have := integral_nonneg (μ := (volume : Measure Vel)) (f := pole) pole_nn
  unfold holeConst; positivity

theorem hole_point {γ δ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hd : 0 < δ) {h k : Vel} (hh : 0 < ‖h‖) (hk : 0 < ‖k‖) :
    (‖h‖/‖k‖) ^ γ * gRel δ (k-h) ≤ 2 * gRel δ (k-h) + Real.exp 36 * (‖h‖^3)⁻¹ * pole (‖h‖⁻¹ • k) := by
  have hq := (rel_bound hd (k-h)).1.le
  have hr : 0 < ‖h‖/‖k‖ := by positivity
  have hp : 0 ≤ Real.exp 36 * (‖h‖^3)⁻¹ * pole (‖h‖⁻¹ • k) := mul_nonneg (by positivity) (pole_nn _)
  rcases le_or_gt (‖h‖/2) ‖k‖ with hc | hc
  · have h₁ : (‖h‖/‖k‖) ^ γ ≤ 2 := by
      have h₂ : ‖h‖/‖k‖ ≤ 2 := by rw [div_le_iff₀ hk]; linarith
      calc (‖h‖/‖k‖) ^ γ ≤ (2:ℝ) ^ γ := Real.rpow_le_rpow hr.le h₂ h0
        _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 := Real.rpow_one 2
    linarith [mul_le_mul_of_nonneg_right h₁ hq]
  · have hn : ‖‖h‖⁻¹ • k‖ = ‖k‖/‖h‖ := by rw [norm_smul,norm_inv,norm_norm]; ring
    have hin : ‖h‖⁻¹ • k ∈ Metric.ball (0:Vel) 1 := by
      rw [mem_ball_zero_iff,hn,div_lt_one hh]; linarith
    have e : pole (‖h‖⁻¹ • k) = ‖h‖/‖k‖ := by
      unfold pole
      rw [indicator_of_mem hin,hn,Real.rpow_neg_one,inv_div]
    have h₁ : (‖h‖/‖k‖) ^ γ ≤ ‖h‖/‖k‖ := by
      calc (‖h‖/‖k‖) ^ γ ≤ (‖h‖/‖k‖) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hk]; linarith) h1
        _ = _ := Real.rpow_one _
    let s := ‖h‖/δ
    have hs : 0 < s := by positivity
    have h₂ : gRel δ (k-h) ≤ Real.exp 36 * (‖h‖^3)⁻¹ := by
      have a₁ : ‖h‖/2 ≤ ‖k-h‖ := by
        have := norm_sub_norm_le h k
        rw [norm_sub_rev] at this
        linarith
      have a₂ : -‖k-h‖^2/(4*δ^2) ≤ -(s^2/16) := by
        have : (‖h‖/2)^2 ≤ ‖k-h‖^2 := pow_le_pow_left₀ (by positivity) a₁ 2
        have a₃ : s^2/16 = (‖h‖/2)^2/(4*δ^2) := by simp only [s]; field_simp; norm_num
        rw [a₃,neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right this (by positivity))
      have a₄ : (4*Real.pi*δ^2) ^ (-3/2:ℝ) ≤ (δ^3)⁻¹ := by
        have a₅ : (δ^2) ^ (-3/2:ℝ) = (δ^3)⁻¹ := by
          rw [← Real.rpow_natCast δ 2,← Real.rpow_mul hd.le,← Real.rpow_natCast δ 3,← Real.rpow_neg hd.le]
          norm_num
        rw [← a₅]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_gt_three,sq_nonneg δ]) (by norm_num)
      have a₆ : s^3 * Real.exp (-(s^2/16)) ≤ Real.exp 36 := by
        have b₁ : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
        calc s^3 * Real.exp (-(s^2/16)) ≤ (Real.exp s)^3 * Real.exp (-(s^2/16)) := by gcongr
          _ = Real.exp (3*s + -(s^2/16)) := by rw [← Real.exp_nat_mul,← Real.exp_add]; norm_num
          _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s-24)])
      calc gRel δ (k-h) ≤ (δ^3)⁻¹ * Real.exp (-(s^2/16)) := by
            unfold gRel
            exact mul_le_mul a₄ (Real.exp_le_exp.mpr a₂) (Real.exp_pos _).le (by positivity)
        _ = (s^3 * Real.exp (-(s^2/16))) * (‖h‖^3)⁻¹ := by simp only [s]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right a₆ (by positivity)
    rw [e]
    calc (‖h‖/‖k‖) ^ γ * gRel δ (k-h) ≤ ‖h‖/‖k‖ * (Real.exp 36 * (‖h‖^3)⁻¹) := mul_le_mul h₁ h₂ hq hr.le
      _ = Real.exp 36 * (‖h‖^3)⁻¹ * (‖h‖/‖k‖) := mul_comm _ _
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem hole_mean {γ δ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hd : 0 < δ) {h : Vel} (hh : 0 < ‖h‖) :
    (∫⁻ k : Vel, ENNReal.ofReal ((‖h‖/‖k‖) ^ γ * gRel δ (k-h))) ≤ ENNReal.ofReal holeConst := by
  have hi : Integrable (fun k : Vel => gRel δ (k-h)) := (relative_real_unit hd).1.comp_sub_right h
  have hv : (∫ k : Vel, gRel δ (k-h)) = 1 := by rw [integral_sub_right_eq_self]; exact (relative_real_unit hd).2
  have hp : Integrable (fun k : Vel => pole (‖h‖⁻¹ • k)) := pole_int.comp_smul (inv_ne_zero hh.ne')
  have hpv : (∫ k : Vel, pole (‖h‖⁻¹ • k)) = ‖h‖^3 * ∫ k, pole k := by
    rw [Measure.integral_comp_smul,dim_three,smul_eq_mul]
    congr 1
    rw [inv_pow,inv_inv,abs_of_pos (by positivity)]
  let E := Real.exp 36 * (‖h‖^3)⁻¹
  have hs : Integrable (fun k : Vel => 2 * gRel δ (k-h) + E * pole (‖h‖⁻¹ • k)) := (hi.const_mul 2).add (hp.const_mul E)
  calc _ ≤ ∫⁻ k : Vel, ENNReal.ofReal (2 * gRel δ (k-h) + E * pole (‖h‖⁻¹ • k)) := by
        refine lintegral_mono_ae ?_
        have hz : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff,measure_singleton]
        filter_upwards [hz] with k hk
        exact ENNReal.ofReal_le_ofReal (hole_point h0 h1 hd hh (norm_pos_iff.mpr hk))
    _ = ENNReal.ofReal (∫ k : Vel, (2 * gRel δ (k-h) + E * pole (‖h‖⁻¹ • k))) :=
        (ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun k => add_nonneg
          (mul_nonneg (by norm_num) (rel_bound hd _).1.le) (mul_nonneg (by simp only [E]; positivity) (pole_nn _)))).symm
    _ = _ := by
        rw [integral_add (hi.const_mul 2) (hp.const_mul E),integral_const_mul,integral_const_mul,hv,hpv]
        congr 1
        simp only [E,holeConst]
        field_simp

end Kinetic.NoCut.Turn
end
