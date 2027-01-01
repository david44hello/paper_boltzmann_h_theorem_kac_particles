module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurn

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed.Turn
open NoCut.Turn (bump weight_low weight_high norm_split gain_square dim_three diss_add outer_int inner_int outer_meas inner_meas outer_nn
  inner_nn outer_even inner_even outer_turn inner_turn innerPart smooth_parts nearCost nearCost_nn near_transfer farKernel farKernel_meas
  small_weight near_square)

/-! The estimates for one rotation for all exponents from 0 up to 3. -/

variable {γ B δ : ℝ} {w : Vel → ℝ}

theorem near_weight (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {k h : Vel} (hk : 0 < ‖k‖)
    (hh : 0 < ‖h‖) (hi : ‖h‖ ≤ δ) :
    w k * gRel δ k * gain δ k ^ 2 * ‖h‖^4 ≤ gRel (2*δ) k * ((8 * B^2 * Real.exp 110) * w h) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hg := (rel_bound hd k).1.le
  have hg' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  have hs : 0 < ‖k‖/δ := by positivity
  have h₁ : ‖h‖^4 ≤ δ^4 * (‖h‖/δ) ^ γ := by
    have h₂ : (‖h‖/δ)^(4:ℕ) ≤ (‖h‖/δ) ^ γ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).mpr hi) (by push_cast; linarith)
    calc ‖h‖^4 = δ^4 * (‖h‖/δ)^4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₃ : w k ≤ B * (δ ^ γ * (‖k‖/δ) ^ γ) := by rw [← norm_split hd]; exact weight_high hw hk
  have h₄ : (‖k‖/δ) ^ γ * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2)) ≤ Real.exp 110 := by
    rw [← mul_assoc,← Real.rpow_natCast (‖k‖/δ) 4,← Real.rpow_add hs]
    exact bump (by push_cast; linarith) (by push_cast; linarith) hs
  have h₅ : δ ^ γ * (‖h‖/δ) ^ γ ≤ B * w h := by rw [← norm_split hd]; exact weight_low hw hh
  have h₆ : 0 ≤ (‖h‖/δ) ^ γ := by positivity
  calc w k * gRel δ k * gain δ k ^ 2 * ‖h‖^4
      ≤ w k * gRel δ k * gain δ k ^ 2 * (δ^4 * (‖h‖/δ) ^ γ) :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg (hw.pos hk).le hg) (sq_nonneg _))
    _ = w k * (gRel δ k * gain δ k ^ 2 * δ^4) * (‖h‖/δ) ^ γ := by ring
    _ ≤ (B * (δ ^ γ * (‖k‖/δ) ^ γ)) * (gRel δ k * gain δ k ^ 2 * δ^4) * (‖h‖/δ) ^ γ := by gcongr
    _ = 8 * gRel (2*δ) k * B * ((‖k‖/δ) ^ γ * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2))) *
        (δ ^ γ * (‖h‖/δ) ^ γ) := by rw [gain_square hd]; ring
    _ ≤ 8 * gRel (2*δ) k * B * Real.exp 110 * (B * w h) := by gcongr
    _ = _ := by ring

theorem near_weight_action (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {k : Vel} (hk : 0 < ‖k‖) :
    gRel δ k * gain δ k ^ 2 * (δ^4 * δ ^ γ) ≤ gRel (2*δ) k * (8 * B * Real.exp 110) * w k := by
  have hg' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  have hs : 0 < ‖k‖/δ := by positivity
  have h₄ : (‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2) ≤ (‖k‖/δ) ^ γ * Real.exp 110 := by
    have : (‖k‖/δ)^(4:ℕ) = (‖k‖/δ) ^ γ * (‖k‖/δ) ^ (4-γ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hs]; congr 1; push_cast; ring
    rw [this,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bump (by linarith) (by linarith) hs) (by positivity)
  calc _ = (gRel δ k * gain δ k ^ 2 * δ^4) * δ ^ γ := by ring
    _ = 8 * gRel (2*δ) k * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2)) * δ ^ γ := by rw [gain_square hd]
    _ ≤ 8 * gRel (2*δ) k * ((‖k‖/δ) ^ γ * Real.exp 110) * δ ^ γ := by gcongr
    _ = 8 * gRel (2*δ) k * Real.exp 110 * (δ ^ γ * (‖k‖/δ) ^ γ) := by ring
    _ ≤ 8 * gRel (2*δ) k * Real.exp 110 * (B * w k) := by rw [← norm_split hd]; gcongr; exact weight_low hw hk
    _ = _ := by ring

theorem far_weight (h0 : 0 ≤ γ) (h1 : γ < 3) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {k h : Vel} (hk : 0 < ‖k‖)
    (hh : δ ≤ ‖h‖) : w k * gRel δ (k-h) ≤ gRel (2*δ) (k-h) * ((8 * B^2 * Real.exp 110) * w h) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hh0 := hd.trans_le hh
  have hg' := (rel_bound (δ := 2*δ) (by positivity) (k-h)).1.le
  let s := ‖k-h‖/δ
  have hs : 0 ≤ s := by positivity
  have h₁ : ‖k‖ ^ γ ≤ ‖h‖ ^ γ * Real.exp (3*s) := by
    have h₂ : ‖k‖ ≤ ‖h‖ * Real.exp s := by
      have h₃ : ‖k‖ ≤ ‖h‖ + ‖k-h‖ := by simpa using norm_add_le h (k-h)
      have h₄ : ‖k-h‖ ≤ ‖h‖ * s := by
        calc ‖k-h‖ = δ * s := by simp only [s]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hh hs
      have h₅ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hh0.le
      linarith
    calc ‖k‖ ^ γ ≤ (‖h‖ * Real.exp s) ^ γ := Real.rpow_le_rpow (norm_nonneg _) h₂ h0
      _ = ‖h‖ ^ γ * (Real.exp s) ^ γ := Real.mul_rpow hh0.le (Real.exp_pos _).le
      _ ≤ ‖h‖ ^ γ * (Real.exp s) ^ (3:ℝ) := by
        gcongr
        exact Real.one_le_exp hs
      _ = _ := by rw [← Real.exp_mul,mul_comm s]
  have h₆ : Real.exp (3*s) * Real.exp (-(3:ℝ)/16 * s^2) ≤ Real.exp 110 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s-8)])
  rw [relative_doubling hd (k-h)]
  change w k * (8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h)) ≤ _
  calc _ ≤ (B * (‖h‖ ^ γ * Real.exp (3*s))) * (8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h)) := by
        gcongr
        exact (weight_high hw hk).trans (mul_le_mul_of_nonneg_left h₁ hB)
    _ = 8 * gRel (2*δ) (k-h) * B * (Real.exp (3*s) * Real.exp (-(3:ℝ)/16 * s^2)) * ‖h‖ ^ γ := by ring
    _ ≤ 8 * gRel (2*δ) (k-h) * B * Real.exp 110 * (B * w h) := by gcongr; exact weight_low hw hh0
    _ = _ := by ring

/-- The singular power in the unit ball. -/
def pole (γ : ℝ) (k : Vel) : ℝ := (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖ ^ (-γ)) k

theorem pole_int (h1 : γ < 3) : Integrable (pole γ) := by
  refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr ?_
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := γ) (by rw [dim_three]; norm_num)
    (by rw [dim_three]; exact_mod_cast h1) (ae_of_all _ fun k => ?_)
    (by fun_prop : Measurable fun k : Vel => ‖k‖ ^ (-γ)).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]

theorem pole_nn (k : Vel) : 0 ≤ pole γ k := indicator_nonneg (fun _ _ => by positivity) k

/-- The bound of the mean. -/
def holeConst (γ : ℝ) : ℝ := 8 + Real.exp 36 * ∫ k, pole γ k

theorem holeConst_nn : 0 ≤ holeConst γ := by
  have := integral_nonneg (μ := (volume : Measure Vel)) (f := pole γ) pole_nn
  unfold holeConst; positivity

theorem hole_point {γ δ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 3) (hd : 0 < δ) {h k : Vel} (hh : 0 < ‖h‖) (hk : 0 < ‖k‖) :
    (‖h‖/‖k‖) ^ γ * gRel δ (k-h) ≤ 8 * gRel δ (k-h) + Real.exp 36 * (‖h‖^3)⁻¹ * pole γ (‖h‖⁻¹ • k) := by
  have hq := (rel_bound hd (k-h)).1.le
  have hr : 0 < ‖h‖/‖k‖ := by positivity
  have hp : 0 ≤ Real.exp 36 * (‖h‖^3)⁻¹ * pole γ (‖h‖⁻¹ • k) := mul_nonneg (by positivity) (pole_nn _)
  rcases le_or_gt (‖h‖/2) ‖k‖ with hc | hc
  · have h₁ : (‖h‖/‖k‖) ^ γ ≤ 8 := by
      have h₂ : ‖h‖/‖k‖ ≤ 2 := by rw [div_le_iff₀ hk]; linarith
      calc (‖h‖/‖k‖) ^ γ ≤ (2:ℝ) ^ γ := Real.rpow_le_rpow hr.le h₂ h0
        _ ≤ (2:ℝ) ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
        _ = 8 := by norm_num
    linarith [mul_le_mul_of_nonneg_right h₁ hq]
  · have hn : ‖‖h‖⁻¹ • k‖ = ‖k‖/‖h‖ := by rw [norm_smul,norm_inv,norm_norm]; ring
    have hin : ‖h‖⁻¹ • k ∈ Metric.ball (0:Vel) 1 := by
      rw [mem_ball_zero_iff,hn,div_lt_one hh]; linarith
    have e : pole γ (‖h‖⁻¹ • k) = (‖h‖/‖k‖) ^ γ := by
      unfold pole
      rw [indicator_of_mem hin,hn,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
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
    calc (‖h‖/‖k‖) ^ γ * gRel δ (k-h) ≤ (‖h‖/‖k‖) ^ γ * (Real.exp 36 * (‖h‖^3)⁻¹) :=
          mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hr.le _)
      _ = Real.exp 36 * (‖h‖^3)⁻¹ * (‖h‖/‖k‖) ^ γ := mul_comm _ _
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem hole_mean {γ δ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 3) (hd : 0 < δ) {h : Vel} (hh : 0 < ‖h‖) :
    (∫⁻ k : Vel, ENNReal.ofReal ((‖h‖/‖k‖) ^ γ * gRel δ (k-h))) ≤ ENNReal.ofReal (holeConst γ) := by
  have hi : Integrable (fun k : Vel => gRel δ (k-h)) := (relative_real_unit hd).1.comp_sub_right h
  have hv : (∫ k : Vel, gRel δ (k-h)) = 1 := by rw [integral_sub_right_eq_self]; exact (relative_real_unit hd).2
  have hp : Integrable (fun k : Vel => pole γ (‖h‖⁻¹ • k)) := (pole_int h1).comp_smul (inv_ne_zero hh.ne')
  have hpv : (∫ k : Vel, pole γ (‖h‖⁻¹ • k)) = ‖h‖^3 * ∫ k, pole γ k := by
    rw [Measure.integral_comp_smul,dim_three,smul_eq_mul]
    congr 1
    rw [inv_pow,inv_inv,abs_of_pos (by positivity)]
  let E := Real.exp 36 * (‖h‖^3)⁻¹
  have hs : Integrable (fun k : Vel => 8 * gRel δ (k-h) + E * pole γ (‖h‖⁻¹ • k)) := (hi.const_mul 8).add (hp.const_mul E)
  calc _ ≤ ∫⁻ k : Vel, ENNReal.ofReal (8 * gRel δ (k-h) + E * pole γ (‖h‖⁻¹ • k)) := by
        refine lintegral_mono_ae ?_
        have hz : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff,measure_singleton]
        filter_upwards [hz] with k hk
        exact ENNReal.ofReal_le_ofReal (hole_point h0 h1 hd hh (norm_pos_iff.mpr hk))
    _ = ENNReal.ofReal (∫ k : Vel, (8 * gRel δ (k-h) + E * pole γ (‖h‖⁻¹ • k))) :=
        (ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun k => add_nonneg
          (mul_nonneg (by norm_num) (rel_bound hd _).1.le) (mul_nonneg (by simp only [E]; positivity) (pole_nn _)))).symm
    _ = _ := by
        rw [integral_add (hi.const_mul 8) (hp.const_mul E),integral_const_mul,integral_const_mul,hv,hpv]
        congr 1
        simp only [E,holeConst]
        field_simp

/-- The Gaussian absorbs the growth of the weight. -/
theorem rel_absorb (h0 : 0 ≤ γ) (h1 : γ < 3) (hd : 0 < δ) (k : Vel) : ∃ M, 0 ≤ M ∧ ∀ h, gRel δ (k-h) * ‖h‖ ^ γ ≤ M := by
  let c := 8 * (4 * Real.pi * (2*δ)^2) ^ (-3/2:ℝ)
  have hc : 0 ≤ c := by positivity
  refine ⟨c * ((‖k‖+δ) ^ γ * Real.exp 110),by positivity,fun h => ?_⟩
  let s := ‖k-h‖/δ
  have hs : 0 ≤ s := by positivity
  have hq := rel_bound (δ := 2*δ) (by positivity) (k-h)
  have h₁ : ‖h‖ ^ γ ≤ (‖k‖+δ) ^ γ * Real.exp (3*s) := by
    have h₂ : ‖h‖ ≤ (‖k‖+δ) * Real.exp s := by
      have h₃ : δ * s = ‖k-h‖ := by simp only [s]; field_simp
      have h₄ : ‖h‖ ≤ ‖k‖ + δ * s := by rw [h₃]; simpa using norm_sub_le k (k-h)
      have h₅ := Real.add_one_le_exp s
      have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ ‖k‖+δ)
      nlinarith [mul_nonneg (norm_nonneg k) hs]
    calc ‖h‖ ^ γ ≤ ((‖k‖+δ) * Real.exp s) ^ γ := Real.rpow_le_rpow (norm_nonneg _) h₂ h0
      _ = (‖k‖+δ) ^ γ * (Real.exp s) ^ γ := Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ ≤ (‖k‖+δ) ^ γ * (Real.exp s) ^ (3:ℝ) := by
        gcongr
        exact Real.one_le_exp hs
      _ = _ := by rw [← Real.exp_mul,mul_comm s]
  have h₆ : Real.exp (3*s) * Real.exp (-(3:ℝ)/16 * s^2) ≤ Real.exp 110 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s-8)])
  rw [relative_doubling hd (k-h)]
  change 8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h) * ‖h‖ ^ γ ≤ _
  calc _ ≤ 8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h) * ((‖k‖+δ) ^ γ * Real.exp (3*s)) :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by positivity) hq.1.le)
    _ = 8 * gRel (2*δ) (k-h) * ((‖k‖+δ) ^ γ * (Real.exp (3*s) * Real.exp (-(3:ℝ)/16 * s^2))) := by ring
    _ ≤ 8 * (4 * Real.pi * (2*δ)^2) ^ (-3/2:ℝ) * ((‖k‖+δ) ^ γ * Real.exp 110) := by gcongr; exact hq.2

end Kinetic.Printed.Turn
end
