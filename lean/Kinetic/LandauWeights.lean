module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauKernel
public import Kinetic.RadialDefect
public import Kinetic.SmallKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def residualWeight (δ : ℝ) (c k : Vel) (z : Pair) :=
  reflectedWeight δ c k z - gRel δ k * damping δ c z

theorem radial_square_gain {δ : ℝ} (hd : 0 < δ) (k h : Vel) (hk : ‖k‖ ≤ δ) :
    radialFactor δ h * (Real.cosh (crossArg δ k h) - 1)^2 ≤
      (‖k‖/δ)^4 * momentWeight (‖h‖/δ) := by
  have hg := small_cosh_gain hd k h hk
  have hh : (Real.cosh (crossArg δ k h) - 1)^2 ≤
      ((‖k‖/δ)^2 * (‖h‖/δ)^2 * Real.exp (‖h‖/(2*δ)))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg.trans (div_le_self (by positivity) (by norm_num))) 2
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ radialFactor δ h from (Real.exp_pos _).le)).trans_eq ?_
  have he : radialFactor δ h * (Real.exp (‖h‖/(2*δ)))^2 =
      Real.exp (-(‖h‖/δ)^2/4+‖h‖/δ) := by
    unfold radialFactor
    rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold momentWeight
  rw [← he]
  ring

theorem residual_weight_control {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    (c k : Vel) (hk : 0 < ‖k‖) (hi : ‖k‖ ≤ δ) (z : Pair) (hz : 0 < ‖z.2‖) :
    radialPower a k * (residualWeight δ c k z)^2 ≤
      (gRel δ k * damping δ c z) * ((gCenter δ (c-z.1) * gRel δ k) *
        ((1^2 * Real.exp 81) * radialPower a z.2)) := by
  have hr := radial_square_gain hd k z.2 hi
  have hg := inner_singular_bound (radialPower_weight a) ha hu hd hk hz hi
  have hw := (radialPower_weight a).pos hk
  rw [mul_assoc] at hg
  have ht := (mul_le_mul_of_nonneg_left hr hw.le).trans hg
  have h₀ : 0 ≤ (gCenter δ (c-z.1) * gRel δ k)^2 * radialFactor δ z.2 :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  unfold residualWeight
  rw [reflectedWeight_cosh hd]
  unfold damping
  convert mul_le_mul_of_nonneg_left ht h₀ using 1 <;> ring

theorem outer_weight_control {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    (c k : Vel) (ho : δ ≤ ‖k‖) (z : Pair) (hz : 0 < ‖z.2‖) :
    radialPower a k * (smoothWeight δ c k z)^2 ≤
      smoothWeight δ c k z * ((gCenter δ (c-z.1) * gRel (2*δ) (k-z.2)) *
        ((8 * 1^2 * Real.exp 24) * radialPower a z.2)) := by
  have h := outer_singular_bound (radialPower_weight a) ha hu hd hz ho
  have he := mul_le_mul_of_nonneg_left h
    (mul_nonneg (smoothWeight_pos hd c k z).le (center_bound hd (c-z.1)).1.le)
  unfold smoothWeight at *
  convert he using 1 <;> ring

theorem energy_kernel_gaussian {a δ s C H : ℝ} {c k : Vel} {y : Pair → Vel}
    (hd : 0 < δ) (hs : 0 < s) (hy : Measurable y) (hk : 0 < ‖k‖) (hC : 0 ≤ C)
    {F G m L : Pair → ℝ} (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hg : Measurable G)
    (hf : scalarAction (-a) F G < ⊤)
    (hL : Measurable L) (hm₀ : ∀ z, 0 ≤ m z) (hmi : Integrable (fun z => m z * F z))
    (hH : 0 < H) (hmH : (∫ z, m z * F z) ≤ H)
    (hb : ∀ z : Pair, 0 < ‖z.2‖ → radialPower a k * (L z)^2 ≤ m z *
      ((gCenter δ (c-z.1) * gRel s (k-y z)) * (C * radialPower a z.2))) :
    Integrable (fun z => L z * G z) ∧
    ENNReal.ofReal (radialPower a k) * quadratic (∫ z, L z * G z) H ≤
      ∫⁻ z, gaussianKernel δ s y (c,k) z * (ENNReal.ofReal C * scalarEnergy a F G z) := by
  let P (z : Pair) := gCenter δ (c-z.1) * gRel s (k-y z)
  have hP : Measurable P := by unfold P gCenter gRel; fun_prop
  have hP₀ z : 0 ≤ P z := mul_nonneg (center_bound hd _).1.le (rel_bound hs _).1.le
  have hPb z : P z ≤ (Real.pi*δ^2)^(-3/2:ℝ) * (4*Real.pi*s^2)^(-3/2:ℝ) :=
    mul_le_mul (center_bound hd _).2 (rel_bound hs _).2 (rel_bound hs _).1.le (by positivity)
  obtain ⟨hi,he⟩ := energy_kernel_transfer ((radialPower_weight a).pos hk) hH hC hm hp hg hf
    hP hP₀ hPb hL hm₀ hmi hmH hb
  refine ⟨hi,he.trans_eq (lintegral_congr fun z => ?_)⟩
  unfold P
  rw [ENNReal.ofReal_mul (center_bound hd (c-z.1)).1.le]
  rfl

end Kinetic
end
