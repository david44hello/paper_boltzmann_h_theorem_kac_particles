module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem ac_of_contDiff {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 1 f) : AbsolutelyContinuousOnInterval f a b := by
  have h : ContDiffOn ℝ 1 f (uIcc a b) := hf.contDiffOn
  apply h.absolutelyContinuousOnInterval <;> norm_num

/-- Exponential relaxation of an absolutely continuous entropy controlled by production. -/
theorem damped_entropy {T c a K : ℝ} {y : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : 0 < c) (ha : 2*c ≤ a) (hK : 0 ≤ K)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hy0 : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hdy : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      deriv y t ≤ K * Real.exp (-(2*c)*t) - a * y t) :
    y T ≤ (y 0 + K/c) * Real.exp (-c*T) := by
  let z : ℝ → ℝ := fun t =>
    Real.exp (c*t) * y t + K/c * Real.exp (-c*t)
  have he : AbsolutelyContinuousOnInterval
      (fun t : ℝ => Real.exp (c*t)) 0 T := by
    apply ac_of_contDiff
    fun_prop
  have hk : AbsolutelyContinuousOnInterval
      (fun t : ℝ => K/c * Real.exp (-c*t)) 0 T := by
    apply ac_of_contDiff
    fun_prop
  have hz : AbsolutelyContinuousOnInterval z 0 T :=
    (he.mul hy).add hk
  have hyd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      DifferentiableAt ℝ y t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    simpa only [uIcc_of_le hT] using hy.ae_differentiableAt
  have hca : c ≤ a := by linarith
  have hdz : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv z t ≤ 0 := by
    filter_upwards [hyd, hdy, ae_restrict_mem measurableSet_Icc]
      with t hdiff hineq ht
    have hd₁ : HasDerivAt (fun s : ℝ => Real.exp (c*s))
        (Real.exp (c*t) * c) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).exp
    have hd₂ : HasDerivAt (fun s : ℝ => Real.exp (-c*s))
        (Real.exp (-c*t) * (-c)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-c)).exp
    have hd : HasDerivAt z
        (Real.exp (c*t) * c * y t + Real.exp (c*t) * deriv y t +
          K/c * (Real.exp (-c*t) * (-c))) t :=
      (hd₁.mul hdiff.hasDerivAt).add (hd₂.const_mul (K/c))
    have hexp : Real.exp (c*t) * Real.exp (-(2*c)*t) =
        Real.exp (-c*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcancel : K/c * (Real.exp (-c*t) * (-c)) =
        -(K * Real.exp (-c*t)) := by
      calc
        _ = -((K/c * c) * Real.exp (-c*t)) := by ring
        _ = _ := by rw [div_mul_cancel₀ K hc.ne']
    have hle : deriv y t ≤ K * Real.exp (-(2*c)*t) - c * y t :=
      hineq.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right hca (hy0 t ht)) _)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (c*t)).le
    rw [hd.deriv, hcancel, ← hexp]
    linarith only [hmul]
  have hint : (∫ t in (0 : ℝ)..T, deriv z t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    apply integral_nonpos_of_ae
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdz
  have hftc : (∫ t in (0 : ℝ)..T, deriv z t) = z T - z 0 := by
    apply hz.integral_deriv_eq_sub <;> exact hT
  rw [hftc] at hint
  have hbound : Real.exp (c*T) * y T ≤ y 0 + K/c := by
    calc
      _ ≤ z T := le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hK hc.le) (Real.exp_pos _).le)
      _ ≤ z 0 := sub_nonpos.mp hint
      _ = _ := by simp [z]
  have hinv : Real.exp (c*T) * Real.exp (-c*T) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  calc
    y T = (Real.exp (c*T) * Real.exp (-c*T)) * y T := by
      rw [hinv, one_mul]
    _ = Real.exp (c*T) * y T * Real.exp (-c*T) := by ring
    _ ≤ (y 0 + K/c) * Real.exp (-c*T) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

end Kinetic
end
