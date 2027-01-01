module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.DissEnvelope
public import Kinetic.SmallPower
public import Kinetic.DampingEnvelope
public import Kinetic.OuterRatio
public import Kinetic.SymmetryKernel
public import Kinetic.RelDoubling
public import Kinetic.ScaleOuter

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma centered_scalar_bound {a s : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hs : 0 < s) :
    s ^ a * (s ^ 4 * Real.exp (s + (-(3 : ℝ)/16 * s^2))) ≤
      Real.exp 110 := by
  have hsexp : s ≤ Real.exp s := by
    linarith [Real.add_one_le_exp s]
  have h4 : s ^ 4 ≤ Real.exp (4 * s) := by
    calc
      s ^ 4 ≤ (Real.exp s) ^ 4 := pow_le_pow_left₀ hs.le hsexp 4
      _ = Real.exp (4 * s) := by
        rw [show (4 : ℝ) * s = s + s + s + s by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
  have hpow : s ^ a ≤ Real.exp (4 * s) := by
    rcases le_total s 1 with h | h
    · calc
        s ^ a ≤ (1 : ℝ) ^ a := Real.rpow_le_rpow hs.le h ha.le
        _ = 1 := Real.one_rpow a
        _ ≤ Real.exp (4 * s) := by
          linarith [Real.add_one_le_exp (4 * s)]
    · calc
        s ^ a ≤ s ^ (↑(4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by simpa using hu)
        _ = s ^ 4 := Real.rpow_natCast s 4
        _ ≤ Real.exp (4 * s) := h4
  rw [← mul_assoc]
  calc
    s ^ a * s ^ 4 * Real.exp (s + (-(3 : ℝ)/16 * s^2))
        ≤ Real.exp (4 * s) * Real.exp (4 * s) *
          Real.exp (s + (-(3 : ℝ)/16 * s^2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hpow h4 (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp (4 * s + 4 * s + (s + (-(3 : ℝ)/16 * s^2))) := by
      rw [Real.exp_add (4 * s + 4 * s) (s + (-(3 : ℝ)/16 * s^2)),
        Real.exp_add (4 * s) (4 * s)]
    _ ≤ Real.exp 110 := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (s - 24)]

private lemma centered_scaled_bound {a δ r : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hr : 0 < r) :
    δ ^ (-a) * ((r/δ)^4 * Real.exp (r/δ + (-(3 : ℝ)/16 * (r/δ)^2))) ≤
      Real.exp 110 * r ^ (-a) := by
  have h := centered_scalar_bound ha hu (div_pos hr hd)
  rw [Real.div_rpow hr.le hd.le] at h
  rw [Real.rpow_neg hd.le, Real.rpow_neg hr.le,
    ← div_eq_mul_inv (Real.exp 110), le_div_iff₀ (Real.rpow_pos_of_pos hr a)]
  calc
    (δ ^ a)⁻¹ * ((r/δ)^4 * Real.exp (r/δ + (-(3 : ℝ)/16 * (r/δ)^2))) *
        r ^ a =
        r ^ a / δ ^ a *
          ((r/δ)^4 * Real.exp (r/δ + (-(3 : ℝ)/16 * (r/δ)^2))) := by
      rw [div_eq_mul_inv (r ^ a)]
      ring
    _ ≤ Real.exp 110 := h

theorem centered_envelope {δ B a : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {k : Vel} (hk : 0 < ‖k‖) :
    gRel δ k * (‖k‖^2 / δ^4 * Real.exp (‖k‖ / (2*δ)))^2 *
      (δ^4 * δ ^ (-a)) ≤ gRel (2*δ) k * (8 * B * Real.exp 110) * w k := by
  have hg : 0 ≤ gRel (2*δ) k := by
    unfold gRel
    positivity
  have hsum : ‖k‖ / (2*δ) + ‖k‖ / (2*δ) = ‖k‖ / δ := by
    field_simp <;> ring
  have hratio : (‖k‖^2 / δ^4)^2 * δ^4 = (‖k‖/δ)^4 := by
    field_simp <;> ring
  have hsquare :
      (‖k‖^2 / δ^4 * Real.exp (‖k‖ / (2*δ)))^2 * δ^4 =
        (‖k‖/δ)^4 * Real.exp (‖k‖/δ) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, hsum,
      mul_right_comm _ (Real.exp _) (δ^4), hratio]
  have hweight :
      δ ^ (-a) * ((‖k‖/δ)^4 *
        Real.exp (‖k‖/δ + (-(3 : ℝ)/16 * (‖k‖/δ)^2))) ≤
        Real.exp 110 * (B * w k) :=
    (centered_scaled_bound ha hu hd hk).trans
      (mul_le_mul_of_nonneg_left (hw.lower k hk) (Real.exp_pos _).le)
  calc
    _ = 8 * gRel (2*δ) k *
        (δ ^ (-a) * ((‖k‖/δ)^4 *
          Real.exp (‖k‖/δ + (-(3 : ℝ)/16 * (‖k‖/δ)^2)))) := by
      rw [relative_doubling hd k,
        Real.exp_add (‖k‖/δ) (-(3 : ℝ)/16 * (‖k‖/δ)^2),
        ← mul_assoc ((‖k‖/δ)^4) (Real.exp (‖k‖/δ)) _, ← hsquare]
      ring
    _ ≤ 8 * gRel (2*δ) k * (Real.exp 110 * (B * w k)) :=
      mul_le_mul_of_nonneg_left hweight (mul_nonneg (by norm_num) hg)
    _ = gRel (2*δ) k * (8 * B * Real.exp 110) * w k := by ring

end Kinetic
end
