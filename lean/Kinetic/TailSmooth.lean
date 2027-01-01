module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailScalar
public import Kinetic.MildTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

/-- The energy without the energy at large velocities. This function is bounded. -/
def lowEnergy (v : Vel) : ℝ := ‖v‖^2 - lev (‖v‖^2)

theorem low_bounds (v : Vel) : 0 ≤ lowEnergy v ∧ lowEnergy v ≤ 3 := by
  have hx := sq_nonneg ‖v‖
  set x := ‖v‖^2
  have e : lowEnergy v = (3*x^3+3*x^2+x)/(1+x)^3 := by
    change x - lev x = _
    unfold lev
    field_simp
    ring
  rw [e]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg hx 2]

theorem low_smooth : ContDiff ℝ ∞ lowEnergy := by
  have h : ContDiff ℝ ∞ fun v : Vel => ‖v‖^2 := contDiff_norm_sq ℝ
  unfold lowEnergy lev
  exact h.sub ((h.pow 4).div ((contDiff_const.add h).pow 3) fun v => by positivity)

/-- The gradient of the test function as a vector. -/
def lowGradient (v : Vel) : Vel := (2 * (1 - slope (‖v‖^2))) • v

theorem low_fderiv (v : Vel) : fderiv ℝ lowEnergy v = innerSL ℝ (lowGradient v) := by
  have h : HasFDerivAt (fun v : Vel => ‖v‖^2) (2 • innerSL ℝ v) v := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have h₁ := (lev_deriv (sq_nonneg ‖v‖)).comp_hasFDerivAt v h
  have h₂ := (h.sub h₁).fderiv
  change fderiv ℝ lowEnergy v = _ at h₂
  rw [h₂]
  ext x
  simp [lowGradient]
  ring

theorem slope_one {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - slope x ∧ 1 - slope x ≤ 1 ∧
    (1 - slope x) * (1+x) ≤ 6 := by
  have e : 1 - slope x = (6*x^2+4*x+1)/(1+x)^4 := by
    unfold slope
    field_simp
    ring
  refine ⟨by rw [e]; positivity,by linarith [slope_nn hx],?_⟩
  rw [e,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₁ : (1+x)^3 ≤ (1+x)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith [pow_nonneg hx 2,pow_nonneg hx 3]

theorem gradient_bound (v : Vel) : ‖lowGradient v‖ ≤ 50 := by
  obtain ⟨h₁,h₂,h₃⟩ := slope_one (sq_nonneg ‖v‖)
  rw [lowGradient,norm_smul,Real.norm_of_nonneg (by positivity)]
  have : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (‖v‖-1)]
  nlinarith [mul_le_mul_of_nonneg_left this h₁]

theorem slope_radial {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : p * (slope (q^2) - slope (p^2)) ≤ 24 * (q-p) := by
  have hq : 0 ≤ q := hp.trans h
  have a₁ := sat_nn (sq_nonneg p)
  have a₂ := sat_mono (sq_nonneg p) (pow_le_pow_left₀ hp h 2)
  have a₃ := sat_le_one (sq_nonneg q)
  have b₁ : slope (q^2) - slope (p^2) ≤ 12 * (sat (q^2) - sat (p^2)) := by
    rw [slope_eq (sq_nonneg q),slope_eq (sq_nonneg p)]
    set a := sat (p^2)
    set b := sat (q^2)
    have hb : 0 ≤ b := a₁.trans a₂
    have c₁ : a^4 ≤ b^4 := pow_le_pow_left₀ a₁ a₂ 4
    have c₂ : b^2+b*a+a^2 ≤ 3 := by nlinarith
    have c₃ : 4*(b^3-a^3) ≤ 12*(b-a) := by
      have := mul_le_mul_of_nonneg_left c₂ (sub_nonneg.mpr a₂)
      nlinarith
    linarith
  have b₂ : p * (sat (q^2) - sat (p^2)) ≤ 2 * (q-p) := by
    have e : p * (sat (q^2) - sat (p^2)) = (q-p) * (p*(p+q)/((1+q^2)*(1+p^2))) := by
      unfold sat
      field_simp
      ring
    rw [e,mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp hq,mul_nonneg (sq_nonneg p) (sq_nonneg q),mul_le_mul_of_nonneg_left h hp]
  have := mul_le_mul_of_nonneg_left b₁ hp
  linarith

theorem gradient_lip (v u : Vel) : ‖lowGradient v - lowGradient u‖ ≤ 50 * ‖v-u‖ := by
  have key : ∀ v u : Vel, ‖u‖ ≤ ‖v‖ → ‖lowGradient v - lowGradient u‖ ≤ 50 * ‖v-u‖ := by
    intro v u h
    obtain ⟨h₁,h₂,_⟩ := slope_one (sq_nonneg ‖v‖)
    have hm := slope_mono (sq_nonneg ‖u‖) (pow_le_pow_left₀ (norm_nonneg u) h 2)
    have hr := slope_radial (norm_nonneg u) h
    have hn := norm_sub_norm_le v u
    have e : lowGradient v - lowGradient u = (2 * (1 - slope (‖v‖^2))) • (v-u) -
        (2 * (slope (‖v‖^2) - slope (‖u‖^2))) • u := by
      unfold lowGradient
      module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm))]
    have := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (v-u))
    nlinarith
  rcases le_total ‖u‖ ‖v‖ with h|h
  · exact key v u h
  · rw [norm_sub_rev,norm_sub_rev v u]
    exact key u v h

theorem low_mild : Mild lowEnergy 50 := by
  refine ⟨low_smooth,by norm_num,fun v => ?_,fun v u => ?_⟩
  · rw [low_fderiv,innerSL_apply_norm]
    exact gradient_bound v
  · rw [low_fderiv,low_fderiv,← map_sub,innerSL_apply_norm]
    exact gradient_lip v u

end Tail

/-- Dilation of a test function to the level R. -/
def dilate (R : ℝ) (φ : Density) (v : Vel) : ℝ := R^2 * φ (R⁻¹ • v)

theorem Mild.dilate {φ : Density} {B R : ℝ} (h : Mild φ B) (hR : 1 ≤ R) : Mild (dilate R φ) (B*R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hd (v : Vel) : fderiv ℝ (Kinetic.dilate R φ) v = R • fderiv ℝ φ (R⁻¹ • v) := by
    have h₁ : HasFDerivAt (fun v : Vel => R⁻¹ • v) (R⁻¹ • ContinuousLinearMap.id ℝ Vel) v :=
      (hasFDerivAt_id v).const_smul R⁻¹
    have h₂ := (((h.smooth.differentiable (by simp) (R⁻¹ • v)).hasFDerivAt.comp v h₁).const_mul (R^2)).fderiv
    change fderiv ℝ (Kinetic.dilate R φ) v = _ at h₂
    rw [h₂]
    ext x
    simp
    field_simp
  refine ⟨contDiff_const.mul (h.smooth.comp (contDiff_const_smul R⁻¹)),
    mul_nonneg h.nn hR0.le,fun v => ?_,fun v u => ?_⟩
  · rw [hd,norm_smul,Real.norm_of_nonneg hR0.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.der _) hR0.le
  · rw [hd,hd,← smul_sub,norm_smul,Real.norm_of_nonneg hR0.le]
    have := h.lip (R⁻¹ • v) (R⁻¹ • u)
    rw [← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg hR0.le] at this
    calc R * ‖fderiv ℝ φ (R⁻¹ • v) - fderiv ℝ φ (R⁻¹ • u)‖ ≤ R * (B * (R⁻¹ * ‖v-u‖)) :=
          mul_le_mul_of_nonneg_left this hR0.le
      _ = B * ‖v-u‖ := by field_simp
      _ ≤ B * R * ‖v-u‖ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h.nn hR) (norm_nonneg _)

end Kinetic
end
