module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauCutTest
public import Kinetic.ArcWeight
public import Kinetic.AngularSecond

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

def coreBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
def nearAxis (z : Pair) := coreBump (‖z.2‖^2)
def outerRateL (γ : ℝ) (z : Pair) := (1 - nearAxis z) * ‖z.2‖ ^ γ

theorem nearAxis_smooth : ContDiff ℝ ∞ nearAxis :=
  coreBump.contDiff.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)

theorem nearAxis_mem (z : Pair) : nearAxis z ∈ Icc (0:ℝ) 1 :=
  ⟨coreBump.nonneg,coreBump.le_one⟩

theorem nearAxis_one {z : Pair} (hz : ‖z.2‖ ≤ 1) : nearAxis z = 1 := by
  apply coreBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) hz

theorem nearAxis_bound (z : Pair) : nearAxis z * ‖z.2‖^2 ≤ 2 * arcWeight z := by
  have ht := le_mul_of_one_le_right (show 0 ≤ ‖z.2‖ * min ‖z.2‖ 1 by positivity) (arcLog_one z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  by_cases he : nearAxis z = 0
  · rw [he,zero_mul]
    positivity
  have hn : ‖z.2‖^2 ∈ Function.support coreBump := he
  rw [coreBump.support_eq, mem_ball_zero_iff, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hn
  have hh : ‖z.2‖^2 < 2 := hn
  refine le_trans (mul_le_of_le_one_left (sq_nonneg _) (nearAxis_mem z).2) ?_
  rcases le_total ‖z.2‖ 1 with h|h
  · rw [min_eq_left h,← sq]; linarith [sq_nonneg ‖z.2‖]
  · rw [min_eq_right h,mul_one]; linarith

theorem outerRateL_smooth (γ : ℝ) : ContDiff ℝ ∞ (outerRateL γ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z.2 = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have hh : ‖z.2‖ < 1 := by simp [h]
    filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hh)] with x hx
    simp [outerRateL,nearAxis_one (z := x) (le_of_lt hx)]
  exact (contDiffAt_const.sub nearAxis_smooth.contDiffAt).mul
    ((contDiffAt_snd.norm ℝ h).rpow_const_of_ne (norm_ne_zero_iff.mpr h))

theorem outerRateL_mem {γ : ℝ} (hγ : γ ≤ 0) (z : Pair) : outerRateL γ z ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (sub_nonneg.mpr (nearAxis_mem z).2) (Real.rpow_nonneg (norm_nonneg _) _),?_⟩
  rcases le_total ‖z.2‖ 1 with h|h
  · simp [outerRateL,nearAxis_one h]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) γ)
    (sub_le_self _ (nearAxis_mem z).1)).trans (Real.rpow_le_one_of_one_le_of_nonpos h hγ)

theorem outerRateL_angular (γ : ℝ) (z : Pair) (i : Fin 3) :
    rotationD (outerRateL γ) z i = 0 := by
  obtain ⟨R,hR,hr,_⟩ := tangent_rotations i
  have h := rotation_derivative ((outerRateL_smooth γ).differentiable (by simp)) i R hR hr z
  have he : (fun t => outerRateL γ (z.1, R t z.2)) = fun _ : ℝ => outerRateL γ z := by
    funext t
    simp only [outerRateL,nearAxis,LinearIsometryEquiv.norm_map]
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

end Kinetic
end
