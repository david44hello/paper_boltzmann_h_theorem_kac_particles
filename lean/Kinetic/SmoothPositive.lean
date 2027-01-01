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

theorem smooth_positive {δ : ℝ} (hd : 0 < δ) {f : Density} (hf : Integrable f)
    (hp : ∀ v, 0 ≤ f v) (hn : ¬ (f =ᵐ[volume] 0)) (v : Vel) :
    0 < smooth δ f v ∧ smooth δ f v ≤ (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) * mass f := by
  let C : ℝ := (2 * Real.pi * δ^2) ^ (-3/2 : ℝ)
  let g : Density := fun w => gVel δ (v - w)
  let F : Density := fun w => g w * f w
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hgpos (w : Vel) : 0 < g w := by
    dsimp [g, gVel]
    positivity
  have hgle (w : Vel) : g w ≤ C := by
    change C * Real.exp (-‖v - w‖^2 / (2 * δ^2)) ≤ C
    apply mul_le_of_le_one_right hC.le
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)
  have hgcont : Continuous g := by
    dsimp [g, gVel]
    fun_prop (disch := positivity)
  have hnonneg (w : Vel) : 0 ≤ F w :=
    mul_nonneg (hgpos w).le (hp w)
  have hle (w : Vel) : F w ≤ C * f w :=
    mul_le_mul_of_nonneg_right (hgle w) (hp w)
  have hmaj : Integrable (fun w => C * f w) := hf.const_mul C
  have hF : Integrable F := by
    apply hmaj.mono'
    · exact hgcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg w)]
      exact hle w
  change 0 < (∫ w, F w) ∧ (∫ w, F w) ≤ C * mass f
  constructor
  · refine lt_of_le_of_ne (integral_nonneg hnonneg) ?_
    intro heq
    have hzero : F =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall hnonneg) hF).mp heq.symm
    apply hn
    filter_upwards [hzero] with w hw
    change g w * f w = 0 at hw
    exact (mul_eq_zero.mp hw).resolve_left (hgpos w).ne'
  · calc
      (∫ w, F w) ≤ ∫ w, C * f w := integral_mono hF hmaj hle
      _ = C * mass f := by
        unfold mass
        rw [integral_const_mul]

end Kinetic
end
