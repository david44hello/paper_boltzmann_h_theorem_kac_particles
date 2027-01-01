module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialKernelDiff
public import Kinetic.SmoothBounded

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

theorem gaussian_lipschitz {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vel, |gVel δ x - gVel δ y| ≤ C * ‖x-y‖ := by
  let σ := Real.sqrt (δ^2/2)
  have hs : 0 < σ := by unfold σ; positivity
  have he : gVel δ = gRel σ := by
    ext1 x
    rw [gVel,gRel,show σ^2 = δ^2/2 from Real.sq_sqrt (by positivity),
      show 4 * Real.pi * (δ^2/2) = 2 * Real.pi * δ^2 by ring,
      show 4 * (δ^2/2) = 2 * δ^2 by ring]
  rw [he]
  exact gRel_lipschitz _ hs

theorem smooth_diff {δ : ℝ} (hd : 0 < δ) {f : Density} (hf : Admissible f) :
    Differentiable ℝ (smooth δ f) := by
  obtain ⟨C,hC,hl⟩ := gaussian_lipschitz hd
  have hc : ContDiff ℝ 1 (gVel δ) := by
    have hs : ContDiff ℝ 1 (fun v : Vel => ‖v‖^2) := contDiff_norm_sq ℝ
    exact contDiff_const.mul (hs.neg.div_const (2*δ^2)).exp
  have hd' := hc.differentiable (by simp)
  intro x
  let F (v w : Vel) := gVel δ (v-w) * f w
  let D (w : Vel) := f w • fderiv ℝ (gVel δ) (x-w)
  have hm : Measurable D := hf.1.smul ((hc.continuous_fderiv (by simp)).measurable.comp
    (measurable_const.sub measurable_id))
  have hh : ∀ᵐ w, HasFDerivAt (F · w) (D w) x := by
    filter_upwards with w
    have h : HasFDerivAt (fun v => gVel δ (v-w)) (fderiv ℝ (gVel δ) (x-w)) x := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
        ((hd' (x-w)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const w))
    have he : (F · w) = f w • (fun v => gVel δ (v-w)) := by
      ext1 v
      simp [F,mul_comm]
    rw [he]
    exact h.const_smul (f w)
  have hL : ∀ᵐ w, LipschitzOnWith (Real.nnabs (C * f w)) (F · w) univ := by
    filter_upwards with w
    apply LipschitzOnWith.of_dist_le_mul
    intro v _ u _
    dsimp only [F]
    rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg (hf.2.1 w),
      Real.coe_nnabs,abs_of_nonneg (mul_nonneg hC (hf.2.1 w)),dist_eq_norm]
    have h := mul_le_mul_of_nonneg_right (hl (v-w) (u-w)) (hf.2.1 w)
    rw [sub_sub_sub_cancel_right] at h
    refine h.trans_eq ?_
    ring
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip (F := F) (bound := fun w => C*f w)
    univ_mem (Eventually.of_forall (fun v => (smooth_point_integrable hf.2.2.1 hd v).aestronglyMeasurable))
    (smooth_point_integrable hf.2.2.1 hd x) hm.aestronglyMeasurable hL
    (hf.2.2.1.const_mul C) hh).2.differentiableAt

end Rest

end Kinetic
end
