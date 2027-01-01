module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LogEnvelopes
public import Kinetic.GaussianTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def translatedG (δ : ℝ) (u : Vel) (v : Vel) := velocityLog v * gVel δ (v-u)
def scaleMoment (δ : ℝ) := 10 * ∫ v, wideMoment δ v

theorem translatedG_bound {δ : ℝ} (hd : 0 < δ) {u : Vel} {z : Pair}
    (hu : ‖u‖ ≤ ‖z.1‖ + ‖z.2‖) :
    Integrable (translatedG δ u) ∧
    (∫ v, translatedG δ u v) ≤ arcLog z * scaleMoment δ := by
  have he := (wideMoment_translate hd u)
  have hm : Measurable (translatedG δ u) := by
    unfold translatedG gVel
    exact velocityLog_measurable.mul (by fun_prop)
  have hp (v : Vel) : 0 ≤ translatedG δ u v :=
    mul_nonneg (zero_le_one.trans (velocityLog_one v)) ((gaussian_at_width hd).2.1 _)
  have hl (v : Vel) := vel_weight_shift hd hu v
  have hi := he.1.const_mul (10*arcLog z)
  have hg := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun v => (Real.norm_of_nonneg (hp v)).trans_le (hl v)))
  refine ⟨hg, (integral_mono hg hi hl).trans_eq ?_⟩
  rw [integral_const_mul, he.2]
  unfold scaleMoment
  ring

theorem shifted_velocities_le (z : Pair) {l : Vel} (hl : ‖l‖ = ‖z.2‖) :
    ‖z.1+(1/2:ℝ) • l‖ ≤ ‖z.1‖+‖z.2‖ ∧
    ‖z.1-(1/2:ℝ) • l‖ ≤ ‖z.1‖+‖z.2‖ := by
  have h : ‖(1/2:ℝ) • l‖ ≤ ‖z.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), hl]
    linarith [norm_nonneg z.2]
  exact ⟨(norm_add_le _ _).trans (add_le_add le_rfl h),
    (norm_sub_le _ _).trans (add_le_add le_rfl h)⟩

theorem scaleMoment_nonneg {δ : ℝ} (hd : 0 < δ) : 0 ≤ scaleMoment δ :=
  mul_nonneg (by norm_num) (integral_nonneg (wideMoment_nonneg hd))

def testWeight (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) (v : Vel) :=
  velocityLog v * |testDifference R (gaussianTest δ v) z|

theorem testWeight_nonneg (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) (v : Vel) :
    0 ≤ testWeight δ R z v :=
  mul_nonneg (zero_le_one.trans (velocityLog_one v)) (abs_nonneg _)

theorem testWeight_meas (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) :
    Measurable (testWeight δ R z) := by
  unfold testWeight testDifference pairTest gaussianTest gVel
  exact velocityLog_measurable.mul (by fun_prop)

end Kinetic
end
