module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TestWeights
public import Kinetic.CoordinateVolume
public import Kinetic.UnitGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def pairProfile (H : Density) (z : Pair) : ℝ := pairTest H z.1 z.2

def testKernel (δ : ℝ) (H : Density) (z y : Pair) : ℝ :=
  smoothWeight δ y.1 y.2 z * pairProfile H y

def singleKernel (δ : ℝ) (H : Density) (z : Pair) (v : Vel) : ℝ :=
  H v * pairProfile (gaussianTest δ v) z

theorem pairProfile_meas {H : Density} (h : Measurable H) :
    Measurable (pairProfile H) := by
  unfold pairProfile pairTest
  exact (h.comp (by fun_prop : Measurable (fun z : Pair => z.1 + (1/2:ℝ) • z.2))).add
    (h.comp (by fun_prop : Measurable (fun z : Pair => z.1 - (1/2:ℝ) • z.2)))

theorem pairProfile_even (H : Density) : evenPair (pairProfile H) := by
  intro c k
  simp [pairProfile,pairTest,sub_eq_add_neg,add_comm]

theorem kernel_coordinates {δ : ℝ} (hd : 0 < δ) (z y : Pair) :
    smoothWeight δ y.1 y.2 z =
      gVel δ ((velocities y).1 - (velocities z).1) *
        gVel δ ((velocities y).2 - (velocities z).2) := by
  rw [smoothWeight, ← gaussian_factor hd]
  simp only [velocities]
  congr 2 <;> module

theorem kernel_fubini {δ : ℝ} (hd : 0 < δ) (H : Density) (z : Pair)
    (h₁ : Integrable (fun v => H v * gVel δ (v - (velocities z).1)))
    (h₂ : Integrable (fun v => H v * gVel δ (v - (velocities z).2))) :
    Integrable (testKernel δ H z) ∧ Integrable (singleKernel δ H z) ∧
      (∫ y, testKernel δ H z y) = ∫ v, singleKernel δ H z v := by
  let P (i v : Vel) := gVel δ (v-i)
  let Q (i v : Vel) := H v * P i v
  let a := (velocities z).1
  let b := (velocities z).2
  let W (p : Pair) := Q a p.1 * P b p.2 + P a p.1 * Q b p.2
  have hi (i : Vel) : Integrable (P i) := (vel_normalized hd).1.comp_sub_right i
  have hu (i : Vel) : (∫ v, P i v) = 1 :=
    (integral_sub_right_eq_self (μ := volume) (gVel δ) i).trans (vel_normalized hd).2
  have ha : Integrable (Q a) := h₁
  have hb : Integrable (Q b) := h₂
  have hw : Integrable W := (ha.mul_prod (hi b)).add ((hi a).mul_prod hb)
  have he : testKernel δ H z = W ∘ velocityEquiv := by
    funext y
    rw [testKernel, kernel_coordinates hd]
    change _ = W (velocities y)
    change _ * (H (velocities y).1 + H (velocities y).2) = _
    unfold W Q P a b
    ring
  have hs : singleKernel δ H z = fun v => Q a v + Q b v := by
    funext v
    exact mul_add _ _ _
  rw [he,hs]
  refine ⟨coordinate_volume.integrable_comp_of_integrable hw, ha.add hb, ?_⟩
  rw [Function.comp_def, coordinate_volume.integral_comp' W, integral_add ha hb]
  change (∫ p, Q a p.1 * P b p.2 + P a p.1 * Q b p.2 ∂(volume.prod volume)) = _
  rw [integral_add (ha.mul_prod (hi b)) ((hi a).mul_prod hb), integral_prod_mul,
    integral_prod_mul, hu, hu, one_mul, mul_one]

theorem gaussian_adjoint {δ C : ℝ} (hd : 0 < δ) {H : Density} (hm : Measurable H)
    (h : ∀ v, |H v| ≤ C * velocityLog v) (z : Pair) :
    Integrable (testKernel δ H z) ∧ Integrable (singleKernel δ H z) ∧
    (∫ y, testKernel δ H z y) = ∫ v, singleKernel δ H z v := by
  have hi (u : Vel) (hu : ‖u‖ ≤ ‖z.1‖ + ‖z.2‖) :
      Integrable (fun v => H v * gVel δ (v-u)) := by
    refine ((translatedG_bound hd hu).1.const_mul C).mono'
      (hm.mul (by unfold gVel; fun_prop : Measurable (fun v => gVel δ (v-u)))).aestronglyMeasurable ?_
    filter_upwards with v
    have hg := (gaussian_at_width hd).2.1 (v-u)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hg,translatedG,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h v) hg
  exact kernel_fubini hd H z (hi _ (shifted_velocities_le z rfl).1)
    (hi _ (shifted_velocities_le z rfl).2)

theorem gaussian_adjoint_budget {δ : ℝ} (hd : 0 < δ) (z : Pair) :
    Integrable (testKernel δ velocityLog z) ∧
    (∫ y, testKernel δ velocityLog z y) ≤ 2 * (arcLog z * scaleMoment δ) := by
  obtain ⟨ha,hb⟩ := shifted_velocities_le z (l := z.2) rfl
  obtain ⟨ha',ha''⟩ := translatedG_bound hd ha
  obtain ⟨hb',hb''⟩ := translatedG_bound hd hb
  obtain ⟨hi,_,he⟩ := kernel_fubini hd velocityLog z ha' hb'
  refine ⟨hi,?_⟩
  have hs : singleKernel δ velocityLog z = fun v =>
      translatedG δ (velocities z).1 v + translatedG δ (velocities z).2 v := by
    funext v
    exact mul_add _ _ _
  rw [he, hs]
  simp only [velocities, integral_add ha' hb', two_mul]
  exact add_le_add ha'' hb''

end Kinetic
end
