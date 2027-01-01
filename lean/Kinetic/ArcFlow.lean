module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnBudget
public import Kinetic.ArcControl
public import Kinetic.VelocityTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff

def testDifference (R : Vel ≃ₗᵢ[ℝ] Vel) (φ : Density) (z : Pair) :=
  pairTest φ z.1 (R z.2) - pairTest φ z.1 z.2

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T s t : ℝ} (S : TurnSystem X ν a B)
    {f : Path}

def W (p : (ℝ × X) × Pair) : ℝ := S.ψ p.1.2 * (S.U p.1 p.2 * arcWeight p.2)

def testFlow (φ : Density) (p : (ℝ × X) × Pair) : ℝ :=
  S.U p.1 p.2 * testDifference (S.R p.1.2) φ p.2

theorem measurable_W : Measurable S.W :=
  ((S.measψ.comp measurable_snd).comp measurable_fst).mul
    (S.measU.mul (arcWeight_meas.comp measurable_snd))

theorem flow_measurable {φ : Density} (h : Measurable φ) : Measurable (S.testFlow φ) := by
  have hr : Measurable (fun p : (ℝ × X) × Pair => S.R p.1.2 p.2.2) :=
    S.measR.comp (show Measurable (fun p : (ℝ × X) × Pair => (p.1.2,p.2.2)) by fun_prop)
  have hj : Measurable (fun p : (ℝ × X) × Pair =>
      testDifference (S.R p.1.2) φ p.2) := by
    unfold Density at φ
    unfold testDifference pairTest
    fun_prop
  exact S.measU.mul hj

theorem test_bound {φ : Density} (h : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (h2 : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x-y‖)
    (p : (ℝ × X) × Pair) : ‖S.testFlow φ p‖ ≤ M * ‖S.W p‖ := by
  let z := p.2
  let r := p.1.2
  have hj := velocity_jump_bound h hM h1 h2 z.1 z.2 (S.R r z.2) ((S.R r).norm_map z.2)
  have hn : 0 ≤ min ‖z.2‖ 1 := le_min (norm_nonneg _) zero_le_one
  rw [norm_sub_rev] at hj
  have h' := hj.trans (mul_le_mul_of_nonneg_left (S.move r z.2) (mul_nonneg hM hn))
  have hl : |testDifference (S.R r) φ z| ≤ M * (S.ψ r * arcWeight z) := by
    refine h'.trans ?_
    unfold arcWeight
    have hv := S.nonneg r
    calc
      _ = M * (S.ψ r * (‖z.2‖ * min ‖z.2‖ 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hn) (arcLog_one _)) hv) hM
  rw [testFlow, W, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (S.nonneg _), abs_mul, abs_of_nonneg (arcWeight_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans_eq (by unfold r z; ring)

theorem flow_integrable (ha : 0 < a) (hu : a ≤ 4) (hf : EnergyBound f T)
    (hs : 0 ≤ s) (ht : t ≤ T) (hA : S.active f s t) (hc : S.budget f S.Q s t) :
    Integrable S.W (((volume.restrict (Ioc s t)).prod ν).prod volume) := by
  let μ := volume.restrict (Ioc s t)
  obtain ⟨M,hM⟩ := hf.2.2.2
  let C := B * arcFactor a * (10*M^2)
  have hc₀ : 0 ≤ C := mul_nonneg (mul_nonneg (zero_le_one.trans S.one_le)
    (sq_nonneg _)) (by positivity)
  have hm := (S.measurable_costs hf.2.1).1
  have hq := S.measurable_Q
  have hroot : Measurable (fun z => crossRoot (S.A f z) (S.Q z)) := (hm.mul hq).pow_const _
  have hi := (integrable_toReal_of_lintegral_ne_top hroot.aemeasurable
    (mixed_root_finite (μ := μ) (ν := ν) hm hq hc).ne).const_mul (Real.sqrt C)
  have he : ∀ᵐ x ∂μ.prod ν, Integrable (fun z => S.W (x,z)) ∧
      |∫ z, ‖S.W (x,z)‖|^2 ≤ C * (S.A f x).toReal * (S.Q x).toReal := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      mixed_root_cases hm hq hA hc] with x hx hfin
    have hτ : x.1 ∈ Icc 0 T := ⟨hs.trans hx.1.le, hx.2.trans ht⟩
    obtain ⟨h₁,h₂⟩ := arc_cs (S.weight x.2) ha hu (hf.2.2.1 x.1 hτ)
      (hM _ hτ) (family_slice S.measU x) hfin.1
    refine ⟨h₁.const_mul (S.ψ x.2), ?_⟩
    simp only [W, Real.norm_eq_abs, abs_mul (S.ψ x.2), abs_of_nonneg (S.nonneg x.2),
      integral_const_mul, sq_abs, mul_pow, Q, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (S.ψ x.2))).trans_eq
      (by unfold A C; ring)
  rw [integrable_prod_iff S.measurable_W.aestronglyMeasurable]
  refine ⟨he.mono (fun _ h => h.1), hi.mono' ?_ (he.mono (fun _ h => work_sqrt_control hc₀ h.2))⟩
  exact S.measurable_W.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

end TurnSystem

end Kinetic
end
