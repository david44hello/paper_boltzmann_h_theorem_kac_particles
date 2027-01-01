module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WideBound
public import Kinetic.GaussianPrimitive
public import Kinetic.ExchangeOrder

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def weightedTestBound (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ : ℝ), 0 ≤ ψ → ∀ R : Vel ≃ₗᵢ[ℝ] Vel, ∀ z : Pair,
    ‖z.2 - R z.2‖ ≤ ψ*‖z.2‖ →
    Integrable (testWeight δ R z) ∧
    (∫ v, testWeight δ R z v) ≤ K * (ψ * arcWeight z)

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B s t δ : ℝ} (S : TurnSystem X ν a B)

def rawFlow (δ : ℝ) (p : ((ℝ × X) × Pair) × Vel) :=
  S.testFlow (gaussianTest δ p.2) p.1

theorem measurable_rawFlow (δ : ℝ) : Measurable (S.rawFlow δ) := by
  have hr : Measurable (fun p : ((ℝ × X) × Pair) × Vel => S.R p.1.1.2 p.1.2.2) :=
    S.measR.comp (show Measurable (fun p : ((ℝ × X) × Pair) × Vel =>
      (p.1.1.2,p.1.2.2)) by fun_prop)
  have hj : Measurable (fun p : ((ℝ × X) × Pair) × Vel =>
      testDifference (S.R p.1.1.2) (gaussianTest δ p.2) p.1.2) := by
    unfold testDifference pairTest gaussianTest gVel
    fun_prop
  exact (S.measU.comp measurable_fst).mul hj

theorem integrable_raw_weight (hb : weightedTestBound δ)
    (hw : Integrable S.W (testMeasure ν s t)) :
    Integrable (fun p => velocityLog p.2 * |S.rawFlow δ p|) ((testMeasure ν s t).prod volume) := by
  obtain ⟨K,hK,h⟩ := hb
  let V := fun p : ((ℝ × X) × Pair) × Vel => velocityLog p.2 * |S.rawFlow δ p|
  have hm : Measurable V := (velocityLog_measurable.comp measurable_snd).mul
    (S.measurable_rawFlow δ).abs
  have hp (p) : 0 ≤ V p :=
    mul_nonneg (zero_le_one.trans (velocityLog_one _)) (abs_nonneg _)
  have hi (x : (ℝ × X) × Pair) :
      Integrable (fun v => V (x,v)) ∧ (∫ v, ‖V (x,v)‖) ≤ K * ‖S.W x‖ := by
    obtain ⟨hj,hb⟩ := h _ (S.nonneg x.1.2) _ x.2 (S.move x.1.2 _)
    have hx (v) : V (x,v) = |S.U x.1 x.2| * testWeight δ (S.R x.1.2) x.2 v := by
      simp only [V,rawFlow,testFlow,testWeight,abs_mul]
      ring
    simp_rw [Real.norm_of_nonneg (hp _), hx]
    refine ⟨hj.const_mul _,?_⟩
    rw [integral_const_mul, W, Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.nonneg _),
      abs_mul, abs_of_nonneg (arcWeight_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg (S.U x.1 x.2))).trans_eq (by ring)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (hi x).1, (hw.norm.const_mul K).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hi x).2

end TurnSystem

end Kinetic
end
