module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ArcFlow
public import Kinetic.VelocityLog

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def boundedTestLimit (g : Density) : Prop :=
  ∃ φ : ℕ → Density, (∀ n, IsTest (φ n)) ∧
    (∀ v, Tendsto (fun n => φ n v) atTop (𝓝 (g v))) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n v, |φ n v| ≤ M) ∧
      (∀ n v, ‖fderiv ℝ (φ n) v‖ ≤ M) ∧
      (∀ n v w, ‖fderiv ℝ (φ n) v - fderiv ℝ (φ n) w‖ ≤ M * ‖v-w‖)

theorem testDifference_tendsto {φ : ℕ → Density} {g : Density}
    (h : ∀ v, Tendsto (fun n => φ n v) atTop (𝓝 (g v))) (R : Vel ≃ₗᵢ[ℝ] Vel)
    (z : Pair) :
    Tendsto (fun n => testDifference R (φ n) z) atTop (𝓝 (testDifference R g z)) :=
  ((h _).add (h _)).sub ((h _).add (h _))

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T s t : ℝ} (S : TurnSystem X ν a B)
    {f : Path}

def testMeasure (ν : Measure X) (s t : ℝ) : Measure ((ℝ × X) × Pair) :=
  ((volume.restrict (Ioc s t)).prod ν).prod volume

def continuity (f : Path) (T : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s < t → t ≤ T → ∀ φ, IsTest φ →
    (∫ v, φ v * (f t v - f s v)) = (∫ p, S.testFlow φ p ∂testMeasure ν s t) / 4

theorem apply_test_limit (hf : EnergyBound f T) (h : S.continuity f T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hw : Integrable S.W (testMeasure ν s t))
    {g : Density} (hg : boundedTestLimit g) (hm : Measurable g) :
    Integrable (S.testFlow g) (testMeasure ν s t) ∧
    (∫ v, g v * (f t v - f s v)) = (∫ p, S.testFlow g p ∂testMeasure ν s t) / 4 := by
  obtain ⟨φ,hφ,hl,M,hM,hv,h₁,h₂⟩ := hg
  have hF : Integrable (fun v => f t v - f s v) :=
    (hf.2.2.1 t ⟨hs.trans hst.le,ht⟩).2.2.1.sub (hf.2.2.1 s ⟨hs,hst.le.trans ht⟩).2.2.1
  have hφm (n) := (hφ n).1.continuous.measurable
  have hleft : Tendsto (fun n => ∫ v, φ n v * (f t v - f s v)) atTop
      (𝓝 (∫ v, g v * (f t v - f s v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => M * ‖f t v - f s v‖)
      (fun n => ((hφm n).aestronglyMeasurable.mul hF.aestronglyMeasurable))
      (hF.norm.const_mul _) ?_ (ae_of_all _ fun v => (hl v).mul_const _)
    intro n
    filter_upwards with v
    rw [norm_mul, Real.norm_eq_abs (φ n v)]
    exact mul_le_mul_of_nonneg_right (hv n v) (norm_nonneg _)
  have hb (n) := S.test_bound (hφ n).1 hM (h₁ n) (h₂ n)
  have hp (p) : Tendsto (fun n => S.testFlow (φ n) p) atTop (𝓝 (S.testFlow g p)) :=
    (testDifference_tendsto hl (S.R p.1.2) p.2).const_mul (S.U p.1 p.2)
  have hright := tendsto_integral_of_dominated_convergence (fun p => M * ‖S.W p‖)
    (fun n => (S.flow_measurable (hφm n)).aestronglyMeasurable)
    (hw.norm.const_mul _) (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)
  exact ⟨(hw.norm.const_mul M).mono' (S.flow_measurable hm).aestronglyMeasurable
    (ae_of_all _ fun p => le_of_tendsto' (hp p).norm (fun n => hb n p)),
    tendsto_nhds_unique (hleft.congr' (Eventually.of_forall
      (fun n => h s t hs hst ht _ (hφ n)))) (hright.div_const 4)⟩

theorem conserve_mass (hf : EnergyBound f T) (h : S.continuity f T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hw : Integrable S.W (testMeasure ν s t)) (hc : boundedTestLimit (fun _ => 1)) :
    mass (f t) = mass (f s) := by
  have hh := (S.apply_test_limit hf h hs hst ht hw hc measurable_const).2
  have ht' := (hf.2.2.1 t ⟨hs.trans hst.le,ht⟩).2.2.1
  have hs' := (hf.2.2.1 s ⟨hs,hst.le.trans ht⟩).2.2.1
  simp only [testFlow, testDifference, pairTest, sub_self, mul_zero, integral_zero, zero_div,
    one_mul, integral_sub ht' hs', sub_eq_zero] at hh
  exact hh

end TurnSystem

end Kinetic
end
