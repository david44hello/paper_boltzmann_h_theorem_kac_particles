module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TestClosure

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def gaussianTest (δ : ℝ) (v : Vel) : Density := fun x => gVel δ (v-x)

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T s t δ : ℝ} (S : TurnSystem X ν a B)
    {f : Path}

def Z (δ : ℝ) (τ : ℝ) (v : Vel) :=
  (∫ r, ∫ z, S.testFlow (gaussianTest δ v) ((τ,r),z) ∂volume ∂ν) / 4

theorem gaussian_increment (hf : EnergyBound f T) (h : S.continuity f T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hw : Integrable S.W (testMeasure ν s t)) (hd : 0 < δ) {v : Vel}
    (hg : boundedTestLimit (gaussianTest δ v)) :
    IntegrableOn (fun τ => S.Z δ τ v) (Ioc s t) ∧
    smooth δ (f t) v - smooth δ (f s) v = ∫ τ in Ioc s t, S.Z δ τ v := by
  have hm : Measurable (gaussianTest δ v) := by unfold gaussianTest gVel; fun_prop
  obtain ⟨hi,he⟩ := S.apply_test_limit hf h hs hst ht hw hg hm
  unfold testMeasure at hi he
  refine ⟨hi.integral_prod_left.integral_prod_left.div_const 4, ?_⟩
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left] at he
  have ht' := (hf.2.2.1 t ⟨hs.trans hst.le,ht⟩).2.2.1
  have hs' := (hf.2.2.1 s ⟨hs,hst.le.trans ht⟩).2.2.1
  unfold Z smooth
  rw [← integral_sub (smooth_point_integrable ht' hd v) (smooth_point_integrable hs' hd v),
    integral_div]
  simp only [gaussianTest,mul_sub] at he
  exact he

theorem gaussian_primitive (hf : EnergyBound f T)
    (h : S.continuity f T) (hs : 0 ≤ s) (ht : t ≤ T)
    (hw : Integrable S.W (testMeasure ν s t)) (hd : 0 < δ) {v : Vel}
    (hg : boundedTestLimit (gaussianTest δ v)) (r : ℝ) (hr : r ∈ Icc s t) :
    smooth δ (f r) v - smooth δ (f s) v = ∫ τ in Ioc s r, S.Z δ τ v := by
  rcases hr.1.eq_or_lt with he|he
  · subst r
    simp
  have hh : Integrable S.W (testMeasure ν s r) := by
    apply hw.mono_measure
    exact Measure.prod_mono (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hr.2) le_rfl) le_rfl) le_rfl
  exact (S.gaussian_increment hf h hs he (hr.2.trans ht) hh hd hg).2

end TurnSystem

end Kinetic
end
