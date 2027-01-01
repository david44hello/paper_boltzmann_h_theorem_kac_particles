module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationAction
public import Kinetic.VelocityCoordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem smooth_joint {α : Type*} [MeasurableSpace α] {f : α → Density}
    (hf : Measurable (Function.uncurry f)) (δ : ℝ) :
    Measurable (fun z : α × Vel => smooth δ (f z.1) z.2) := by
  have hm : Measurable (fun z : (α × Vel) × Vel => f z.1.1 z.2) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable (fun z : (α × Vel) × Vel => gVel δ (z.1.2-z.2) * f z.1.1 z.2) := by
    refine Measurable.mul ?_ hm
    unfold gVel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem smoothPair_meas {F : Pair → ℝ} (hm : Measurable F) (δ : ℝ) :
    Measurable (pairSmoothed δ F) := by
  have h : Measurable (fun z : Pair × Pair =>
      gCenter δ (z.1.1-z.2.1) * gRel δ (z.1.2-z.2.2) * F z.2) := by
    unfold gCenter gRel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem smoothFlux_meas {U : Pair → ℝ} (hm : Measurable U) (δ : ℝ) :
    Measurable (Function.uncurry (smoothFlux δ U)) := by
  have ho : Measurable (outerFlux δ U) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) hm measurable_const
  have h : Measurable (fun z : Pair × Pair => smallIntegrand δ U z.1.1 z.1.2 z.2) := by
    unfold smallIntegrand
    refine Measurable.mul ?_ ((centeredSmall_measurable hm δ).comp measurable_snd)
    unfold damping crossArg gCenter radialFactor
    fun_prop
  have hg : Measurable (fun z : Pair => gRel δ z.2) := by unfold gRel; fun_prop
  exact (smoothPair_meas ho δ).add (hg.mul h.stronglyMeasurable.integral_prod_right'.measurable)

theorem binary_measurable {f : Density} (hf : Measurable f) :
    Measurable (binaryDensity f) :=
  (hf.comp (measurable_fst.comp velocityEquiv.measurable)).mul
    (hf.comp (measurable_snd.comp velocityEquiv.measurable))

theorem smoothPair_nonneg {F : Pair → ℝ} (hp : ∀ z, 0 ≤ F z)
    {δ : ℝ} (hd : 0 < δ) (z : Pair) : 0 ≤ pairSmoothed δ F z :=
  integral_nonneg (fun y => mul_nonneg (smoothWeight_pos hd z.1 z.2 y).le (hp y))

end Kinetic
end
