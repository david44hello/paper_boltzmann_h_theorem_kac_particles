module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem measurable_mobility {X : Type*} [MeasurableSpace X] {b x y : X → ℝ}
    (hb : Measurable b) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => b p * logMean (x p) (y p)) := by
  have hx0 : MeasurableSet {p | x p = 0} :=
    measurableSet_eq_fun hx measurable_const
  have hy0 : MeasurableSet {p | y p = 0} :=
    measurableSet_eq_fun hy measurable_const
  have hzero : MeasurableSet {p | x p = 0 ∨ y p = 0} :=
    hx0.union hy0
  unfold logMean
  refine hb.mul ?_
  refine Measurable.ite (measurableSet_eq_fun hx hy) hx ?_
  exact Measurable.ite hzero measurable_const
    ((hx.sub hy).div (hx.div hy).log)

theorem measurable_action_density {X : Type*} [MeasurableSpace X] {u w : X → ℝ}
    (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun p => quadratic (u p) (w p)) := by
  have hu0 : MeasurableSet {p | u p = 0} :=
    measurableSet_eq_fun hu measurable_const
  have hw0 : MeasurableSet {p | w p = 0} :=
    measurableSet_eq_fun hw measurable_const
  simp only [quadratic, pow_two]
  refine Measurable.ite hu0 measurable_const ?_
  exact Measurable.ite hw0 measurable_const
    (((hu.mul hu).div hw).ennreal_ofReal)

end Kinetic
end
