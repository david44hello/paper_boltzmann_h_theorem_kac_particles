module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Current

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem measurable_work {X : Type*} [MeasurableSpace X] {u x y : X → ℝ}
    (hu : Measurable u) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => logWork (u p) (x p) (y p)) := by
  have hu0 : MeasurableSet {p | u p = 0} :=
    measurableSet_eq_fun hu measurable_const
  have hx0 : MeasurableSet {p | x p = 0} :=
    measurableSet_eq_fun hx measurable_const
  have hy0 : MeasurableSet {p | y p = 0} :=
    measurableSet_eq_fun hy measurable_const
  have hxy : MeasurableSet {p | x p = y p} :=
    measurableSet_eq_fun hx hy
  have hpos : MeasurableSet {p | 0 < u p} :=
    measurableSet_lt measurable_const hu
  have hneg : MeasurableSet {p | u p < 0} :=
    measurableSet_lt hu measurable_const
  unfold logWork
  refine Measurable.ite ?_ measurable_const ?_
  · exact hu0.union hxy
  refine Measurable.ite ?_ ?_ ?_
  · exact hy0
  · exact Measurable.ite hpos measurable_const measurable_const
  refine Measurable.ite ?_ ?_ ?_
  · exact hx0
  · exact Measurable.ite hneg measurable_const measurable_const
  · exact (hu.mul (hx.div hy).log).ennreal_ofReal

theorem measurable_diss {X : Type*} [MeasurableSpace X] {b x y : X → ℝ}
    (hb : Measurable b) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => diss (b p) (x p) (y p)) := by
  have hb0 : MeasurableSet {p | b p = 0} :=
    measurableSet_eq_fun hb measurable_const
  have hx0 : MeasurableSet {p | x p = 0} :=
    measurableSet_eq_fun hx measurable_const
  have hy0 : MeasurableSet {p | y p = 0} :=
    measurableSet_eq_fun hy measurable_const
  have hxy : MeasurableSet {p | x p = y p} :=
    measurableSet_eq_fun hx hy
  unfold diss
  refine Measurable.ite ?_ measurable_const ?_
  · exact hb0.union hxy
  refine Measurable.ite ?_ measurable_const ?_
  · exact hx0.union hy0
  · exact ((hb.mul (hx.sub hy)).mul (hx.div hy).log).ennreal_ofReal

end Kinetic
end
