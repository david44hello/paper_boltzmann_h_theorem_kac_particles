module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricL2
public import Kinetic.PairMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

abbrev times (T : ℝ) := volume.restrict (Ioc 0 T)
abbrev slab (T : ℝ) := (times T).prod collisionLaw
abbrev Space (T : ℝ) := Lp ℝ 2 (slab T)

variable {T : ℝ}

def fiber (U : Space T) (t : ℝ) := size collisionLaw (fun z => U (t,z))

theorem fiber_sq (U : Space T) (t : ℝ) :
    fiber U t ^ 2 = ∫ z, U (t,z) ^ 2 ∂collisionLaw := size_sq _ _

theorem fiber_meas (U : Space T) : Measurable (fiber U) := by
  let := collision_sigma_finite
  exact ((Lp.stronglyMeasurable U).measurable.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
    (ν := collisionLaw) |>.measurable.sqrt

theorem fiber_mem (U : Space T) : MemLp (fiber U) 2 (times T) := by
  let := collision_sigma_finite
  rw [memLp_two_iff_integrable_sq (fiber_meas U).aestronglyMeasurable]
  simp only [fiber_sq]
  exact (Lp.memLp U).integrable_sq.integral_prod_left

theorem fiber_norm (U : Space T) : size (times T) (fiber U) = ‖U‖ := by
  let := collision_sigma_finite
  rw [← size_eq_norm U]
  simp only [size,fiber_sq,integral_prod _ (Lp.memLp U).integrable_sq]

theorem slice_mem (U : Space T) : ∀ᵐ t ∂times T,
    MemLp (fun z => U (t,z)) 2 collisionLaw := by
  let := collision_sigma_finite
  filter_upwards [(Lp.memLp U).integrable_sq.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq (((Lp.stronglyMeasurable U).measurable.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht

theorem fiber_add (U V : Space T) : ∀ᵐ t ∂times T, fiber (U+V) t ≤ fiber U t + fiber V t := by
  let := collision_sigma_finite
  filter_upwards [slice_mem U,slice_mem V,Measure.ae_ae_of_ae_prod (Lp.coeFn_add U V)]
    with t hu hv he
  exact le_trans (le_of_eq (size_congr he)) (size_add hu hv)

theorem fiber_smul (U : Space T) (c : ℝ) : ∀ᵐ t ∂times T, fiber (c • U) t = |c| * fiber U t := by
  let := collision_sigma_finite
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c U)] with t he
  exact (size_congr he).trans (size_const collisionLaw (fun z => U (t,z)) c)

end Transport

end Kinetic
end
