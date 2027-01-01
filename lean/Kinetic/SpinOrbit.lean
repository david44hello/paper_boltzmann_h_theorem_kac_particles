module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped RealInnerProductSpace
open Submodule

theorem same_projection_isometry {e x y : Vel} (h : ‖x‖ = ‖y‖)
    (hi : inner ℝ e x = inner ℝ e y) :
    ∃ S : Vel ≃ₗᵢ[ℝ] Vel, S e = e ∧ S x = y := by
  refine ⟨_,?_,reflection_sub h⟩
  apply reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [inner_sub_right,hi,sub_self]

theorem unit_transitive {x y : Vel} (h : ‖x‖ = ‖y‖) :
    ∃ S : Vel ≃ₗᵢ[ℝ] Vel, S x = y := ⟨_,reflection_sub h⟩

end Kinetic
end
