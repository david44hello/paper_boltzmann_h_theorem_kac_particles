module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyActive
public import Kinetic.TurnKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

theorem common_cap {P : Direction → Prop} (hP : ∀ᵐ σ ∂sphereLaw, P σ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) (k : Vel) :
    ∃ σ : Direction, P σ ∧ halfDrop (unitVel k) σ.val < ρ/2 := by
  let D := fun σ : Direction => halfDrop (unitVel k) σ.val
  let S := Ioo (0:ℝ) (ρ/2)
  have hs : S ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl (by linarith [hρ.2])
  have he : sphereLaw (D ⁻¹' S) = ENNReal.ofReal (ρ/2) := by
    have hd : MeasurePreserving D sphereLaw (volume.restrict (Ioo (0:ℝ) 1)) :=
      unit_drop_law (unitVel_norm k)
    rw [hd.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hs,Real.volume_Ioo,sub_zero]
  by_contra! hn
  have h0 : sphereLaw (D ⁻¹' S) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hP] with σ hσ
    intro hz
    exact (hn σ hσ).not_gt hz.2
  exact (ENNReal.ofReal_pos.mpr (half_pos hρ.1)).ne' (he.symm.trans h0)

theorem drop_overlap {ρ : ℝ} {k : Vel} (hk : k ≠ 0) (R : Vel ≃ₗᵢ[ℝ] Vel)
    (hr : ∀ v, ‖v - R v‖ ≤ ρ*‖v‖) (σ : Direction)
    (hσ : halfDrop (unitVel k) σ.val < ρ/2) :
    halfDrop (unitVel (R k)) σ.val < ρ := by
  have he : unitVel (R k) = R (unitVel k) := congrArg Subtype.val (unit_dir_map R hk)
  have h := abs_real_inner_le_norm (unitVel k - R (unitVel k)) σ.val
  rw [mem_sphere_zero_iff_norm.mp σ.property,mul_one,inner_sub_left] at h
  have hh := hr (unitVel k)
  rw [unitVel_norm,mul_one] at hh
  rw [he]
  unfold halfDrop at hσ ⊢
  linarith only [hσ, (le_abs_self _).trans (h.trans hh)]

end Rest

end Kinetic
end
