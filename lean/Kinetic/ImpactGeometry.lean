module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PrePost

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def axialTurn (k : Vel) := (Submodule.span ℝ ({k} : Set Vel)).reflection

theorem axialTurn_angle (k : Vel) (σ : Direction) :
    angle k (dirMap (axialTurn k) σ) = angle k σ := by
  have hk : axialTurn k k = k :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton k))
  have he := (axialTurn k).inner_map_map k σ.val
  rw [hk] at he
  change Real.arccos (inner ℝ k (axialTurn k σ.val) / ‖k‖) = _
  rw [he]
  rfl

theorem angle_cosine {k : Vel} (hk : 0 < ‖k‖) (σ : Direction) :
    Real.cos (angle k σ) = inner ℝ k σ.val / ‖k‖ := by
  have h := abs_real_inner_le_norm k σ.val
  rw [mem_sphere_zero_iff_norm.mp σ.property,mul_one,abs_le] at h
  exact Real.cos_arccos ((le_div_iff₀ hk).mpr (by linarith))
    ((div_le_iff₀ hk).mpr (by linarith))

theorem impact_chord (k : Vel) (σ : Direction) :
    ‖‖k‖ • σ.val - k‖ ≤ angle k σ * ‖k‖ := by
  have hθ : 0 ≤ angle k σ := Real.arccos_nonneg _
  by_cases he : k = 0
  · simp [he]
  have hk := norm_pos_iff.mpr he
  have hb := (show 1 - (angle k σ)^2 / 2 ≤ Real.cos (angle k σ) from Real.one_sub_sq_div_two_le_cos)
  rw [angle_cosine hk,le_div_iff₀ hk] at hb
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,norm_direction_scaled,real_inner_smul_left,real_inner_comm k]
  nlinarith only [mul_le_mul_of_nonneg_left hb hk.le]

theorem axial_displacement (k : Vel) (σ : Direction) :
    ‖(‖k‖ • σ.val - k) + (‖k‖ • (axialTurn k σ.val) - k)‖ ≤ (angle k σ)^2 * ‖k‖ := by
  by_cases he : k = 0
  · simp [he]
  have hk := norm_pos_iff.mpr he
  have e : (‖k‖ • σ.val - k) + (‖k‖ • (axialTurn k σ.val) - k) =
      (2 * (Real.cos (angle k σ) - 1)) • k := by
    rw [axialTurn,Submodule.reflection_singleton_apply,two_smul ℕ,angle_cosine hk]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [smul_sub,smul_add,smul_smul]
    have h : ‖k‖ * (inner ℝ k σ.val / ‖k‖^2) = inner ℝ k σ.val / ‖k‖ := by field_simp
    rw [h]
    module
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (Real.cos_le_one _)))]
  exact mul_le_mul_of_nonneg_right (by linarith only [(show 1 - (angle k σ)^2 / 2 ≤ Real.cos (angle k σ) from Real.one_sub_sq_div_two_le_cos)]) hk.le

end Kinetic
end
