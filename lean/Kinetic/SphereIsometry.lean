module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped Pointwise

def dirMap (R : Vel ≃ₗᵢ[ℝ] Vel) (σ : Direction) : Direction :=
  ⟨R σ.val,mem_sphere_zero_iff_norm.mpr
    ((R.norm_map _).trans (mem_sphere_zero_iff_norm.mp σ.property))⟩

theorem dirMap_continuous (R : Vel ≃ₗᵢ[ℝ] Vel) : Continuous (dirMap R) :=
  Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _

theorem direction_cone (R : Vel ≃ₗᵢ[ℝ] Vel) (s : Set Direction) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (dirMap R ⁻¹' s)) =
    R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨a,ha,_,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨a,ha,R σ.val,⟨dirMap R σ,hσ,rfl⟩,(map_smul R a σ.val).symm⟩
  · rintro ⟨a,ha,_,⟨σ,hσ,rfl⟩,he⟩
    have h : dirMap R (dirMap R.symm σ) = σ := Subtype.ext (R.apply_symm_apply σ.val)
    refine ⟨a,ha,R.symm σ.val,⟨dirMap R.symm σ,show dirMap R (dirMap R.symm σ) ∈ s from
      h.symm ▸ hσ,rfl⟩,?_⟩
    exact R.injective (by rw [map_smul, R.apply_symm_apply]; exact he)

theorem direction_preserving (R : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving (dirMap R) sphereLaw sphereLaw := by
  let μ := (volume : Measure Vel).toSphere
  suffices hp : MeasurePreserving (dirMap R) μ μ from hp.smul_measure (μ univ)⁻¹
  have hm := (dirMap_continuous R).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold μ
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs, direction_cone]
  rw [R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

theorem sphere_isometry (R : Vel ≃ₗᵢ[ℝ] Vel) {g : Vel → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ σ : Direction, g (R σ.val) ∂sphereLaw) =
      ∫⁻ σ : Direction, g σ.val ∂sphereLaw :=
  (direction_preserving R).lintegral_comp (hg.comp measurable_subtype_coe)

end Kinetic
end
