module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem continuous_on_compact_pairing {K : Set Pair} (hK : IsCompact K)
    {g : Pair → ℝ} (hg : IntegrableOn g K) :
    Continuous (fun φ : C(K,ℝ) => ∫ z : K, g z.val * φ z ∂(volume.comap (Subtype.val : K → Pair))) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let μ : Measure K := volume.comap (Subtype.val : K → Pair)
  have hgK : Integrable (fun z : K => g z.val) μ :=
    (integrableOn_iff_comap_subtypeVal hKm).mp hg
  have hInt : ∀ φ : C(K, ℝ), Integrable (fun z : K => g z.val * φ z) μ := fun φ =>
    (hgK.norm.mul_const ‖φ‖).mono'
      (hgK.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm z) (norm_nonneg _))
  have hLip : LipschitzWith ⟨∫ z : K, ‖g z.val‖ ∂μ, integral_nonneg fun _ => norm_nonneg _⟩
      (fun φ : C(K, ℝ) => ∫ z : K, g z.val * φ z ∂μ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro φ ψ
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (fun z : K => g z.val * φ z - g z.val * ψ z) =
        fun z : K => g z.val * (φ - ψ) z := by
      ext z
      rw [ContinuousMap.sub_apply, mul_sub]
    calc
      ‖(∫ z : K, g z.val * φ z ∂μ) - (∫ z : K, g z.val * ψ z ∂μ)‖
        = ‖∫ z : K, (g z.val * φ z - g z.val * ψ z) ∂μ‖ := by
          rw [← integral_sub (hInt φ) (hInt ψ)]
      _ = ‖∫ z : K, g z.val * (φ - ψ) z ∂μ‖ := by
          rw [hsub]
      _ ≤ ∫ z : K, ‖g z.val * (φ - ψ) z‖ ∂μ := by
          apply norm_integral_le_integral_norm
      _ ≤ ∫ z : K, ‖g z.val‖ * ‖φ - ψ‖ ∂μ := by
          refine integral_mono (hInt (φ - ψ)).norm (hgK.norm.mul_const _) fun z => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((φ - ψ).norm_coe_le_norm z) (norm_nonneg _)
      _ = (∫ z : K, ‖g z.val‖ ∂μ) * ‖φ - ψ‖ := by
          rw [integral_mul_const]
  exact hLip.continuous

theorem restrict_to_compact {K : Set Pair} (hK : IsCompact K) (g φ : Pair → ℝ)
    (hs : ∀ z ∉ K, φ z = 0) :
    (∫ z : Pair, g z * φ z) =
      ∫ z : K, g z.val * φ z.val ∂(volume.comap (Subtype.val : K → Pair)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  calc
    (∫ z : Pair, g z * φ z)
      = ∫ z in K, g z * φ z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          rw [hs z hz, mul_zero]).symm
    _ = ∫ z : Pair, g z * φ z ∂((volume.comap (Subtype.val : K → Pair)).map Subtype.val) := by
        rw [map_comap_subtypeVal hKm]
    _ = ∫ z : K, g z.val * φ z.val ∂(volume.comap (Subtype.val : K → Pair)) := by
        rw [(MeasurableEmbedding.subtypeVal hKm).integral_map]

end Kinetic
end
