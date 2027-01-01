module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricAngle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

theorem sphere_effective {b : ℝ → ℝ} (hb : Angular b) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ q : Pair, 0 < ‖q.2‖ →
      (∫⁻ σ, ENNReal.ofReal (effective b (q,σ)) ∂sphereLaw) ≤ C := by
  obtain ⟨c,hc,hfin,h⟩ := envelope hb
  refine ⟨angularMoment c 2 + angularMoment c 2, ENNReal.add_lt_top.mpr ⟨hfin,hfin⟩,?_⟩
  intro q hq
  let r := dirMap (LinearIsometryEquiv.neg ℝ)
  let g := fun σ => ENNReal.ofReal (impactCost c (q,σ))
  have hm : Measurable g :=
    ((impactCost_meas hc.1).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he : (∫⁻ σ, g (r σ) ∂sphereLaw) = ∫⁻ σ, g σ ∂sphereLaw :=
    (direction_preserving (LinearIsometryEquiv.neg ℝ)).lintegral_comp hm
  have h₀ : (∫⁻ σ, g σ ∂sphereLaw) = angularMoment c 2 := impactCost_integral hc.1 hc.2.1 hq
  rw [← h₀]
  nth_rw 2 [← he]
  rw [← lintegral_add_left hm]
  apply lintegral_mono_ae
  filter_upwards [angle_regular (k := q.2) (norm_pos_iff.mp hq)] with σ hσ
  exact (ENNReal.ofReal_le_ofReal (h (q,σ) hσ)).trans_eq
    (ENNReal.ofReal_add (impactCost_nonneg _ _) (impactCost_nonneg _ _))

theorem weighted_effective {b : ℝ → ℝ} (hb : Angular b) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : Density, Admissible u →
    (∫⁻ z, ENNReal.ofReal ((1+‖z.1.2‖^2) * incoming u z * effective b z) ∂collisionLaw)
      ≤ pairMoment (binaryDensity u) * C := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨C,hC,ha⟩ := sphere_effective hb
  refine ⟨C,hC,?_⟩
  intro u hu
  let F := fun q : Pair => (1+‖q.2‖^2) * binaryDensity u q
  have hm : Measurable F :=
    (show Measurable (fun q : Pair => 1+‖q.2‖^2) by fun_prop).mul (binary_measurable hu.1)
  have hM : Measurable (fun z : Collision => ENNReal.ofReal
      ((1+‖z.1.2‖^2) * incoming u z * effective b z)) :=
    ((hm.comp measurable_fst).mul (effective_meas hb.1)).ennreal_ofReal
  rw [collisionLaw,lintegral_prod _ hM.aemeasurable,pairMoment,
    ← lintegral_mul_const' _ _ hC.ne]
  apply lintegral_mono_ae
  filter_upwards [pair_norm_pos] with q hq
  have hp : 0 ≤ F q := mul_nonneg (by positivity) (binary_nonneg hu.2.1 _)
  change (∫⁻ σ, ENNReal.ofReal (F q * effective b (q,σ)) ∂sphereLaw) ≤ ENNReal.ofReal (F q) * C
  simp_rw [ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (ha q hq) (by positivity)

end Transport

end Kinetic
end
