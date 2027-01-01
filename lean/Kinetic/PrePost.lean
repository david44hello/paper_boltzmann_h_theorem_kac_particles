module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AngularNull
public import Kinetic.SpherePolar
public import Kinetic.SphericalBound
public import Kinetic.PairOffZero

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def reverseCollision (z : Collision) : Collision :=
  ((z.1.1,‖z.1.2‖ • z.2.val),unitDir z.1.2)

theorem reverseCollision_measurable : Measurable reverseCollision := by
  refine Measurable.prodMk ?_ (unitDir_meas.comp (measurable_snd.comp measurable_fst))
  fun_prop

theorem norm_direction_scaled (k : Vel) (σ : Direction) : ‖‖k‖ • σ.val‖ = ‖k‖ := by
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),mem_sphere_zero_iff_norm.mp σ.property,mul_one]

theorem scaled_unitDir {k : Vel} (hk : 0 < ‖k‖) (σ : Direction) :
    unitDir (‖k‖ • σ.val) = σ := by
  apply Subtype.ext
  have h : ‖k‖ • σ.val ≠ 0 := norm_ne_zero_iff.mp ((norm_direction_scaled k σ).trans_ne hk.ne')
  change unitVel (‖k‖ • σ.val) = _
  rw [unitVel,ite_eq_right h,norm_direction_scaled,inv_smul_smul₀ hk.ne']

theorem reverse_angle (z : Collision) : impact (reverseCollision z) = impact z := by
  simp only [impact,reverseCollision,angle,norm_direction_scaled]
  rw [real_inner_smul_left,← real_inner_smul_right,restore_direction,real_inner_comm]

theorem reverse_jump (φ : Density) (z : Collision) :
    jump φ (reverseCollision z) = -jump φ z := by
  simp only [jump,reverseCollision,norm_direction_scaled,restore_direction,neg_sub]

theorem polar_resample (F : Pair → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ z : Pair, ∫⁻ σ : Direction, F (z.1, ‖z.2‖ • σ.val) ∂sphereLaw) =
      ∫⁻ z : Pair, F z := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hm : Measurable (fun p : Pair × Direction => F (p.1.1, ‖p.1.2‖ • p.2.val)) :=
    hf.comp (by fun_prop)
  rw [show (volume : Measure Pair) = (volume : Measure Vel).prod volume from rfl,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun c => spherical_bound (fun k => F (c,k))
    (hf.comp (measurable_const.prodMk measurable_id)) sphere_polar

theorem reverse_lintegral {F : Collision → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (reverseCollision z) ∂collisionLaw) = ∫⁻ z, F z ∂collisionLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hg : Measurable (fun z => F (reverseCollision z)) := hf.comp reverseCollision_measurable
  rw [collisionLaw,lintegral_prod _ hg.aemeasurable,lintegral_prod _ hf.aemeasurable,
    ← polar_resample _ hg.lintegral_prod_right',← polar_resample _ hf.lintegral_prod_right']
  refine lintegral_congr_ae ?_
  filter_upwards [pair_norm_pos] with z hz
  have hm : Measurable (fun p : Direction × Direction =>
      F ((z.1,‖z.2‖ • p.2.val),p.1)) := hf.comp (by fun_prop)
  simp only [reverseCollision,norm_direction_scaled,scaled_unitDir hz]
  exact lintegral_lintegral_swap hm.aemeasurable

theorem reverse_preserving : MeasurePreserving reverseCollision collisionLaw collisionLaw := by
  refine ⟨reverseCollision_measurable,?_⟩
  ext s hs
  have h := reverse_lintegral (show Measurable (s.indicator (1 : Collision → ℝ≥0∞)) from
    measurable_one.indicator hs)
  rw [← lintegral_map (measurable_one.indicator hs) reverseCollision_measurable,
    lintegral_indicator_one hs,lintegral_indicator_one hs] at h
  exact h

end Kinetic
end
