module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Mixture

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def unitVel (k : Vel) : Vel := if k = 0 then north else ‖k‖⁻¹ • k

theorem unitVel_norm (k : Vel) : ‖unitVel k‖ = 1 := by
  by_cases h : k = 0
  · simp [unitVel,h,north_norm]
  rw [unitVel,ite_eq_right h,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def unitDir (k : Vel) : Direction := ⟨unitVel k, mem_sphere_zero_iff_norm.mpr (unitVel_norm k)⟩

theorem unitDir_meas : Measurable unitDir := by
  have h : Measurable unitVel := Measurable.ite (measurableSet_eq_fun measurable_id
    measurable_const) measurable_const (measurable_id.norm.inv.smul measurable_id)
  exact h.subtype_mk

theorem unitDir_id (σ : Direction) : unitDir σ.val = σ := by
  apply Subtype.ext
  have hn := mem_sphere_zero_iff_norm.mp σ.property
  have he : σ.val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  change unitVel σ.val = σ.val
  simp [unitVel,he,hn]

theorem restore_direction (v : Vel) : ‖v‖ • (unitDir v).val = v := by
  change ‖v‖ • unitVel v = v
  by_cases h : v = 0
  · simp [h]
  rw [unitVel,ite_eq_right h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

theorem unit_dir_map (S : Vel ≃ₗᵢ[ℝ] Vel) {k : Vel} (hk : k ≠ 0) :
    unitDir (S k) = dirMap S (unitDir k) := by
  apply Subtype.ext
  change unitVel (S k) = S (unitVel k)
  have hn : S k ≠ 0 := map_ne_zero_iff S S.injective |>.mpr hk
  simp [unitVel,hn,hk]

theorem angle_unit {k : Vel} (hk : k ≠ 0) (σ : Direction) : angle (unitVel k) σ = angle k σ := by
  rw [angle,angle,unitVel_norm,div_one,unitVel,ite_eq_right hk,real_inner_smul_left,
    div_eq_mul_inv,mul_comm]

theorem angle_meas : Measurable (Function.uncurry angle) := by
  unfold Function.uncurry angle
  fun_prop

theorem AngularMixture.kernel {b : ℝ → ℝ} {μ : Measure ℝ} (h : AngularMixture b μ)
    {k : Vel} (hk : k ≠ 0) {G : Direction → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ r, G (unitDir (spin r k)) ∂spinLaw μ) =
      ∫⁻ σ : Direction, ENNReal.ofReal (b (angle k σ)) * G σ ∂sphereLaw := by
  have he (r : Spin) : unitDir (spin r k) = unitDir (spin r (unitVel k)) := by
    rw [unit_dir_map _ hk, unit_dir_map _
      (norm_ne_zero_iff.mp ((unitVel_norm k).trans_ne one_ne_zero))]
    exact congrArg _ (unitDir_id (unitDir k)).symm
  have hm : Measurable (fun v : Vel => G (unitDir v)) := hg.comp unitDir_meas
  refine Eq.trans (lintegral_congr fun r => congrArg G (he r)) ?_
  simpa only [angle_unit hk,unitDir_id] using h.law (unitVel_norm k) hm

def spinCollision (p : Spin × Pair) : Collision :=
  (p.2, unitDir (spin p.1 p.2.2))

def impact (z : Collision) := angle z.1.2 z.2
def baseRate (b : ℝ → ℝ) (z : Collision) := b (impact z)

set_option maxHeartbeats 800000 in
theorem spinCollision_meas : Measurable spinCollision := by
  unfold spinCollision
  refine measurable_snd.prodMk ?_
  refine unitDir_meas.comp (f := fun p : Spin × Pair => spin p.1 p.2.2) ?_
  exact spin_measurable.comp (show Measurable (fun p : Spin × Pair => (p.1,p.2.2)) by fun_prop)

theorem impact_meas : Measurable impact := by
  unfold impact angle
  fun_prop

theorem impact_restored (r : Spin) (k : Vel) :
    ‖k‖ • (unitDir (spin r k)).val = spin r k := by
  simpa only [LinearIsometryEquiv.norm_map] using restore_direction (spin r k)

theorem spin_jump (φ : Density) (p : Spin × Pair) :
    jump φ (spinCollision p) =
      pairTest φ p.2.1 (spin p.1 p.2.2) - pairTest φ p.2.1 p.2.2 := by
  simp only [jump,spinCollision,impact_restored]

theorem spin_outgoing (f : Density) (p : Spin × Pair) :
    outgoing f (spinCollision p) = pairValue f p.2.1 (spin p.1 p.2.2) := by
  simp only [outgoing,spinCollision,impact_restored]

theorem AngularMixture.integrate {b : ℝ → ℝ} {μ : Measure ℝ} (h : AngularMixture b μ)
    {F : Collision → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F (spinCollision p) ∂(spinLaw μ).prod volume) =
      ∫⁻ z, ENNReal.ofReal (baseRate b z) * F z ∂collisionLaw := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  letI := h.finite
  have hb : Measurable (baseRate b) := h.base.meas.comp impact_meas
  unfold collisionLaw
  rw [lintegral_prod_symm (fun p => F (spinCollision p)) (hf.comp spinCollision_meas).aemeasurable,
    lintegral_prod (fun z => ENNReal.ofReal (baseRate b z) * F z)
      (hb.ennreal_ofReal.mul hf).aemeasurable]
  refine lintegral_congr_ae ?_
  have hn : ∀ᵐ z : Pair, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae
    (show ∀ᵐ k : Vel, k ≠ 0 by simp [ae_iff])
  filter_upwards [hn] with z hz
  exact h.kernel hz (show Measurable (fun σ => F (z,σ)) from
    hf.comp (measurable_const.prodMk measurable_id))

end Kinetic
end
