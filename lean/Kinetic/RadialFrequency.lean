module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialAngle
public import Kinetic.RadialCoordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

theorem rotate_ae {g : Density} (hr : Matter.radial g) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    ∀ᵐ v, g (R v) = g v := by
  obtain ⟨u,hu⟩ := hr
  filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae hu,hu] with v h₁ h₂
  rw [h₁,h₂,R.norm_map]

set_option maxHeartbeats 320000 in
theorem frequency_bound {γ : ℝ} (hl : -2 < γ) (hu : γ < 0) {g : Density}
    (hm : Measurable g) (hn : ∀ x, 0 ≤ g x) (hi : Integrable g) (hr : Matter.radial g)
    {v : Vel} (hv : v ≠ 0) :
    (∫⁻ w, ENNReal.ofReal (‖v - w‖^γ * g w)) ≤
      ENNReal.ofReal (‖v‖^γ * avgConstant γ * mass g) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let F (σ : Direction) (w : Vel) :=
    ENNReal.ofReal (‖w - ‖v‖ • σ.val‖^γ * g w)
  have hF : Measurable (Function.uncurry F) := by
    exact (((show Measurable (fun p : Direction × Vel => ‖p.2 - ‖v‖ • p.1.val‖^γ)
      by fun_prop).mul (hm.comp measurable_snd))).ennreal_ofReal
  have he (σ : Direction) : (∫⁻ w, F σ w) = ∫⁻ w, ENNReal.ofReal (‖v - w‖^γ * g w) := by
    obtain ⟨R,hR⟩ : ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R v = ‖v‖ • σ.val :=
      ⟨_,Submodule.reflection_sub (norm_direction_scaled v σ).symm⟩
    have heq := R.measurePreserving.map_eq
    have hfm : Measurable (F σ) := slice_measurable (g := F) hF σ
    calc
      _ = ∫⁻ w, F σ (R w) := by
        rw [← lintegral_map hfm R.continuous.measurable, heq]
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [rotate_ae hr R] with w hw
        dsimp only [F]
        rw [← hR, ← map_sub, R.norm_map,hw,norm_sub_rev]
  have hh : (∫⁻ σ, (∫⁻ w, F σ w) ∂sphereLaw) = ∫⁻ w, ENNReal.ofReal (‖v - w‖^γ * g w) := by
    simp_rw [he]
    simp
  rw [← hh, lintegral_lintegral_swap hF.aemeasurable, ENNReal.ofReal_mul
    (mul_nonneg (by positivity) (avg_nonneg _)),mass,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mean_power hl hu w hv) (show 0 ≤ ENNReal.ofReal (g w) by positivity))
  unfold F
  simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) γ)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

end Radial

end Kinetic
end
