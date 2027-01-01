module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ R D : ℝ} {u : Density}

def lossBound (γ D M E : ℝ) := avgConstant γ * M * (D^2 * M + D^γ * E)

theorem raw_loss (γ : ℝ) (u φ : Density) (v w : Vel) (σ : Direction) :
    loss γ u φ (raw.symm (v,w,σ)) = φ v * u v * (‖v-w‖^γ * u w) := by
  have he : probe φ (raw.symm (v,w,σ)) = φ v := by
    change φ (velocities (centerRelative (v,w))).1 = _
    rw [velocities_inverse]
  rw [loss,he,raw_incoming]
  change φ v * (‖v-w‖^γ * (u v * u w)) = _
  ring

private theorem first_bound (hl : -2 < γ) (hu : γ < 0) (hr : 0 ≤ R) (hd : 1 ≤ D)
    (hm : Measurable u) (hn : ∀ v, 0 ≤ u v) (hi : Integrable u) (hs : Matter.radial u)
    {v : Vel} (hv : v ≠ 0) :
    (∫⁻ w : Vel, ∫⁻ σ, ENNReal.ofReal (loss γ u (cap R) (raw.symm (v,w,σ))) ∂sphereLaw) ≤
    ENNReal.ofReal (avgConstant γ * mass u * (D^2 * u v + D^γ * (cap R v * u v))) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hb := mul_nonneg (cap_nonneg hr v) (hn v)
  simp only [raw_loss,lintegral_const,sphere_univ,mul_one]
  simp_rw [ENNReal.ofReal_mul hb]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (frequency_bound hl hu hm hn hi hs hv)
    (show 0 ≤ ENNReal.ofReal (cap R v * u v) by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul hb]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (cap_power hl hu hr hd hv)
    (mul_nonneg (mul_nonneg (avg_nonneg γ) (integral_nonneg (μ := volume) hn)) (hn v))
  unfold mass
  linarith only [h]

theorem weighted_loss (hl : -2 < γ) (hu : γ < 0) (hr : 0 ≤ R) (hd : 1 ≤ D)
    (hm : Measurable u) (hn : ∀ v, 0 ≤ u v) (hi : Integrable u) (hs : Matter.radial u) :
    Integrable (loss γ u (cap R)) collisionLaw ∧
    (∫ z, loss γ u (cap R) z ∂collisionLaw) ≤ lossBound γ D (mass u) (clipped R u) := by
  have hM := loss_meas (cap_meas R) hm γ
  have hp := ae_of_all collisionLaw (loss_nonneg (cap_nonneg hr) hn γ)
  have hN : 0 ≤ mass u := integral_nonneg hn
  have hc : 0 ≤ clipped R u := integral_nonneg fun x => mul_nonneg (cap_nonneg hr x) (hn x)
  have ha := avg_nonneg γ
  have hD := zero_lt_one.trans_le hd
  have hB : 0 ≤ lossBound γ D (mass u) (clipped R u) := by unfold lossBound; positivity
  have H : (∫⁻ z, ENNReal.ofReal (loss γ u (cap R) z) ∂collisionLaw) ≤
      ENNReal.ofReal (lossBound γ D (mass u) (clipped R u)) := by
    rw [raw_lintegral hM.ennreal_ofReal]
    have hj := cap_int hr hi
    let F (v : Vel) := avgConstant γ * mass u * (D^2 * u v + D^γ * (cap R v * u v))
    have hF : Integrable F := ((hi.const_mul (D^2)).add (hj.const_mul (D^γ))).const_mul _
    have hFp (v : Vel) : 0 ≤ F v := by
      have := cap_nonneg hr v
      have := hn v
      unfold F
      positivity
    have he : lossBound γ D (mass u) (clipped R u) = ∫ v, F v := by
      unfold F
      rw [integral_const_mul,integral_add (hi.const_mul _) (hj.const_mul _),
        integral_const_mul,integral_const_mul]
      rfl
    rw [he,ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hFp)]
    apply lintegral_mono_ae
    filter_upwards [show ∀ᵐ v : Vel, v ≠ 0 by simp [ae_iff]] with v hv
    exact first_bound hl hu hr hd hm hn hi hs hv
  have H' : Integrable (loss γ u (cap R)) collisionLaw :=
    ⟨hM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal H' hp] at H
  exact ⟨H',(ENNReal.ofReal_le_ofReal_iff hB).mp H⟩

end Radial

end Kinetic
end
