module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialCoordinates
public import Kinetic.RadialSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {f g : Density}

theorem angular_unit : Angular (fun _ => 1) := by
  refine ⟨measurable_const, fun _ _ => zero_le_one, Or.inl ⟨fun _ => 1, 1, le_rfl,
    fun _ _ _ _ _ => le_rfl, ?_, fun _ _ => by norm_num⟩⟩
  have hi : IntegrableOn (fun θ : ℝ => 1 * θ ^ (2:ℝ) * Real.sin θ / 2) (Ioo 0 Real.pi) := by
    simp only [Real.rpow_two]
    exact (show Continuous (fun θ : ℝ => 1 * θ ^ 2 * Real.sin θ / 2) by
      fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ θ ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ 1 * θ ^ (2:ℝ) * Real.sin θ / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have := hθ.1
    positivity
  exact (hasFiniteIntegral_iff_ofReal hn).mp hi.2

theorem rate_one (γ : ℝ) (z : Collision) :
    rateAt (power γ (fun _ => 1)) z = ‖z.1.2‖^γ := by
  simp [rateAt,power]

theorem diss_match (x y : ℝ) : Matter.diss x y = diss 1 x y := by
  simp only [Matter.diss, diss, one_ne_zero, false_or, one_mul]
  split_ifs with he hz
  · rfl
  · rfl
  obtain ⟨hx,hy⟩ := not_or.mp hz
  rw [Real.log_div hy hx,Real.log_div hx hy]
  congr 1
  ring

theorem production_congr (γ : ℝ) (h : f =ᵐ[volume] g) :
    productionB (power γ (fun _ => 1)) f = productionB (power γ (fun _ => 1)) g := by
  unfold productionB
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [collision_congr h] with z hz
  rw [hz.1,hz.2]

theorem diss_convert (γ : ℝ) (hm : Measurable g) (h : f =ᵐ[volume] g) :
    productionB (power γ (fun _ => 1)) g = Matter.dissipation (Matter.power γ) f := by
  have hd := measurable_diss (show Measurable (fun z : Collision => ‖z.1.2‖^γ) by fun_prop)
    (incoming_meas hm) (outgoing_meas hm)
  simp only [productionB,rate_one,Matter.dissipation]
  rw [raw_lintegral hd]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [raw_congr h] with v hv
  apply lintegral_congr_ae
  filter_upwards [hv] with w hw
  apply lintegral_congr_ae
  filter_upwards [hw] with σ hσ
  rw [raw_incoming,raw_outgoing,hσ.1,hσ.2,diss_match,
    diss_scaled (show 0 ≤ Matter.power γ v w σ from Real.rpow_nonneg (norm_nonneg _) _),mul_one]
  rfl

theorem Q_congr (γ : ℝ) (h : f =ᵐ[volume] g) :
    Matter.Q (Matter.power γ) f =ᵐ[volume] Matter.Q (Matter.power γ) g := by
  filter_upwards [raw_congr h] with v hv
  have he (b : Bool) :
      Matter.collision (Matter.power γ) f b v = Matter.collision (Matter.power γ) g b v := by
    apply lintegral_congr_ae
    filter_upwards [hv] with w hw
    apply lintegral_congr_ae
    filter_upwards [hw] with σ hσ
    rw [hσ.1,hσ.2]
  rw [Matter.Q,Matter.Q,he,he]

end Radial

end Kinetic
end
