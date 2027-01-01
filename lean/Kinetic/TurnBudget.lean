module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnLimits
public import Kinetic.SignedWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace TurnSystem

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T s t : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

def compares (f : Path) (U : Flux) (b : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
    (∫⁻ r, S.A f (τ,r) ∂ν) ≤ (∫⁻ z, cost (power (-a) b) f U τ z ∂collisionLaw) ∧
    (∫⁻ r, S.D f (τ,r) ∂ν) ≤ (∫⁻ z, heat (power (-a) b) f τ z ∂collisionLaw)

theorem active_of_curve (hb : Angular b) (h : CurveB (power (-a) b) f U T)
    (hw : S.compares f U b T) (hs : 0 ≤ s) (ht : t ≤ T) : S.active f s t := by
  apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
  filter_upwards [hw, action_finite_ae hb h] with τ h₁ h₂
  exact h₁.1.trans_lt h₂

private theorem four_scale (x y : ℝ≥0∞) :
    crossRoot x y = crossRoot (x/4) (y/4) * 4 := by
  unfold crossRoot
  rw [← root_scale, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

theorem dissipation_budget (hb : Angular b) (h : CurveB (power (-a) b) f U T)
    (hw : S.compares f U b T) (hc : CrossFinite (power (-a) b) f U T)
    (hs : 0 ≤ s) (ht : t ≤ T) : S.budget f (S.D f) s t := by
  let g (τ) := crossRoot (actionPath (power (-a) b) f U τ) (productionB (power (-a) b) (f τ))
  have hg : Measurable g := ((measurable_avg
    (measurable_cost (γ := -a) hb h.1.2.1 h.2.1)).mul (measurable_avg
      (measurable_heat (γ := -a) hb h.1.2.1))).pow_const _
  have hbound : (∫⁻ τ in Ioc (0:ℝ) T, g τ * 4) < ⊤ := by
    rw [lintegral_mul_const _ hg]
    exact ENNReal.mul_lt_top hc (by norm_num)
  unfold budget
  apply lt_of_le_of_lt _ hbound
  refine le_trans (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc hs ht)
    le_rfl) le_rfl) ?_
  apply lintegral_mono_ae
  filter_upwards [hw] with τ hx
  apply le_trans (ENNReal.rpow_le_rpow (mul_le_mul hx.1 hx.2 bot_le bot_le) (by norm_num : (0:ℝ) ≤ 1/2))
  exact (four_scale _ _).le

theorem motion_budget (hb : Angular b) (h : CurveB (power (-a) b) f U T)
    (hw : S.compares f U b T) (hs : 0 ≤ s) (ht : t ≤ T) : S.budget f S.Q s t := by
  let q := ∫⁻ r, ENNReal.ofReal ((S.ψ r)^2) ∂ν
  let g (τ) := actionPath (power (-a) b) f U τ ^ (1/2:ℝ)
  have hg : Measurable g := (measurable_avg
    (measurable_cost (γ := -a) hb h.1.2.1 h.2.1)).pow_const _
  have hq : (q/4) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
      rw [div_eq_mul_inv]
      exact (ENNReal.mul_lt_top S.moment (by norm_num)).ne)
  have hbound : (∫⁻ τ in Ioc (0:ℝ) T, g τ * ((q/4) ^ (1/2:ℝ) * 4)) < ⊤ := by
    rw [lintegral_mul_const _ hg]
    exact ENNReal.mul_lt_top h.2.2.1 (ENNReal.mul_lt_top hq (by norm_num))
  unfold budget
  apply lt_of_le_of_lt _ hbound
  refine le_trans (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc hs ht)
    le_rfl) le_rfl) ?_
  apply lintegral_mono_ae
  filter_upwards [hw] with τ hx
  refine le_trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right hx.1 (bot_le : 0 ≤ q))
    (by norm_num : (0:ℝ) ≤ 1/2)) ?_
  change crossRoot _ q ≤ _
  rw [four_scale]
  unfold crossRoot
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), mul_assoc]
  exact le_rfl

end TurnSystem

end Kinetic
end
