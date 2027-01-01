module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem quadratic_landau_scale (a u w : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal a⁻¹ * quadratic (a * u) w =
      ENNReal.ofReal a * quadratic u w := by
  by_cases ha0 : a = 0
  · simp [ha0]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases hu : u = 0
  · simp [hu, quadratic]
  have hau : a * u ≠ 0 := mul_ne_zero ha0 hu
  by_cases hw : w = 0
  · have h₁ : ENNReal.ofReal a ≠ 0 :=
      (ENNReal.ofReal_pos.mpr ha').ne'
    have h₂ : ENNReal.ofReal a⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha')).ne'
    simp only [quadratic, if_neg hau, if_neg hu, if_pos hw,
      ENNReal.mul_top h₁, ENNReal.mul_top h₂]
  · simp only [quadratic, if_neg hau, if_neg hu, if_neg hw]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha),
      ← ENNReal.ofReal_mul ha]
    congr 1
    field_simp <;> ring

theorem natural_landau_action (γ : ℝ) (g : Density) (G : VectorField) :
    actionL γ g (fun z => (-(‖z.2‖ ^ γ)) • G z) = productionWith γ g G := by
  unfold actionL productionWith
  apply congrArg (fun x : ℝ≥0∞ => 2 * x)
  apply lintegral_congr_ae
  filter_upwards with z
  have ha : 0 ≤ ‖z.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  simp only [Real.rpow_neg (norm_nonneg z.2), norm_smul, norm_neg,
    Real.norm_of_nonneg ha]
  exact quadratic_landau_scale _ _ _ ha

end Kinetic
end
