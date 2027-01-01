module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationWork
public import Kinetic.FarControl

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mean_mono_positive {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 < X) (hY : 0 < Y) (h₁ : x ≤ X) (h₂ : y ≤ Y) :
    logMean x y ≤ logMean X Y := by
  obtain ⟨A, B, h, hu⟩ := mean_support hX hY
  have ha : 0 ≤ A := by simpa [logMean] using hu 1 0 zero_le_one le_rfl
  have hb : 0 ≤ B := by simpa [logMean] using hu 0 1 le_rfl zero_le_one
  rw [h]
  exact (hu x y hx hy).trans (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
    (mul_le_mul_of_nonneg_left h₂ hb))

theorem work_perturb_square {x y X Y b u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 < X) (hY : 0 < Y) (h₁ : x ≤ X) (h₂ : y ≤ Y) (hb : 0 ≤ b)
    (hf : quadratic u (b*logMean x y) < ⊤) :
    (u * Real.log (Y/X))^2 ≤
      (quadratic u (b*logMean x y)).toReal * (diss b X Y).toReal := by
  have he := quadratic_finite_sq (mul_nonneg hb (mean_nonneg hx hy)) hf
  have hm := mul_le_mul_of_nonneg_left (mean_mono_positive hx hy hX hY h₁ h₂) hb
  rw [mul_pow, he, diss_real_log_square hb hX.le hY.le, mul_comm (b * logMean x y), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) ENNReal.toReal_nonneg

theorem dissipField_integrable {G : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} {w : Vel → ℝ}
    (hg : Measurable G) (hw : Measurable w) (hd : rotD R w G < ⊤) :
    Integrable (dissipField R w G) ∧ (∫ z, dissipField R w G z) = (rotD R w G).toReal := by
  have h := measurable_diss (hw.comp measurable_snd) hg (hg.comp (turn_preserves R).measurable)
  exact ⟨integrable_toReal_of_lintegral_ne_top h.aemeasurable hd.ne,
    integral_toReal h.aemeasurable (ae_lt_top h hd.ne)⟩

theorem work_perturb_bound {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    {F G U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} (hf : Measurable F) (hg : Measurable G)
    (hU : Measurable U) (hp : ∀ z, 0 ≤ F z) (hq : ∀ z, 0 < G z) (hle : ∀ z, F z ≤ G z)
    (ha : rotA R w F U < ⊤) (hd : rotD R w G < ⊤) :
    (∀ᵐ z, (rotationPairing R G U z)^2 ≤ actionField R w F U z * dissipField R w G z) ∧
    Integrable (rotationPairing R G U) ∧
    (∫ z, |rotationPairing R G U z|)^2 ≤ (rotA R w F U).toReal * (rotD R w G).toReal := by
  obtain ⟨ht, hi⟩ := real_action hf hU hw.measurable ha
  obtain ⟨hj, eq⟩ := dissipField_integrable hg hw.measurable hd
  have hm := measurable_actionDensity hf hU hw.measurable R
  have he : (∫ z, actionField R w F U z) = (rotA R w F U).toReal :=
    integral_toReal hm.aemeasurable ht
  have hs : ∀ᵐ z, (rotationPairing R G U z)^2 ≤
      actionField R w F U z * dissipField R w G z := by
    filter_upwards [ht, pair_norm_pos] with z hz hk
    exact work_perturb_square (hp z) (hp _) (hq z) (hq _) (hle _) (hle _) (hw.pos hk).le hz
  have hu : Measurable (rotationPairing R G U) :=
    hU.mul (((hg.comp (turn_preserves R).measurable).div hg).log)
  refine ⟨hs, ?_⟩
  rw [← he, ← eq]
  exact weak_change_integrable hi hj (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hu.aestronglyMeasurable hs

end Kinetic
end
