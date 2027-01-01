module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauCommutation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def scalarField (a : ℝ) (F U : Pair → ℝ) :=
  actionField (LinearIsometryEquiv.refl ℝ Vel) (radialPower a) F U

def scalarWork (H G U : Pair → ℝ) (z : Pair) := U z * (G z / H z)

theorem scalarField_nonneg (a : ℝ) (F U : Pair → ℝ) (z : Pair) : 0 ≤ scalarField a F U z :=
  ENNReal.toReal_nonneg

theorem scalarField_formula (a : ℝ) (F U : Pair → ℝ) {z : Pair} (hz : 0 < ‖z.2‖) :
    scalarField a F U z = ‖z.2‖^a * (quadratic (U z) (F z)).toReal := by
  change (quadratic (U z) (radialPower a z.2 * logMean (F z) (F z))).toReal = _
  simp only [logMean,ite_true,quadratic_weight hz,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hz.le _)]

theorem scalarField_integral {a : ℝ} {F U : Pair → ℝ}
    (hm : Measurable F) (hU : Measurable U) (ha : scalarAction a F U < ⊤) :
    Integrable (scalarField a F U) ∧ (∫ z, scalarField a F U z) = (scalarAction a F U).toReal := by
  obtain ⟨ht,hi⟩ := real_action hm hU (radialPower_weight a).1 ha
  exact ⟨hi,integral_toReal (measurable_actionDensity hm hU (radialPower_weight a).1 _).aemeasurable ht⟩

theorem scalarField_zero {a : ℝ} {F U : Pair → ℝ}
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U) (ha : scalarAction a F U < ⊤) :
    ∀ᵐ z, (scalarField a F U z = 0 → U z = 0) ∧ (F z = 0 → U z = 0) := by
  filter_upwards [(real_action hm hU (radialPower_weight a).1 ha).1,pair_norm_pos] with z hz hk
  have hu : U z ^ 2 = radialPower a z.2 * F z * scalarField a F U z := by
    have he : localMean (LinearIsometryEquiv.refl ℝ Vel) F z = F z := by
      change logMean (F z) (F z) = _
      simp [logMean]
    have ht := quadratic_finite_sq
      (mul_nonneg ((radialPower_weight a).pos hk).le
        (show 0 ≤ localMean (LinearIsometryEquiv.refl ℝ Vel) F z from he.symm ▸ hp z)) hz
    exact ht.trans (by nth_rw 1 [he]; rfl)
  constructor <;> intro he <;> apply sq_eq_zero_iff.mp <;> rw [hu,he] <;> simp

theorem scalarWork_square (a : ℝ) (F H G U : Pair → ℝ) {z : Pair} (hk : 0 < ‖z.2‖)
    (hf : 0 < F z) (h : F z ≤ H z) :
    (scalarWork H G U z)^2 ≤ scalarField a F U z * scalarField (-a) H G z := by
  have hh := hf.trans_le h
  rw [scalarField_formula a F U hk, scalarField_formula (-a) H G hk,
    quadratic_pos_formula hf, quadratic_pos_formula hh,
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hf.le),
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hh.le), Real.rpow_neg hk.le,scalarWork]
  have hw := Real.rpow_pos_of_pos hk a
  field_simp
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem scalar_work_cs {a : ℝ} {F H G U : Pair → ℝ}
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    (hmH : Measurable H) (hG : Measurable G) (h : ∀ z, F z ≤ H z)
    (ha : scalarAction a F U < ⊤) (hd : scalarAction (-a) H G < ⊤) :
    Integrable (scalarWork H G U) ∧
    (∫ z, |scalarWork H G U z|)^2 ≤ (scalarAction a F U).toReal * (scalarAction (-a) H G).toReal := by
  obtain ⟨hi,hi'⟩ := scalarField_integral hm hU ha
  obtain ⟨hj,hj'⟩ := scalarField_integral hmH hG hd
  rw [← hi',← hj']
  refine weak_change_integrable hi hj (ae_of_all _ (scalarField_nonneg _ _ _))
    (ae_of_all _ (scalarField_nonneg _ _ _)) (hU.mul (hG.div hmH)).aestronglyMeasurable ?_
  filter_upwards [pair_norm_pos,scalarField_zero hm hp hU ha] with z hz hu
  rcases (hp z).eq_or_lt with he|he
  · rw [scalarWork,hu.2 he.symm,zero_mul,zero_pow two_ne_zero]
    exact mul_nonneg (scalarField_nonneg _ _ _ _) (scalarField_nonneg _ _ _ _)
  exact scalarWork_square a F H G U hz he (h z)

end Kinetic
end
