module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ImpactTests
public import Kinetic.FoldCosts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def deflection (z : Collision) := min (impact z) (Real.pi - impact z)
def effective (b : ℝ → ℝ) (z : Collision) := max 0 (b (impact z)) * deflection z ^ 2

theorem deflection_nn (z : Collision) : 0 ≤ deflection z :=
  le_min (Real.arccos_nonneg _) (sub_nonneg.mpr (Real.arccos_le_pi _))

theorem effective_meas {b : ℝ → ℝ} (hm : Measurable b) : Measurable (effective b) :=
  (measurable_const.max (hm.comp impact_meas)).mul
    ((impact_meas.min (measurable_const.sub impact_meas)).pow_const (2:ℕ))

theorem effective_nn (b : ℝ → ℝ) (z : Collision) : 0 ≤ effective b z :=
  mul_nonneg (le_max_left ..) (sq_nonneg _)

theorem comparable_finite {b : ℝ → ℝ} (hc : ComparableAngular b) : angularMoment b 2 < ⊤ := by
  obtain ⟨b₀,C,h₀,hC,h⟩ := choose_base hc
  have hp := zero_le_one.trans hC
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) h₀.moment)
  rw [angularMoment, angularMoment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [← ENNReal.ofReal_mul hp]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_right (h _ hθ).2
    (mul_nonneg (Real.rpow_nonneg hθ.1.le (2:ℝ))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  linarith only [hh]

theorem envelope {b : ℝ → ℝ} (hb : Angular b) :
    ∃ c, Angular c ∧ angularMoment c 2 < ⊤ ∧ ∀ z : Collision, goodAngle (impact z) →
      effective b z ≤ impactCost c z + impactCost c (reverseOut z) := by
  rcases hb.2.2 with h|h
  · refine ⟨b,hb,comparable_finite h,fun z _ => ?_⟩
    refine le_trans ?_ (le_add_of_nonneg_right (impactCost_nonneg _ _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (deflection_nn z)
      (min_le_left ..) 2) (le_max_left ..)
  refine ⟨folded b,⟨folded_meas hb.1,fun _ h => folded_nonneg hb h,Or.inl h⟩,
    comparable_finite h,?_⟩
  intro z hz
  have hp := hb.2.1 _ hz.1
  have hq := hb.2.1 (Real.pi-impact z) ⟨by linarith [hz.1.2],by linarith [hz.1.1]⟩
  simp only [effective,impactCost,impact_reverse,deflection,max_eq_right hp]
  by_cases hθ : impact z ≤ Real.pi/2
  · rw [min_eq_left (by linarith)]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (le_max_left ..) (sq_nonneg _)))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [folded,ite_eq_left hθ]
    exact (le_add_of_nonneg_right hq).trans (le_max_right ..)
  · rw [min_eq_right (by linarith)]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (le_max_left ..) (sq_nonneg _)))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [folded,ite_eq_left (by linarith : Real.pi-impact z ≤ Real.pi/2),sub_sub_cancel]
    exact (le_add_of_nonneg_left hq).trans (le_max_right ..)

end Transport

end Kinetic
end
