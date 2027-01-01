module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricCauchy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {g : Path} {U : Flux} {φ : Density}
    {C : ℝ≥0∞} {s t : ℝ}

def variation (φ x y : Density) := ENNReal.ofReal |∫ v, φ v * (y v - x v)|

theorem abs_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} (G : X → ℝ) :
    ENNReal.ofReal |∫ x, G x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |G x| ∂μ := by
  simp only [← Real.enorm_eq_ofReal_abs]
  exact enorm_integral_le_lintegral_enorm _

theorem variation_curve (hb : Angular b) (h : CurveB (power γ b) g U T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hφ : IsTest φ)
    (hC : C < ⊤) (hv : ∀ τ ∈ Ioc s t, dualSize γ b φ (g τ) ≤ C) :
    variation φ (g s) (g t) ≤ total (lengthRate (power γ b) g U) s t * C := by
  have he := (h.2.2.2 s t hs hst ht φ hφ).2
  let F := fun τ => ∫ z, tested U φ (τ,z) ∂collisionLaw
  rw [variation,he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4),ENNReal.ofReal_ofNat]
  refine (ENNReal.div_le_div_right (abs_integral_le (μ := volume.restrict (Ioc s t)) F) 4).trans ?_
  rw [div_eq_mul_inv,← lintegral_mul_const' _ _ (by finiteness), total,
    ← lintegral_mul_const' _ _ hC.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs ht) (action_finite_ae hb h)] with τ hτ ha
  have hp := (h.1.2.2.1 τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩)
  have hh := cauchy_slice hb h.1.2.1 h.2.1 hφ hp ha
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left (hv τ hτ) (by positivity)))
  exact (div_eq_mul_inv _ _).symm.trans_le
    (ENNReal.div_le_div_right (abs_integral_le (μ := collisionLaw)
      (fun z => tested U φ (τ,z))) _)

theorem bounded_dualSize (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (E : ℝ) (hφ : IsTest φ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ u, InBall E u → dualSize γ b φ u ≤ C := by
  obtain ⟨C,hC,h⟩ := dual_bound hl hu hb E hφ
  let M := (C / 4) ^ (1/2:ℝ)
  have hM : M < ⊤ := by unfold M; finiteness
  refine ⟨M+1,by positivity,ENNReal.add_lt_top.mpr ⟨hM,ENNReal.one_lt_top⟩,?_⟩
  intro u h'
  exact (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (h u h') 4)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_add_of_nonneg_right (by positivity))

end Transport

end Kinetic
end
