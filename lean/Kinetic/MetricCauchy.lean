module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricDual
public import Kinetic.AbsoluteWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ : ℝ} {b : ℝ → ℝ} {g : Path} {U : Flux} {φ : Density}

theorem point_cauchy {u w : ℝ} (j : ℝ) (hw : 0 ≤ w) (h : quadratic u w < ⊤) :
    ENNReal.ofReal |u*j| ≤ (quadratic u w * ENNReal.ofReal (w * j^2))^(1/2:ℝ) := by
  by_cases hu : u = 0
  · simp [hu]
  have hp : 0 < w := hw.lt_of_ne fun hz => by simp [quadratic,hu,hz.symm] at h
  have hs (x : ℝ≥0∞) : (x^2)^(1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [← hs (ENNReal.ofReal _)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [quadratic_pos_formula hp,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
    ← ENNReal.ofReal_mul (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ hp.ne']

def dualSize (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) :=
  ((∫⁻ z, ENNReal.ofReal (dual γ b φ u z) ∂collisionLaw) / 4)^(1/2:ℝ)

theorem cauchy_slice (hb : Angular b) (hm : Measurable (Function.uncurry g))
    (hv : Measurable (Function.uncurry U)) (hφ : IsTest φ) {τ : ℝ}
    (hp : Admissible (g τ)) (hc : (∫⁻ z, cost (power γ b) g U τ z ∂collisionLaw) < ⊤) :
    (∫⁻ z, ENNReal.ofReal |tested U φ (τ,z)| ∂collisionLaw) / 4 ≤
      lengthRate (power γ b) g U τ * dualSize γ b φ (g τ) := by
  let A := cost (power γ b) g U τ
  let D := fun z => ENNReal.ofReal (dual γ b φ (g τ) z)
  have ha : Measurable A := input_slice (measurable_cost hb hm hv) τ
  have hd : Measurable D := ((scaled_meas hb.1 hφ γ).mul
    (mean_measurable (incoming_meas hp.1) (outgoing_meas hp.1))).ennreal_ofReal
  have he : ∀ᵐ z ∂collisionLaw, ENNReal.ofReal |tested U φ (τ,z)| ≤ (A z * D z)^(1/2:ℝ) := by
    filter_upwards [ae_lt_top ha hc.ne] with z hz
    have hh : 0 ≤ mobility (power γ b) g τ z :=
      mul_nonneg (rate_nonneg _ _ _) (mean_nonneg
        (mul_nonneg (hp.2.1 _) (hp.2.1 _)) (mul_nonneg (hp.2.1 _) (hp.2.1 _)))
    have ed : D z = ENNReal.ofReal (mobility (power γ b) g τ z * jump φ z^2) := by
      unfold D dual scaledJump mobility
      congr 1
      ring
    rw [ed]
    exact point_cauchy (u := U τ z) _ hh hz
  refine (ENNReal.div_le_div_right ((lintegral_mono_ae he).trans
    (root_product_lintegral ha hd)) 4).trans_eq ?_
  rw [root_scale,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  rfl

end Transport

end Kinetic
end
