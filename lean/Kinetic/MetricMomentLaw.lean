module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricBinary
public import Kinetic.MetricSubquadratic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {E : ℝ} {u : Density}

theorem binary_integral (h : InBall E u) (F : Pair → ℝ) :
    ∫ q, F q ∂(binaryLaw h : Measure Pair) = ∫ q, F q * binaryDensity u q := by
  rw [binaryLaw_eq,integral_withDensity_eq_integral_toReal_smul
    (binary_measurable h.1.1).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (binary_nonneg h.1.2.1 _),smul_eq_mul,mul_comm]

theorem relSquare_bound (h : InBall E u) :
    Integrable relSquare (binaryLaw h : Measure Pair) ∧
    (∫ q, relSquare q ∂(binaryLaw h : Measure Pair)) ≤ 4*|E| + 1 := by
  have hi := (binary_moment h.1).1
  constructor
  · rw [binaryLaw_eq,integrable_withDensity_iff (binary_measurable h.1.1).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (binary_nonneg h.1.2.1 _)]
    exact hi
  rw [binary_integral h]
  obtain ⟨hj,he⟩ := binary_energy h.1
  refine (integral_mono hi (hj.const_mul 2) ?_).trans ?_
  · intro q
    dsimp only [pairEnergy]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖q.1‖])
      (binary_nonneg h.1.2.1 _)
  · rw [integral_const_mul,he,h.2.1]
    linarith [h.2.2,le_abs_self E]

theorem pair_test_limit {γ : ℝ} {b : ℝ → ℝ} {φ : Density} {F : Collision → ℝ}
    {x : ℕ → Density} {hx : ∀ i, InBall E (x i)} {h : InBall E u}
    (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (hF : Probe F) (hn : Tendsto (fun i => law (hx i)) atTop (𝓝 (law h))) :
    Tendsto (fun i => ∫ q, angularTest γ b φ F q * binaryDensity (x i) q)
      atTop (𝓝 (∫ q, angularTest γ b φ F q * binaryDensity u q)) := by
  have hc : ∀ᵐ q ∂(binaryLaw h : Measure Pair), ContinuousAt (angularTest γ b φ F) q := by
    rw [binaryLaw_eq]
    exact ((pair_norm_pos.filter_mono (Measure.ae_mono' (withDensity_absolutelyContinuous _ _))).mono
      fun q hq => angularTest_cont hl hu hb hφ hF (norm_pos_iff.mp hq))
  have ht := tendsto_subgrowth (binaryLaw_tendsto hn)
    (angularTest_meas hb hφ hF.meas γ) hc (angular_subgrowth hl hu hb hφ hF)
    (show Continuous relSquare by unfold relSquare; fun_prop)
    (fun _ => sq_nonneg _) (fun i => (relSquare_bound (hx i)).1)
    (relSquare_bound h).1 (by positivity : 0 < 4 * |E| + 1)
    (fun i => (relSquare_bound (hx i)).2)
  simpa only [binary_integral] using ht

end Transport

end Kinetic
end
