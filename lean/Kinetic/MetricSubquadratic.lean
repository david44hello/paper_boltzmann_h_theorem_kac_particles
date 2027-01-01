module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricAngularCont
public import Kinetic.MetricGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ : ℝ} {b : ℝ → ℝ} {φ : Density} {F : Collision → ℝ}

def relSquare (q : Pair) := ‖q.2‖^2

theorem angularTest_bound {A C D : ℝ} {q : Pair}
    (hA : 0 ≤ A) (h : ∀ z, |F z| ≤ A)
    (hc : Integrable (fun σ => effective b (q,σ)) sphereLaw ∧
      (∫ σ, effective b (q,σ) ∂sphereLaw) ≤ C)
    (hD : 0 ≤ D) (hd : ∀ σ, scaledJump γ b φ (q,σ) ≤ D * effective b (q,σ)) :
    |angularTest γ b φ F q| ≤ A * D * C := by
  rw [← Real.norm_eq_abs,angularTest]
  refine (norm_integral_le_of_norm_le (hc.1.const_mul (A*D)) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hA hD)
  filter_upwards with σ
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (scaled_nn _ _ _ _),mul_assoc]
  exact mul_le_mul (h _) (hd σ) (scaled_nn _ _ _ _) hA

theorem angular_subgrowth (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (hF : Probe F) : Subgrowth relSquare (angularTest γ b φ F) := by
  obtain ⟨A,hA,h⟩ := hF.bd
  obtain ⟨M,hM,hd,hg⟩ := compact_test_bound hφ
  obtain ⟨C,hC,hc⟩ := effective_integrals hb
  intro δ hδ
  have hp : Tendsto (fun t : ℝ => t ^ γ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hu)
  have hlim : Tendsto (fun t : ℝ => A * (t ^ γ * M^2) * C) atTop (𝓝 0) := by
    simpa using ((hp.mul_const (M^2)).const_mul A).mul_const C
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨A * (M^2 * (1+R^2)) * C,?_⟩
  intro q
  rcases le_total ‖q.2‖ R with hr | hr
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg hδ.le (sq_nonneg _)))
    refine (angularTest_bound hA h (hc q) (by positivity : 0 ≤ M^2 * (1+‖q.2‖^2))
      (fun σ => scaled_jump_bound hφ hM hd hg hl hu b (q,σ))).trans ?_
    gcongr
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (angularTest_bound hA h (hc q) (by positivity : 0 ≤ ‖q.2‖^γ * M^2 * ‖q.2‖^2)
      (fun σ => far_jump hφ hM hd γ b (q,σ))).trans ?_
    unfold relSquare
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (le_of_lt (hR _ hr)) (sq_nonneg ‖q.2‖))
    ring

end Transport

end Kinetic
end
