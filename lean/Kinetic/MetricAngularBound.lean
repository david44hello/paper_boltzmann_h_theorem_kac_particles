module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {b : ℝ → ℝ} {φ : Density} {M γ : ℝ}

theorem effective_integrals (hb : Angular b) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Pair,
      Integrable (fun σ => effective b (p,σ)) sphereLaw ∧
      (∫ σ, effective b (p,σ) ∂sphereLaw) ≤ C := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨C,hC,h⟩ := sphere_effective hb
  let a := effective b ((0,0),unitDir 0)
  have ha : 0 ≤ a := effective_nn _ _
  refine ⟨C.toReal + a + 1,by positivity,?_⟩
  intro p
  by_cases hp : p.2 = 0
  · have he (σ : Direction) : effective b (p,σ) = a := by
      simp [effective,a,deflection,impact,angle,hp]
    simp only [he]
    refine ⟨integrable_const _,?_⟩
    simp only [integral_const,probReal_univ,one_smul]
    linarith [ENNReal.toReal_nonneg (a := C)]
  have hm : Measurable (fun σ => effective b (p,σ)) :=
    (effective_meas hb.1).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun σ => effective b (p,σ)) sphereLaw := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (effective_nn _ _)]
    exact (h p (norm_pos_iff.mpr hp)).trans_lt hC
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => effective_nn _ _)
    hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hC.ne (h p (norm_pos_iff.mpr hp))).trans (by linarith)

theorem scaled_nn (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (z : Collision) :
    0 ≤ scaledJump γ b φ z :=
  mul_nonneg (rate_nonneg _ _ _) (sq_nonneg _)

theorem far_jump (h : IsTest φ) (hM : 0 ≤ M) (hd : ∀ v, ‖fderiv ℝ φ v‖ ≤ M)
    (γ : ℝ) (b : ℝ → ℝ) (z : Collision) :
    scaledJump γ b φ z ≤ ‖z.1.2‖ ^ γ * M^2 * ‖z.1.2‖^2 * effective b z := by
  have hh : |jump φ z| ≤ M * (deflection z * ‖z.1.2‖) := by
    unfold deflection
    rcases le_total (impact z) (Real.pi - impact z) with he|he
    · rw [min_eq_left he]
      exact first_jump h hM hd z
    · rw [min_eq_right he]
      have h' := first_jump h hM hd (reverseOut z)
      rw [jump_reverse,impact_reverse] at h'
      exact h'
  have hp := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hp
  refine (mul_le_mul_of_nonneg_left hp (rate_nonneg γ b z)).trans_eq ?_
  unfold effective rateAt power impact
  ring

end Transport

end Kinetic
end
