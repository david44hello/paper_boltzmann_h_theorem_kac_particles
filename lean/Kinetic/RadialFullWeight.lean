module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T : ℝ} {g : Path} {φ : Density}

theorem Profile.quadratic_estimate (h : Profile γ T g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ b : Bool,
      Integrable (weighted γ b (g t) (fun v => ‖v‖^2)) collisionLaw ∧
      (∫ z, weighted γ b (g t) (fun v => ‖v‖^2) z ∂collisionLaw) ≤ B := by
  obtain ⟨C,hC,hb⟩ := h.uniform_clipped
  have ha := avg_nonneg γ
  have hm := h.mass_nn
  let B := 2 * lossBound γ 1 (mass (g 0)) C
  have hB : 0 ≤ B := by unfold B lossBound; positivity
  refine ⟨B,hB,?_⟩
  intro t ht b
  let F (n : ℕ) := weighted γ b (g t) (cap ((n:ℝ)+1))
  have hp (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  refine real_uniform_fatou (F := F) hB
    (fun n => weighted_meas (slice_measurable h.meas t) (cap_meas _) _ _)
    (fun n z => mul_nonneg (cap_nonneg (hp n).le _) (side_nn (h.nn t) _ _ z)) ?_ ?_
  · intro z
    let v := (velocities z.1).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (‖v‖^2))] with n hn
    change ‖v‖^2 * _ = cap ((n:ℝ)+1) v * _
    rw [cap,min_eq_right (hn.trans (le_add_of_nonneg_right zero_le_one))]
  · intro n
    obtain ⟨hi,hu⟩ := weighted_both h.lo h.hi (hp n).le (D := 1) le_rfl
      (slice_measurable h.meas t) (h.nn t) (h.int t ht) (h.rad t ht) b
    refine ⟨hi,hu.trans ?_⟩
    rw [h.conserved t ht]
    unfold B lossBound
    gcongr
    exact hb _ (hp n) t ht


def QuadraticTest (φ : Density) : Prop :=
  Measurable φ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖φ v‖ ≤ C * ‖v‖^2

theorem Profile.weighted_test (h : Profile γ T g) (hφ : QuadraticTest φ) :
    ∃ A : ℝ, ∀ t ∈ Icc 0 T, ∀ b : Bool,
      Integrable (weighted γ b (g t) φ) collisionLaw ∧
      (∫ z, ‖weighted γ b (g t) φ z‖ ∂collisionLaw) ≤ A := by
  obtain ⟨hm,C,hC,hb⟩ := hφ
  obtain ⟨B,_,hB⟩ := h.quadratic_estimate
  refine ⟨C*B,?_⟩
  intro t ht b
  obtain ⟨hi,hk⟩ := hB t ht b
  have hv (z : Collision) : ‖weighted γ b (g t) φ z‖ ≤
      C * weighted γ b (g t) (fun v => ‖v‖^2) z := by
    simp only [weighted,probe,norm_mul,Real.norm_of_nonneg (side_nn (h.nn t) γ b z),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _) (side_nn (h.nn t) γ b z)
  have hj := (hi.const_mul C).mono' (weighted_meas (slice_measurable h.meas t)
    hm γ b).aestronglyMeasurable (ae_of_all _ hv)
  refine ⟨hj,(integral_mono hj.norm (hi.const_mul C) hv).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hk hC

end Radial

end Kinetic
end
