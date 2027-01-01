module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyCap
public import Kinetic.SteadyDefect
public import Kinetic.LandauGaussian
public import Kinetic.TangentRotations

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

variable {γ δ : ℝ} {b : ℝ → ℝ} {f : Density}

def Flat (f : Density) :=
  ∀ δ : ℝ, 0 < δ → ∀ i : Fin 3, ∀ x : Pair, angularSmooth δ i (binaryDensity f) x = 0

theorem small_turn (hb : Angular b) (ha : 0 < angularMoment b 2) (hf : Admissible f)
    (hd : productionB (power γ b) f = 0) :
    ∃ ρ > 0, ∀ R : Vel ≃ₗᵢ[ℝ] Vel, (∀ v, ‖v - R v‖ ≤ ρ*‖v‖) →
      ∀ᵐ p : Pair, binaryDensity f (turn R p) = binaryDensity f p := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨ρ,hρ,hw⟩ := near_drop hb ha
  have hs : ∀ᵐ p : Pair, ∀ᵐ σ ∂sphereLaw,
      halfDrop (unitVel p.2) σ.val < ρ → binaryDensity f p = outgoing f (p,σ) := by
    have h := Measure.ae_ae_of_ae_prod (μ := (volume : Measure Pair)) (ν := sphereLaw)
      ((active_jump hb hf hd).and impact_regular)
    filter_upwards [h,pair_norm_pos] with p hp hk
    filter_upwards [hp] with σ hσ
    intro hθ
    exact hσ.1 (hw _ (norm_pos_iff.mp hk) σ hσ.2 hθ)
  refine ⟨ρ,hρ.1,?_⟩
  intro R hr
  filter_upwards [hs,(turn_preserves R).quasiMeasurePreserving.ae hs,pair_norm_pos] with p h h' hk
  obtain ⟨σ,⟨hσ,hσ'⟩,hθ⟩ := common_cap (h.and h') hρ p.2
  rw [hσ' (drop_overlap (norm_pos_iff.mp hk) R hr σ hθ),hσ (hθ.trans (half_lt_self hρ.1))]
  simp only [outgoing,turn,R.norm_map]

theorem flat_boltzmann (hb : Angular b) (ha : 0 < angularMoment b 2) (hf : Admissible f)
    (hd : productionB (power γ b) f = 0) : Flat f := by
  obtain ⟨ρ,hρ,h⟩ := small_turn hb ha hf hd
  intro δ hδ i x
  obtain ⟨R,hR,hr,hm⟩ := tangent_rotations i
  have he : (fun t => pairSmoothed δ (binaryDensity f) (turn (R t) x)) =ᶠ[𝓝 0]
      (fun _ => pairSmoothed δ (binaryDensity f) x) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with t ht
    have h₀ : |t| ≤ ρ := le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
    have hh := h (R t) fun v => (hm t v).trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
    change smoothPair δ (binaryDensity f) x.1 (R t x.2) = _
    rw [smoothing_turn]
    apply integral_congr_ae
    filter_upwards [hh] with z hz
    rw [hz]
  exact (angular_derivative hδ (binary_integrable hf.2.2.1) i R hR hr hm x).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

end Rest

end Kinetic
end
