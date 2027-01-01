module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricAlign

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ A : ℝ} {b : ℝ → ℝ} {φ : Density} {F : Collision → ℝ} {p : Pair}

def angularTest (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (F : Collision → ℝ) (p : Pair) :=
  ∫ σ, F (p,σ) * scaledJump γ b φ (p,σ) ∂sphereLaw

def oriented (p q : Pair) (σ : Direction) : Collision := (q, dirMap (align p.2 q.2) σ)

theorem oriented_cont (hp : p.2 ≠ 0) (σ : Direction) :
    ContinuousAt (fun q => oriented p q σ) p :=
  continuousAt_id.prodMk ((align_cont hp σ).comp (f := Prod.snd) continuous_snd.continuousAt)

theorem oriented_impact (hp : p.2 ≠ 0) {q : Pair} (hq : q.2 ≠ 0) (σ : Direction) :
    impact (oriented p q σ) = impact (p,σ) :=
  align_angle hp hq σ

theorem oriented_scaled (hφ : IsTest φ) (hp : p.2 ≠ 0) (γ : ℝ) (b : ℝ → ℝ) (σ : Direction) :
    ContinuousAt (fun q => scaledJump γ b φ (oriented p q σ)) p := by
  have hr : ContinuousAt (fun q : Pair => ‖q.2‖ ^ γ) p :=
    continuous_snd.continuousAt.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hp))
  have he : (fun q => max 0 (b (impact (oriented p q σ)))) =ᶠ[𝓝 p]
      fun _ => max 0 (b (impact (p,σ))) := by
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hp)] with q hq
    rw [oriented_impact hp hq]
  exact (hr.mul (continuousAt_const.congr he.symm)).mul
    (((jump_cont hφ).continuousAt.comp (f := fun q => oriented p q σ) (oriented_cont hp σ)).pow 2)

theorem angularTest_eq (hb : Angular b) (hφ : IsTest φ) (hm : Measurable F)
    (γ : ℝ) (p q : Pair) :
    angularTest γ b φ F q =
      ∫ σ, F (oriented p q σ) * scaledJump γ b φ (oriented p q σ) ∂sphereLaw := by
  have hs := direction_preserving (align p.2 q.2)
  have h : Measurable (fun σ => F (q,σ) * scaledJump γ b φ (q,σ)) :=
    (hm.mul (scaled_meas hb.1 hφ γ)).comp (measurable_const.prodMk measurable_id)
  exact (show angularTest γ b φ F q =
    ∫ σ, F (q,σ) * scaledJump γ b φ (q,σ) ∂Measure.map (dirMap (align p.2 q.2)) sphereLaw
    by rw [hs.map_eq]; rfl).trans
      (integral_map hs.measurable.aemeasurable h.aestronglyMeasurable)

theorem angularTest_meas (hb : Angular b) (hφ : IsTest φ) (hm : Measurable F) (γ : ℝ) :
    Measurable (angularTest γ b φ F) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  exact ((hm.mul (scaled_meas hb.1 hφ γ)).stronglyMeasurable.integral_prod_right'
    (ν := sphereLaw)).measurable

end Transport

end Kinetic
end
