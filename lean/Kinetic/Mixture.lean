module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SpinMoment
public import Kinetic.LayerCake
public import Kinetic.LayerMeasure
public import Kinetic.OneAngle
public import Kinetic.AbelLayer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem exists_angular_mixture {b : ℝ → ℝ} (hb : BaseAngular b) :
    ∃ μ : Measure ℝ, SFinite μ ∧ (∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1) ∧
      projectsTo μ (baseDeflection b) := by
  let β := b ∘ deflectionAngle
  have ha : AntitoneOn β (Ioo 0 1) :=
    fun _ hx _ hy h => hb.anti (deflectionAngle_mem hx) (deflectionAngle_mem hy)
      (deflectionAngle_mono h)
  obtain ⟨s,hs,h₁,h₂⟩ := angular_layers ha (fun _ _ => hb.nonneg _)
  exact mix_layers hs h₁ (hb.meas.comp deflectionAngle_meas) h₂
    (abel_layer (fun _ hq _ hg => one_angle_density hq hg))

structure AngularMixture (b : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  base : BaseAngular b
  finite : SFinite μ
  support : ∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1
  projects : projectsTo μ (baseDeflection b)

theorem BaseAngular.mixture {b : ℝ → ℝ} (hb : BaseAngular b) :
    ∃ μ, AngularMixture b μ := by
  obtain ⟨μ,hs,hq,hp⟩ := exists_angular_mixture hb
  exact ⟨μ,hb,hs,hq,hp⟩

namespace AngularMixture
variable {b : ℝ → ℝ} {μ : Measure ℝ} (h : AngularMixture b μ)
include h

theorem moment : (∫⁻ r, ENNReal.ofReal (spinAngle r^2) ∂spinLaw μ) ≤
    ENNReal.ofReal (3*Real.pi^2/8) * angularMoment b 2 :=
  spinAngle_moment h.support h.base h.projects

theorem moment_finite : (∫⁻ r, ENNReal.ofReal (spinAngle r^2) ∂spinLaw μ) < ⊤ :=
  h.moment.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.base.moment)

theorem law {e : Vel} (he : ‖e‖ = 1) {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ r, G (spin r e) ∂spinLaw μ) =
      ∫⁻ σ : Direction, ENNReal.ofReal (b (angle e σ)) * G σ.val ∂sphereLaw := by
  letI := h.finite
  rw [spin_at_projection h.support (baseDeflection_meas h.base) h.projects he hG]
  refine lintegral_congr fun σ => ?_
  simp only [baseDeflection,deflectionAngle,halfDrop,angle,he,div_one]
  rw [show 1-2*((1-inner ℝ e σ.val)/2) = inner ℝ e σ.val by ring]

end AngularMixture

end Kinetic
end
