module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RandomSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


attribute [local instance] frame_topological

def deflectionIntegral (g : ℝ → ℝ≥0∞) (q : ℝ) :=
  (∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2))) / 2

theorem spin_at_meas (e : Vel) : Measurable (fun r => spin r e) :=
  spin_measurable.comp (measurable_id.prodMk measurable_const)

theorem spin_at_invariant {μ : Measure ℝ} (e : Vel) (S : Vel ≃ₗᵢ[ℝ] Vel) (hS : S e = e)
    (G : Vel → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ r, G (S (spin r e)) ∂spinLaw μ) = ∫⁻ r, G (spin r e) ∂spinLaw μ := by
  obtain ⟨a,rfl⟩ := frame_surj S
  have hm := spin_at_meas e
  unfold spinLaw
  rw [lintegral_prod (fun r : Spin => G (frameAction a (spin r e))) (hG.comp ((frameAction a).continuous.measurable.comp hm)).aemeasurable,
    lintegral_prod (fun r : Spin => G (spin r e)) (hG.comp hm).aemeasurable]
  refine lintegral_congr fun q => ?_
  rw [← normalizedHaar_mul Frame (fun g => G (spin (q,g) e)) a]
  refine lintegral_congr fun g => congrArg G ?_
  simpa only [hS] using (spin_conjugation a g q e).symm

theorem spin_at_angle {e : Vel} (he : ‖e‖ = 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    (∫⁻ A : Frame, g (halfDrop e (spin (q,A) e)) ∂normalizedHaar Frame) =
      deflectionIntegral g q := by
  have hm : Measurable (fun u : ℝ => g (q*(1-u^2))) := hg.comp (by fun_prop)
  have hμ := hm.comp (show Measurable (fun x : Vel => inner ℝ north x) by fun_prop)
  refine Eq.trans (lintegral_congr (fun A => congrArg g (spin_drop A he hq))) ?_
  exact (inverse_frame_sphere he hμ).trans (sphere_projection north north_norm hm)

def projectsTo (μ : Measure ℝ) (b : ℝ → ℝ≥0∞) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Measurable g → (∫⁻ p in Ioo (0:ℝ) 1, b p * g p) =
      ∫⁻ q, deflectionIntegral g q ∂μ

theorem spin_at_projection {μ : Measure ℝ} [SFinite μ]
    (hq : ∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1)
    {b : ℝ → ℝ≥0∞} (hb : Measurable b) (hp : projectsTo μ b)
    {e : Vel} (he : ‖e‖ = 1) {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ r, G (spin r e) ∂spinLaw μ) =
      ∫⁻ σ : Direction, b (halfDrop e σ.val) * G σ.val ∂sphereLaw := by
  refine match_projection (spin_at_meas e) (fun r => ((spin r).norm_map e).trans he)
    he hb (spin_at_invariant e) ?_ hG
  intro g hg
  unfold spinLaw
  rw [lintegral_prod (fun r : Spin => g (halfDrop e (spin r e))) (hg.comp ((halfDrop_meas e).comp (spin_at_meas e))).aemeasurable,hp g hg]
  exact lintegral_congr_ae (hq.mono (fun q h => spin_at_angle he hg ⟨h.1.le,h.2.le⟩))

end Kinetic
end
