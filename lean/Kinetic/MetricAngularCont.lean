module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricAngularBound
public import Kinetic.MetricAngularTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ A : ℝ} {b : ℝ → ℝ} {φ : Density} {F : Collision → ℝ} {p : Pair}

structure Probe (F : Collision → ℝ) : Prop where
  meas : Measurable F
  cont : ∀ z : Collision, z.1.2 ≠ 0 → ContinuousAt F z
  bd : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |F z| ≤ A

theorem angularTest_cont (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (hF : Probe F) (hp : p.2 ≠ 0) : ContinuousAt (angularTest γ b φ F) p := by
  obtain ⟨M,hM,hd,hg⟩ := compact_test_bound hφ
  obtain ⟨A,hA,h⟩ := hF.bd
  obtain ⟨C,_,hC⟩ := effective_integrals hb
  let D := A * (M^2 * (1+(‖p.2‖+1)^2))
  let G (q : Pair) (σ : Direction) :=
    F (oriented p q σ) * scaledJump γ b φ (oriented p q σ)
  have he : angularTest γ b φ F = fun q => ∫ σ, G q σ ∂sphereLaw :=
    funext (angularTest_eq hb hφ hF.meas γ p)
  rw [he,ContinuousAt]
  refine tendsto_integral_filter_of_dominated_convergence (F := G)
    (fun σ => D * effective b (p,σ)) ?_ ?_ ((hC p).1.const_mul D) ?_
  · refine Eventually.of_forall fun q => Measurable.aestronglyMeasurable ?_
    exact (hF.meas.mul (scaled_meas hb.1 hφ γ)).comp
      (measurable_const.prodMk (dirMap_continuous _).measurable)
  · have hq : ∀ᶠ q : Pair in 𝓝 p, q.2 ≠ 0 ∧ ‖q.2‖ ≤ ‖p.2‖+1 :=
      (continuous_snd.continuousAt.eventually (eventually_ne_nhds hp)).and
        ((continuous_snd.norm.continuousAt.eventually
          (gt_mem_nhds (show ‖p.2‖ < ‖p.2‖+1 by linarith))).mono fun _ he => le_of_lt he)
    filter_upwards [hq] with q hq
    refine ae_of_all _ fun σ => ?_
    have h₁ := scaled_jump_bound hφ hM hd hg hl hu b (oriented p q σ)
    have h₂ : effective b (oriented p q σ) = effective b (p,σ) := by
      simp only [effective,deflection,oriented_impact hp hq.1]
    rw [h₂] at h₁
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (scaled_nn _ _ _ _)]
    refine (mul_le_mul (h _) h₁ (scaled_nn _ _ _ _) hA).trans ?_
    change A * (M^2 * (1+‖q.2‖^2) * effective b (p,σ)) ≤ _
    rw [← mul_assoc]
    unfold D
    have he := effective_nn b (p,σ)
    gcongr
    exact hq.2
  · refine ae_of_all _ fun σ => ?_
    have hc := (hF.cont (oriented p p σ) hp).comp (f := fun q => oriented p q σ)
      (oriented_cont hp σ)
    exact (hc.mul (oriented_scaled hφ hp γ b σ)).tendsto

end Transport

end Kinetic
end
