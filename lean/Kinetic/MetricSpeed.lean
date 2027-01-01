module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricTriangle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def Controls (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (m : ℝ → ℝ) : Prop :=
  IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
  ∀ s t, 0 ≤ s → s < t → t ≤ T → d s t ≤ ENNReal.ofReal (∫ τ in Ioc s t, m τ)

/-- Ambrosio, Gigli and Savaré, Theorem 1.1.2, in terms of the distances between
points on the curve. Identify points at zero distance and pass to the completion. -/
def MetricDerivative : Prop :=
  ∀ (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞), 0 < T →
    (∀ x ∈ Icc 0 T, d x x = 0) → (∀ x y, d x y = d y x) →
    (∀ x y z, d x z ≤ d x y + d y z) → (∃ m, Controls T d m) →
    ∃ v : ℝ → ℝ, Measurable v ∧ Controls T d v ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T),
        Tendsto (fun s => d s t / ENNReal.ofReal |s-t|) (𝓝[≠] t) (𝓝 (ENNReal.ofReal (v t)))) ∧
      ∀ m, Controls T d m → ∀ᵐ t ∂volume.restrict (Ioc 0 T), v t ≤ m t

variable {B : Kernel} {γ E T : ℝ} {b : ℝ → ℝ} {f g : Path} {U : Flux}

theorem speed_exists (ags : MetricDerivative) (ht : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC B E T f) :
    ∃ v, IsSpeed B E T f (fun t => ENNReal.ofReal (v t)) ∧
      Measurable v ∧ Controls T (fun s t => distB B E (f s) (f t)) v ∧
      ∀ m, Controls T (fun s t => distB B E (f s) (f t)) m →
        ∀ᵐ t ∂volume.restrict (Ioc 0 T), v t ≤ m t := by
  obtain ⟨v,hm,hc,hv,hl⟩ := ags T (fun s t => distB B E (f s) (f t)) ht
    (fun x hx => dist_self B (hf x hx)) (fun x y => dist_symm B E _ _)
    (fun x y z => dist_triangle B E _ _ _) ha
  exact ⟨v,⟨hm.ennreal_ofReal,hv⟩,hm,hc,hl⟩

theorem ball_agrees (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (he : Agrees T f g)
    (hg : EnergyBound g T) : ∀ t ∈ Icc 0 T, InBall E (g t) := by
  intro t ht
  have h₁ : mass (f t) = mass (g t) := integral_congr_ae (he t ht)
  have h₂ : energy (f t) = energy (g t) :=
    integral_congr_ae (Radial.velocity_congr (he t ht) _)
  exact ⟨hg.2.2.1 _ ht,h₁.symm.trans (hf t ht).2.1,h₂.symm.trans_le (hf t ht).2.2⟩

end Transport

end Kinetic
end
