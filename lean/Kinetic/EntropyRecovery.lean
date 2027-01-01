module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SmoothBounded
public import Kinetic.EntropyJensen
public import Kinetic.PerturbedEntropy
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem smooth_entropy_finite {f : Density} (hf : Admissible f)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) : EntropyFinite (smooth δ f) := by
  have ha := smooth_admissible hf hd hu
  refine ((theta_integrable ha (smooth_upper hf hd)).add ha.2.2.1).congr ?_
  filter_upwards with v
  simp [thetaDens]

theorem smooth_entropy_le {f : Density} (hf : Admissible f)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (h : EntropyFinite f) :
    entropy (smooth δ f) ≤ entropy f := by
  let g : Density := fun v => f v * Real.log (f v)
  have hi : Integrable g := h
  have hg := smooth_mass hd hi
  have he : entropy f = mass (smooth δ g) := hg.2.symm
  rw [he]
  refine integral_mono (smooth_entropy_finite hf hd hu) hg.1 ?_
  intro v
  have hp : ∀ w, 0 ≤ gVel δ (v-w) := by intro w; unfold gVel; positivity
  have hgv : Integrable (fun w => gVel δ (v-w)) := (vel_normalized hd).1.comp_sub_left v
  have h1 : (∫ w, gVel δ (v-w)) = 1 :=
    (integral_sub_left_eq_self (μ := volume) (gVel δ) v).trans (vel_normalized hd).2
  exact entropy_jensen hp hf.2.1 hgv h1 (smooth_point_integrable hf.2.2.1 hd v)
    (smooth_point_integrable hi hd v)

/-- Recovery of Boltzmann entropy, including divergence at an infinite endpoint. -/
theorem recover_entropy {f : Density} (hf : Admissible f)
    {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n) (hu : ∀ n, δ n ≤ 1) (ht : Tendsto δ atTop (𝓝 0)) :
    (EntropyFinite f →
      Tendsto (fun n => entropy (smooth (δ n) f)) atTop (𝓝 (entropy f))) ∧
    (¬ EntropyFinite f → Tendsto (fun n => entropy (smooth (δ n) f)) atTop atTop) := by
  refine entropy_limit_criterion hf (g := fun n => smooth (δ n) f)
    (fun n => smooth_admissible hf (hd n) (hu n))
    (fun n => smooth_entropy_finite hf (hd n) (hu n))
    (smooth_energy_limit hf hd hu ht) ?_ (fun h n => smooth_entropy_le hf (hd n) (hu n) h)
  intro φ hφ
  obtain ⟨ψ,hψ,h⟩ := l1_ae_subseq (f := fun n => smooth (δ (φ n)) f)
    (fun n => (smooth_mass (hd _) hf.2.2.1).1) hf.2.2.1
    ((smooth_L1 hf.2.2.1 hf.1 hd ht).comp hφ)
  exact ⟨ψ, hψ.tendsto_atTop, h⟩

end Kinetic
end
