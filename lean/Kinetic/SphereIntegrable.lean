module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian
public import Kinetic.SphereNormalized
public import Kinetic.SpherePolar
public import Kinetic.SphericalBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma sphere_pair_lintegral (f : Pair → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : Pair, ∫⁻ σ : Direction, f (z.1, ‖z.2‖ • σ.val) ∂sphereLaw) =
      ∫⁻ z, f z := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have ht : Measurable (fun x : Pair × Direction =>
      (x.1.1, ‖x.1.2‖ • x.2.val)) := by
    fun_prop
  have hF : Measurable (fun x : Pair × Direction =>
      f (x.1.1, ‖x.1.2‖ • x.2.val)) := hf.comp ht
  let g : Pair → ℝ≥0∞ := fun z =>
    ∫⁻ σ : Direction, f (z.1, ‖z.2‖ • σ.val) ∂sphereLaw
  have hg : Measurable g := hF.lintegral_prod_right'
  change (∫⁻ z, g z ∂(volume : Measure Vel).prod (volume : Measure Vel)) =
    ∫⁻ z, f z ∂(volume : Measure Vel).prod (volume : Measure Vel)
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with c
  have hc : Measurable (fun k : Vel => (c, k)) := by
    fun_prop
  exact spherical_bound (fun k => f (c, k)) (hf.comp hc) sphere_polar

private lemma sphere_sections_integrable {f : Pair → ℝ} (hf : Measurable f)
    (hi : Integrable f) :
    ∀ᵐ z : Pair, Integrable (fun σ : Direction =>
      f (z.1, ‖z.2‖ • σ.val)) sphereLaw := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let T : Pair × Direction → Pair := fun x =>
    (x.1.1, ‖x.1.2‖ • x.2.val)
  have ht : Measurable T := by
    unfold T
    fun_prop
  have hF : Measurable (fun x => f (T x)) := hf.comp ht
  have hn : Measurable (fun z => ‖f z‖ₑ) := by
    simp only [Real.eNorm_eq_ofReal_abs]
    exact hf.abs.ennreal_ofReal
  have hFn : Measurable (fun x => ‖f (T x)‖ₑ) := hn.comp ht
  have hI : Integrable (fun x => f (T x))
      ((volume : Measure Pair).prod sphereLaw) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖f (T x)‖ₑ ∂(volume : Measure Pair).prod sphereLaw) < ⊤
    rw [lintegral_prod _ hFn.aemeasurable]
    change (∫⁻ z : Pair, ∫⁻ σ : Direction,
      ‖f (z.1, ‖z.2‖ • σ.val)‖ₑ ∂sphereLaw) < ⊤
    rw [sphere_pair_lintegral (fun z => ‖f z‖ₑ) hn]
    exact hi.hasFiniteIntegral
  exact ((integrable_prod_iff hI.aestronglyMeasurable).mp hI).1

theorem sphere_integrable_weight {U p : Pair → ℝ} (hu : Measurable U)
    (hm : Measurable p) (hp : ∀ z, 0 ≤ p z)
    (hr : ∀ c k (σ : Direction), p (c, ‖k‖ • σ.val) = p (c,k))
    (hi : Integrable (fun z => p z * |U z|)) :
    ∀ᵐ z : Pair, p z ≠ 0 →
      Integrable (fun σ : Direction => U (z.1, ‖z.2‖ • σ.val)) sphereLaw := by
  have hpu : Integrable (fun z => p z * U z) := by
    refine hi.mono' (hm.mul hu).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp z)]
  have hs := sphere_sections_integrable
    (f := fun z => p z * U z) (hm.mul hu) hpu
  filter_upwards [hs] with z hz
  intro hz₀
  have hw : Integrable (fun σ : Direction =>
      p z * U (z.1, ‖z.2‖ • σ.val)) sphereLaw := by
    simpa only [hr] using hz
  simpa only [← mul_assoc, inv_mul_cancel₀ hz₀, one_mul] using
    hw.const_mul (p z)⁻¹

end Kinetic
end
