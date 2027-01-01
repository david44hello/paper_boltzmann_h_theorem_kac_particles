module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialEquation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T : ℝ} {f : Path} {φ : Density}

theorem observable_continuous (h : Matter.HomSolution (Matter.power γ) (Icc 0 T) f)
    (hm : Measurable φ) {C : ℝ} (hb : ∀ v, ‖φ v‖ ≤ C) :
    ContinuousOn (fun t => ∫ v, φ v * f t v) (Icc 0 T) := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl := (h.continuous t ht).const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hi := (h.integrable s hs).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)
  have hj := (h.integrable t ht).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [dist_eq_norm, ← integral_sub hi hj, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hi.sub hj).norm (((h.integrable s hs).sub (h.integrable t ht)).abs.const_mul _)
  intro v
  simp only [Pi.sub_apply,← mul_sub,norm_mul,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _)

theorem time_factor {F : Slab → ℝ} (hi : Integrable F (slab T))
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Integrable (fun p => ρ p.1 * F p) (slab T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hρ.continuousOn
  refine hi.bdd_mul (c := C) (hρ.measurable.comp measurable_fst).aestronglyMeasurable ?_
  exact Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)

theorem full_test (h : Matter.HomSolution (Matter.power γ) (Icc 0 T) f)
    (hf : Integrable (Function.uncurry f) (slab T)) (hφ : IsTest φ)
    (hq : Integrable (fun p : Slab => φ p.2 * source γ f p) (slab T)) :
    scalarEquation T (fun t => ∫ v, φ v * f t v)
      (fun t => ∫ v, φ v * source γ f (t,v)) := by
  intro ρ hρ
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hρ' := hρ.1.continuous_deriv (by simp [smoothOrder])
  let a := fun z : Slab => deriv ρ z.1 * φ z.2
  let b := fun z : Slab => ρ z.1 * φ z.2
  have ha : Measurable a := (hρ'.measurable.comp measurable_fst).mul
    (hφ.1.continuous.measurable.comp measurable_snd)
  have hfi := hf.bdd_mul (c := C)
    (hφ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => hC z.2)
  have h₁ : Integrable (fun z => Function.uncurry f z * a z) (slab T) := by
    refine (time_factor hfi hρ').congr ?_
    filter_upwards with z
    simp only [a,Function.comp_apply]
    ring
  have h₂ : Integrable (fun z => source γ f z * b z) (slab T) := by
    refine (time_factor hq hρ.1.continuous).congr ?_
    filter_upwards with z
    simp only [b]
    ring
  trans ∫ z, Function.uncurry f z * a z + source γ f z * b z ∂slab T
  · have hd : Integrable (fun z => Function.uncurry f z * a z + source γ f z * b z)
        (slab T) := h₁.add h₂
    rw [slab, integral_prod _ hd]
    apply integral_congr_ae
    filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with t ht₁ ht₂
    rw [integral_add ht₁ ht₂,← integral_mul_const,← integral_mul_const]
    congr 1 <;> apply integral_congr_ae <;> filter_upwards with v <;>
      simp only [a,b,Function.uncurry] <;> ring
  apply uncut_limit _ _ _ _ hf ha h₁ h₂
  intro n
  rw [slab_eq]
  refine Eq.trans ?_ (h.equation _ (mass_approx n).1 _ (homogeneous_product hφ hρ))
  apply integral_congr_ae
  filter_upwards with z
  have hd : deriv (fun s => ρ s * φ z.2) z.1 = deriv ρ z.1 * φ z.2 :=
    (((hρ.1.differentiable (by simp [smoothOrder])) z.1).hasDerivAt.mul_const _).deriv
  simp only [hd,a,b,Function.uncurry,source]
  ring

end Radial

end Kinetic
end
