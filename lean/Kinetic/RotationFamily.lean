module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.EtaWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

section
variable {X : Type*} [MeasurableSpace X] {R : X → Vel ≃ₗᵢ[ℝ] Vel}
    {w : X → Vel → ℝ} {F U : X → Pair → ℝ}

theorem family_slice (h : Measurable (Function.uncurry U)) (x : X) : Measurable (U x) :=
  h.comp (measurable_const.prodMk measurable_id)

theorem radial_family (h : Measurable (Function.uncurry U)) :
    Measurable (fun p : X × Pair => radialMean (U p.1) p.2) := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hh : Measurable (fun p : (X × Pair) × Direction =>
      U p.1.1 (p.1.2.1, ‖p.1.2.2‖ • p.2.val)) :=
    h.comp (show Measurable (fun p : (X × Pair) × Direction =>
      (p.1.1, (p.1.2.1, ‖p.1.2.2‖ • p.2.val))) by fun_prop)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable

theorem smooth_flux_family (h : Measurable (Function.uncurry U)) (δ : ℝ) :
    Measurable (fun p : X × Pair => smoothFlux δ (U p.1) p.2.1 p.2.2) := by
  have ho : Measurable (fun p : X × Pair => outerFlux δ (U p.1) p.2) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_snd.comp measurable_snd).norm)
      h measurable_const
  have hc : Measurable (fun p : X × Pair => centeredSmall δ (U p.1) p.2) :=
    Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_snd).norm measurable_const)
      (h.sub (radial_family h)) measurable_const
  have hz : Measurable (fun z : (X × Pair) × Pair => (z.1.1, z.2)) := by fun_prop
  have hv := ho.comp hz
  have hv' := hc.comp hz
  simp only [Function.comp_def] at hv hv'
  have h₁ : Measurable (fun z : (X × Pair) × Pair => gCenter δ (z.1.2.1-z.2.1) *
      gRel δ (z.1.2.2-z.2.2) * outerFlux δ (U z.1.1) z.2) := by
    have hk : Measurable (fun z : (X × Pair) × Pair =>
        gCenter δ (z.1.2.1-z.2.1) * gRel δ (z.1.2.2-z.2.2)) := by
      unfold gCenter gRel
      fun_prop
    exact hk.mul hv
  have h₂ : Measurable (fun z : (X × Pair) × Pair =>
      smallIntegrand δ (U z.1.1) z.1.2.1 z.1.2.2 z.2) := by
    have hk : Measurable (fun z : (X × Pair) × Pair =>
        damping δ z.1.2.1 z.2 * (Real.cosh (crossArg δ z.1.2.2 z.2.2) - 1)) := by
      unfold damping crossArg gCenter radialFactor
      fun_prop
    exact hk.mul hv'
  have hg : Measurable (fun p : X × Pair => gRel δ p.2.2) := by unfold gRel; fun_prop
  exact h₁.stronglyMeasurable.integral_prod_right'.measurable.add
    (hg.mul h₂.stronglyMeasurable.integral_prod_right'.measurable)

theorem binary_family {f : X → Density} (h : Measurable (Function.uncurry f)) :
    Measurable (fun p : X × Pair => binaryDensity (f p.1) p.2) := by
  exact (h.comp (measurable_fst.prodMk ((measurable_fst.comp velocityEquiv.measurable).comp
    measurable_snd))).mul (h.comp (measurable_fst.prodMk
      ((measurable_snd.comp velocityEquiv.measurable).comp measurable_snd)))

theorem family_turn (hr : Measurable (fun p : X × Vel => R p.1 p.2))
    (hf : Measurable (Function.uncurry F)) :
    Measurable (fun p : X × Pair => F p.1 (turn (R p.1) p.2)) :=
  hf.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hr.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

theorem family_costs (hr : Measurable (fun p : X × Vel => R p.1 p.2))
    (hw : Measurable (Function.uncurry w))
    (hf : Measurable (Function.uncurry F)) (hu : Measurable (Function.uncurry U)) :
    Measurable (fun x => rotA (R x) (w x) (F x) (U x)) ∧
    Measurable (fun x => rotD (R x) (w x) (F x)) := by
  have hv : Measurable (fun p : X × Pair => w p.1 p.2.2) :=
    hw.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have ht := family_turn hr hf
  exact ⟨(measurable_action_density hu (measurable_mobility hv hf ht)).lintegral_prod_right,
    (measurable_diss hv hf ht).lintegral_prod_right⟩

theorem family_work (hr : Measurable (fun p : X × Vel => R p.1 p.2))
    (hf : Measurable (Function.uncurry F)) (hu : Measurable (Function.uncurry U)) :
    Measurable (fun x => rotationWork (R x) (F x) (U x)) :=
  (hu.mul (((family_turn hr hf).div hf).log)).stronglyMeasurable.integral_prod_right'.measurable

end

end Kinetic
end
