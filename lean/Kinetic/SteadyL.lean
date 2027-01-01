module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyB
public import Kinetic.Gradient
public import Kinetic.LandauCommutation
public import Kinetic.FluxZero

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

variable {γ : ℝ} {f : Density}

set_option maxHeartbeats 600000 in
theorem gradient_zero (hf : Admissible f) (hd : productionL γ f = 0) :
    AngularGradient f 0 := by
  have he : ∃ G, AngularGradient f G := by
    by_contra hn
    simp [productionL,hn] at hd
  obtain ⟨G,hG⟩ := he
  have hs := gradient_congr hG (selected_ae hG).symm
  have hm : Measurable (selected f) := by
    have hm' := selected_measurable (f := fun _ => f) (hf.1.comp measurable_snd)
    exact slice_measurable (g := selectedPath (fun _ => f)) hm' 0
  rw [production_eq_of_gradient hs,show γ = -(-γ) by ring,productionWith_scalar,
    mul_eq_zero] at hd
  have h0 := hd.resolve_left (by norm_num)
  let W := fun z : Pair => radialPower (- -γ) z.2 * binaryDensity f z
  have hw : Measurable W := (show Measurable (fun z : Pair => radialPower (- -γ) z.2) by
    unfold radialPower; fun_prop).mul (binary_measurable hf.1)
  have hw0 (z : Pair) : 0 ≤ W z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (binary_nonneg hf.2.1 _)
  have hz : (∫⁻ z : Pair, quadratic ‖selected f z‖ (W z)) = 0 := by
    simpa [scalarAction,rotA,turn,logMean,W] using h0
  exact gradient_congr hs (((integrated_zero hm.norm hw hw0).mp hz).mono
    fun z hz => norm_eq_zero.mp hz)

theorem flat_landau (hl : -4 ≤ γ) (hu : γ < 0) (hf : Admissible f)
    (hd : productionL γ f = 0) : Flat f := by
  intro δ hδ i x
  have hfin : scalarAction (-(-γ)) (binaryDensity f) (fun z => (0 : VectorField) z i) < ⊤ := by
    simp [scalarAction_formula,quadratic]
  have he := angularSmooth_weak hδ (neg_pos.mpr hu) (by linarith) hf
    (show Measurable (0 : VectorField) from measurable_const) (gradient_zero hf hd) i
    hfin x.1 x.2
  simpa using he

end Rest

end Kinetic
end
