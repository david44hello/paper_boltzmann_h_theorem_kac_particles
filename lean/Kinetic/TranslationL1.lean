module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma norm_compMeasurePreserving_sub_toL1 {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ) (T : E → E)
    (hT : MeasurePreserving T μ μ) :
    ‖Lp.compMeasurePreserving T hT (hf.toL1 f) - hf.toL1 f‖
      = ∫ x, |f (T x) - f x| ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  have h3 : ∀ᵐ x ∂μ, (hf.toL1 f) (T x) = f (T x) :=
    hT.quasiMeasurePreserving.tendsto_ae.eventually
      (p := fun y => (hf.toL1 f) y = f y) hf.coeFn_toL1
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving T hT (hf.toL1 f)) (hf.toL1 f),
    Lp.coeFn_compMeasurePreserving (hf.toL1 f) hT, h3, hf.coeFn_toL1] with x h1 h2 h3 h4
  have e : (Lp.compMeasurePreserving T hT (hf.toL1 f)) x = f (T x) := h2.trans h3
  change ‖(Lp.compMeasurePreserving T hT (hf.toL1 f) - hf.toL1 f) x‖ = |f (T x) - f x|
  rw [h1, Pi.sub_apply, e, h4, Real.norm_eq_abs]

theorem translation_L1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Integrable f μ) :
    Tendsto (fun a : E => ∫ x, |f (x-a) - f x| ∂μ) (𝓝 0) (𝓝 0) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let g : E → C(E, E) := fun a => ⟨fun x => x - a, by fun_prop⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g
      (show Continuous (fun p : E × E => p.2 - p.1) by fun_prop)
  have hgm : ∀ a, MeasurePreserving (g a) μ μ := fun a => measurePreserving_sub_right μ a
  have hc : Continuous
      (fun a : E => Lp.compMeasurePreserving (g a) (hgm a) (hf.toL1 f)) :=
    Continuous.compMeasurePreservingLp (f := fun _ : E => hf.toL1 f)
      continuous_const hg hgm ENNReal.one_ne_top
  have hd : Continuous
      (fun a : E => ‖Lp.compMeasurePreserving (g a) (hgm a) (hf.toL1 f) - hf.toL1 f‖) :=
    (hc.sub continuous_const).norm
  have h0 : ‖Lp.compMeasurePreserving (g 0) (hgm 0) (hf.toL1 f) - hf.toL1 f‖ = 0 :=
    (norm_compMeasurePreserving_sub_toL1 hf (g 0) (hgm 0)).trans
      (show ∫ x, |f (x - 0) - f x| ∂μ = 0 by simp)
  have ht : Tendsto
      (fun a : E => ‖Lp.compMeasurePreserving (g a) (hgm a) (hf.toL1 f) - hf.toL1 f‖)
      (𝓝 0) (𝓝 ‖Lp.compMeasurePreserving (g 0) (hgm 0) (hf.toL1 f) - hf.toL1 f‖) :=
    hd.tendsto 0
  rw [h0] at ht
  refine ht.congr fun a => ?_
  exact norm_compMeasurePreserving_sub_toL1 hf (g a) (hgm a)

end Kinetic
end
