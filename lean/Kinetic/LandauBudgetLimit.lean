module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauSliceLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def timeComponentWork (f : Path) (V G : CurrentL) (i : Fin 3) (p : ℝ × Pair) :=
  componentWork (f p.1) (V p.1) (G p.1) i p.2

theorem measurable_timeComponentWork {f : Path} {V G : CurrentL}
    (hf : Measurable (Function.uncurry f)) (hv : Measurable (Function.uncurry V))
    (hg : Measurable (Function.uncurry G)) (i : Fin 3) :
    Measurable (timeComponentWork f V G i) :=
  (component_measurable hv i).mul ((component_measurable hg i).div (binary_family hf))

def LandauCross (γ : ℝ) (f : Path) (V : CurrentL) (T : ℝ) :=
  total (fun τ => crossRoot (actionL γ (f τ) (V τ)) (productionL γ (f τ))) 0 T < ⊤

section
variable {a T s t : ℝ} {f : Path} {V G : CurrentL}

theorem selected_cross (hc : LandauCross (-a) f V T)
    (hg : DerivativeOnActive (-a) f V G T) (hs : 0 ≤ s) (ht : t ≤ T) :
    (∫⁻ τ in Ioc s t, crossRoot (curveCostL (-a) f V τ)
      (curveCostL a f (selectedPath f) τ)) < ⊤ := by
  refine (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt ?_
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hc
  filter_upwards [hg] with τ hτ
  change crossRoot (actionL (-a) (f τ) (V τ)) (actionL a (f τ) (selectedPath f τ)) =
    crossRoot (actionL (-a) (f τ) (V τ)) (productionL (-a) (f τ))
  by_cases hz : actionL (-a) (f τ) (V τ) = 0
  · simp [crossRoot,hz]
  have h' : AngularGradient (f τ) (selectedPath f τ) :=
    gradient_congr (hτ hz) (selected_ae (hτ hz)).symm
  rw [production_eq_of_gradient h']
  rfl

theorem landau_width_time (ha : 0 < a) (hu : a ≤ 4) (h : CurveL (-a) f V T)
    (hc : LandauCross (-a) f V T) (hg : DerivativeOnActive (-a) f V G T)
    (hs : 0 ≤ s) (ht : t ≤ T) (i : Fin 3) :
    Integrable (timeComponentWork f V (selectedPath f) i)
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Tendsto (fun n => ∫ τ in Ioc s t, landauFixed (reciprocalWidth n) i
      (f τ) (axisComponent V i τ)) atTop
      (𝓝 (∫ p, timeComponentWork f V (selectedPath f) i p
        ∂(volume.restrict (Ioc s t)).prod volume)) := by
  let μ := volume.restrict (Ioc s t)
  let A := curveCostL (-a) f V
  let D := curveCostL a f (selectedPath f)
  let W := timeComponentWork f V (selectedPath f) i
  let J n τ := landauFixed (reciprocalWidth n) i (f τ) (axisComponent V i τ)
  have hm := selected_measurable h.1.2.1
  have hA : Measurable A := measurable_curveCostL h.1.2.1 h.2.1 _
  have hD : Measurable D := measurable_curveCostL h.1.2.1 hm _
  have hW : Measurable W := measurable_timeComponentWork h.1.2.1 h.2.1 hm i
  have hC : Measurable (fun τ => crossRoot (A τ) (D τ)) := (hA.mul hD).pow_const _
  have hC' := selected_cross hc hg hs ht
  have res : ∀ᵐ τ ∂μ, Integrable (fun z => W (τ,z)) ∧
      (∫ z, |W (τ,z)|)^2 ≤ (A τ).toReal * (D τ).toReal ∧
      (∀ n, |J n τ|^2 ≤ widthFactor * (A τ).toReal * (D τ).toReal) ∧
      Tendsto (fun n => J n τ) atTop (𝓝 (∫ z, W (τ,z))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) (finite_curveCostL h),
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hg,
      ae_lt_top (μ := μ) hC hC'.ne] with τ hτ hfin hgrad hcross
    have he : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    refine landau_slice_limit ha hu (h.1.2.2.1 _ he) (vector_slice h.2.1 τ)
      (vector_slice hm τ) hfin ?_ i reciprocalWidth_pos reciprocalWidth_limit
    intro hn
    refine ⟨gradient_congr (hgrad hn) (selected_ae (hgrad hn)).symm,?_⟩
    change D τ < ⊤
    apply lt_top_iff_ne_top.mpr
    intro heq
    change crossRoot (A τ) (D τ) < ⊤ at hcross
    rw [crossRoot,heq,ENNReal.mul_top (show A τ ≠ 0 from hn),
      ENNReal.top_rpow_of_pos (by norm_num)] at hcross
    exact lt_irrefl _ hcross
  have hi : Integrable W (μ.prod volume) := by
    rw [integrable_prod_iff hW.aestronglyMeasurable]
    refine ⟨res.mono (fun _ e => e.1),
      (integrable_toReal_of_lintegral_ne_top (μ := μ) hC.aemeasurable hC'.ne).mono'
        hW.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [res] with τ e
    simp only [Real.norm_eq_abs, root_toReal]
    exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e.2.1)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact scalar_time_limit hA hD hC' widthFactor_nonneg
    (fun n => time_fixed_measurable h.1.2.1 h.2.1 (reciprocalWidth n) i)
    (res.mono (fun _ e => e.2.2))

end

end Kinetic
end
