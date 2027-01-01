module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauGap

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


/-- A finite lower integral suffices for each measurable consequence of a finite
production. This avoids assuming measurability of the derivative existence set. -/
theorem gradient_consequence {γ : ℝ} {f : Path} {μ : Measure ℝ}
    (hd : (∫⁻ t, productionL γ (f t) ∂μ) < ⊤)
    {P : ℝ → Prop} (hm : MeasurableSet {t | P t})
    (h : ∀ t, AngularGradient (f t) (selectedPath f t) → P t) :
    ∀ᵐ t ∂μ, P t := by
  let bad := {t | P t}ᶜ
  let F := bad.indicator (fun _ => (⊤ : ℝ≥0∞))
  have hb : Measurable F := measurable_const.indicator hm.compl
  have le : (∫⁻ t, F t ∂μ) ≤ (∫⁻ t, productionL γ (f t) ∂μ) := by
    apply lintegral_mono
    intro t
    change F t ≤ productionL γ (f t)
    by_cases ht : t ∈ bad
    · have hn : ¬ ∃ G, AngularGradient (f t) G := by
        rintro ⟨G,hG⟩
        exact ht (h t (gradient_congr hG (selected_ae hG).symm))
      unfold productionL
      rw [dif_neg hn]
      exact le_top
    · rw [show F t = 0 from indicator_of_notMem ht _]
      exact bot_le
  filter_upwards [ae_lt_top hb (le.trans_lt hd).ne] with t ht
  by_contra h'
  have he : F t = ⊤ := indicator_of_mem (show t ∈ bad from h') _
  exact ht.ne he

theorem selected_production {f : Path} {G : CurrentL} {μ : Measure ℝ}
    (hg : ∀ᵐ t ∂μ, AngularGradient (f t) (G t)) (γ : ℝ) :
    (productionL γ ∘ f) =ᵐ[μ] curveCostL (-γ) f G := by
  filter_upwards [hg] with t ht
  rw [Function.comp_apply, production_eq_of_gradient ht, curveCostL, actionL, neg_neg]
  rfl

theorem for_all_gradients {f : Path} {G : CurrentL} {μ : Measure ℝ}
    (hg : ∀ᵐ t ∂μ, AngularGradient (f t) (G t)) :
    ∀ᵐ t ∂μ, AngularGradient (f t) (selectedPath f t) := by
  filter_upwards [hg] with t ht
  exact gradient_congr ht (selected_ae ht).symm

theorem vector_slice {V : CurrentL} (hv : Measurable (Function.uncurry V)) (t : ℝ) :
    Measurable (V t) := hv.comp (measurable_const.prodMk measurable_id)

end Kinetic
end
