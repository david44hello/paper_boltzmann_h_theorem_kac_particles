module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GradientTime
public import Kinetic.SqrtScaled

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def deficitL (γ : ℝ) (V G : CurrentL) : CurrentL := V - naturalL γ G

theorem integrated_landau_gap {γ T : ℝ} {f : Path} {V G : CurrentL}
    (h : CurveL γ f V T) (hm : Measurable (Function.uncurry G))
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (G t)) :
    2 * workL f (-V) G 0 T + total (curveCostL γ f (deficitL γ V G)) 0 T =
      total (curveCostL γ f V) 0 T + total (productionL γ ∘ f) 0 T +
      2 * workL f V G 0 T := by
  have hf := h.1.2.1
  have hv := h.2.1
  have hw : Measurable (Function.uncurry (deficitL γ V G)) :=
    hv.sub (measurable_naturalL γ hm)
  have hd : total (productionL γ ∘ f) 0 T = total (curveCostL (-γ) f G) 0 T :=
    lintegral_congr_ae (selected_production hg γ)
  rw [hd]
  refine integrated_time (μ := volume.restrict (Ioc 0 T))
    (measurable_workAtL (V := -V) hf hv.neg hm) (measurable_workAtL hf hv hm)
    (measurable_curveCostL hf hv γ) (measurable_curveCostL hf hm (-γ))
    (measurable_curveCostL hf hw γ) ?_
  filter_upwards [hg,ae_restrict_mem measurableSet_Ioc] with t ht hmem
  have he := landau_gap_at γ (h.1.2.2.1 t (Ioc_subset_Icc_self hmem)) (vector_slice hv t)
    (vector_slice hm t) ht.2.1
  have e : curveCostL (-γ) f G t = productionWith γ (f t) (G t) := by
    rw [curveCostL,actionL,neg_neg]; rfl
  rw [e]
  exact he

theorem deficitL_zero {γ T : ℝ} {f : Path} {V G : CurrentL}
    (h : CurveL γ f V T) (hm : Measurable (Function.uncurry G))
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (G t)) :
    total (curveCostL γ f (deficitL γ V G)) 0 T = 0 ↔ CanonicalL γ f V T := by
  have hw : Measurable (Function.uncurry (deficitL γ V G)) :=
    h.2.1.sub (measurable_naturalL γ hm)
  rw [total,lintegral_eq_zero_iff (measurable_curveCostL h.1.2.1 hw γ)]
  constructor
  · intro he
    refine ⟨G, ?_⟩
    filter_upwards [hg,he,ae_restrict_mem measurableSet_Ioc] with t ht hz hmem
    refine ⟨ht, ?_⟩
    have hv := (actionL_zero (h.1.2.2.1 t (Ioc_subset_Icc_self hmem))
      (vector_slice hw t) γ).mp hz
    filter_upwards [hv] with z hz'
    exact sub_eq_zero.mp hz'
  · rintro ⟨H,hH⟩
    filter_upwards [hg,hH,ae_restrict_mem measurableSet_Ioc] with t ht hh hmem
    apply (actionL_zero (h.1.2.2.1 t (Ioc_subset_Icc_self hmem))
      (vector_slice hw t) γ).mpr
    filter_upwards [hh.2,(selected_ae hh.1).symm.trans (selected_ae ht)] with z hz hgz
    change V t z - naturalL γ G t z = 0
    rw [hz,naturalL,naturalL,hgz,sub_self]

theorem canonical_cost {γ T : ℝ} {f : Path} {V : CurrentL}
    (hc : CanonicalL γ f V T) :
    total (curveCostL γ f V) 0 T = total (productionL γ ∘ f) 0 T := by
  obtain ⟨G,hG⟩ := hc
  apply lintegral_congr_ae
  filter_upwards [hG] with t ht
  change actionL γ (f t) (V t) = productionL γ (f t)
  rw [production_eq_of_gradient ht.1, ← natural_landau_action γ (f t) (G t)]
  unfold actionL
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ht.2] with z hz
  rw [hz]
  rfl

theorem landau_finite_slope {γ T : ℝ} {f : Path} {V : CurrentL}
    (ht : 0 < T) (chain : ChainRuleL γ T) (h : CurveL γ f V T) (h0 : EntropyFinite (f 0))
    (hd : total (productionL γ ∘ f) 0 T < ⊤) (ha : total (curveCostL γ f V) 0 T < ⊤)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (selectedPath f t)) :
    EntropyFinite (f T) ∧
      let gap := entropy (f T) - entropy (f 0) +
        ((total (productionL γ ∘ f) 0 T).toReal + (total (curveCostL γ f V) 0 T).toReal) / 2
      0 ≤ gap ∧ (gap = 0 ↔ CanonicalL γ f V T) := by
  have hm := selected_measurable h.1.2.1
  have eq := selected_production hg γ
  have hd' : total (curveCostL (-γ) f (selectedPath f)) 0 T < ⊤ :=
    (lintegral_congr_ae eq).symm.trans_lt hd
  have he := sqrt_time_product (measurable_curveCostL h.1.2.1 h.2.1 γ)
    (measurable_curveCostL h.1.2.1 hm (-γ)) ha hd'
  have hcross : total (fun τ => (actionL γ (f τ) (V τ) *
      productionL γ (f τ)) ^ (1/2 : ℝ)) 0 T < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) he
    filter_upwards [eq] with t he'
    change productionL γ (f t) = _ at he'
    rw [he']
    rfl
  have c := chain f V h hcross ⟨0, ⟨le_rfl, ht.le⟩, h0⟩ (selectedPath f)
    (hg.mono fun _ h' _ => h')
  obtain ⟨hp,hn,ident⟩ := c.2 0 T le_rfl ht le_rfl
  have gp := gap_of_polar ha hd hn hp (integrated_landau_gap h hm hg)
  refine ⟨c.1 T ⟨ht.le, le_rfl⟩, ?_⟩
  dsimp only
  rw [ident]
  exact ⟨gp.1,gp.2.trans (deficitL_zero h hm hg)⟩

end Kinetic
end
