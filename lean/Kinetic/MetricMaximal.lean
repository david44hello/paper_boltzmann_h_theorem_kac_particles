module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSaturation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {f g : Path} {v : ℝ → ℝ≥0∞}

theorem solution_maximal (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (h : HSolB (power γ b) g T)
    (hv : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 ≤ productionB (power γ b) (g t)) :
    Maximal g T (productionB (power γ b) ∘ g) v := by
  have eq := boltzmann_balance hl hu hb h
  refine ⟨eq.1,?_⟩
  intro s t hs hst ht
  obtain ⟨hD,hd⟩ := eq.2 s t hs hst.le ht
  have hm : total (fun τ => v τ ^ 2) s t ≤ total (productionB (power γ b) ∘ g) s t :=
    lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hv)
  refine ⟨hD,hm.trans_lt hD,?_⟩
  linarith only [hd,ENNReal.toReal_mono hD.ne hm]

theorem to_maximal (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hd : Dominates (power γ b) E T) (hf : ∀ t ∈ Icc 0 T, InBall E (f t))
    (h : RepresentsSolB (power γ b) f T) :
    MetricAC (power γ b) E T f ∧ ∃ v, IsSpeed (power γ b) E T f v ∧
      Maximal f T (productionB (power γ b) ∘ f) v := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨hs,hp⟩ := sqrt_budget hg.2.2.1
  have hm := natural_measurable (γ := γ) hb.1 hg.1.2.1
  have hc := (cross_natural _ _ _ hg hm hs hp).1
  obtain ⟨ha,v,hv,hq⟩ := hd f g _ hf he hc
  have hr : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 ≤ productionB (power γ b) (g t) := by
    filter_upwards [hq,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    exact ht.trans_eq (action_naturalFlux _ g t (hg.1.2.2.1 _ (Ioc_subset_Icc_self ht')).2.1)
  exact ⟨ha,v,hv,transfer_maximal (solution_maximal hl hu hb hg hr)
    (fun t ht => (he t ht).symm)⟩

theorem maximal_characterization (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hd : Dominates (power γ b) E T) (hr : Realizes (power γ b) E T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) :
    (RepresentsSolB (power γ b) f T ↔ MetricAC (power γ b) E T f ∧
      ∃ v, IsSpeed (power γ b) E T f v ∧ Maximal f T (productionB (power γ b) ∘ f) v) ∧
    (RepresentsSolB (power γ b) f T → ∀ v, IsSpeed (power γ b) E T f v →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 = productionB (power γ b) (f t)) := by
  refine ⟨⟨to_maximal hl hu hb hd hf,?_⟩,?_⟩
  · rintro ⟨ha,v,hv,hm⟩
    exact (of_maximal hl hu hb hr hf ha hv hm).1
  · intro h w hw
    obtain ⟨ha,v,hv,hm⟩ := to_maximal hl hu hb hd hf h
    filter_upwards [same_speed hw hv,(of_maximal hl hu hb hr hf ha hv hm).2] with t ht ht'
    rw [ht,ht']

end Transport

end Kinetic
end
