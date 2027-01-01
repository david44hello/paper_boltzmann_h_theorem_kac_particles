module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricRecover

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {f g : Path} {U : Flux} {v : ℝ → ℝ≥0∞}

theorem canonical_continuity (hb : Angular b) (h : CurveB (power γ b) g U T)
    (hc : CanonicalB (power γ b) g U T) :
    ContinuityB g (naturalFlux (power γ b) g) T := by
  let := collision_sigma_finite
  have hvel := natural_measurable (γ := γ) hb.1 h.1.2.1
  intro s t hs hst ht φ hφ
  obtain ⟨hi,he⟩ := h.2.2.2 s t hs hst ht φ hφ
  have ha := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hc
  have hu : Function.uncurry U =ᵐ[(volume.restrict (Ioc s t)).prod collisionLaw]
      Function.uncurry (naturalFlux (power γ b) g) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.2.1 hvel)).mpr ha
  refine ⟨hi.congr ?_,he.trans (congrArg (· / 4) (integral_congr_ae ?_))⟩
  · filter_upwards [hu] with p hp
    exact congrArg (· * jump φ p.2) hp
  · filter_upwards [ha] with τ hτ
    apply integral_congr_ae
    filter_upwards [hτ] with z hz
    rw [hz]

theorem saturated_solution (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (h : CurveB (power γ b) g U T)
    (hm : Maximal g T (productionB (power γ b) ∘ g) v)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), actionPath (power γ b) g U t = v t ^ 2) :
    HSolB (power γ b) g T ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 = productionB (power γ b) (g t) := by
  have ht := h.1.1
  have h₀ := hm.1 0 ⟨le_rfl,ht.le⟩
  have ha := boltzmann_sharp γ hl hu b hb T ht g U h h₀
  have hc := saturated_current ht ha hm he
  refine ⟨⟨h.1,h₀,(hm.2 0 T le_rfl ht le_rfl).1,canonical_continuity hb h hc⟩,?_⟩
  filter_upwards [hc,he,ae_restrict_mem measurableSet_Ioc] with t ht' hv hmem
  rw [← hv,← action_naturalFlux (power γ b) g t (h.1.2.2.1 t (Ioc_subset_Icc_self hmem)).2.1]
  unfold actionPath actionB
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ht'] with z hz
  rw [hz]

theorem of_maximal (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hr : Realizes (power γ b) E T) (hf : ∀ t ∈ Icc 0 T, InBall E (f t))
    (ha : MetricAC (power γ b) E T f) (hv : IsSpeed (power γ b) E T f v)
    (hm : Maximal f T (productionB (power γ b) ∘ f) v) :
    RepresentsSolB (power γ b) f T ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 = productionB (power γ b) (f t) := by
  obtain ⟨w,g,U,hw,he,hc,hd⟩ := hr _ hf ha
  have hA : ∀ᵐ t ∂volume.restrict (Ioc 0 T), actionPath (power γ b) g U t = v t ^ 2 := by
    filter_upwards [hd,same_speed hw hv] with t ht ht'
    rw [ht,ht']
  obtain ⟨hs,hq⟩ := saturated_solution hl hu hb hc (transfer_maximal hm he) hA
  refine ⟨⟨g,hs,he⟩,?_⟩
  filter_upwards [hq,ae_restrict_mem measurableSet_Ioc] with t ht hm'
  rw [ht,production_eq (B := power γ b) he (Ioc_subset_Icc_self hm')]

end Transport

end Kinetic
end
