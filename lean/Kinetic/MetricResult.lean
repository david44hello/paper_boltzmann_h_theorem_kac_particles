module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricGradient
public import Kinetic.MetricMaximal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

theorem cost_match {γ T : ℝ} {b : ℝ → ℝ} {f g : Path} {U : Flux} {v : ℝ → ℝ≥0∞}
    (he : Agrees T f g)
    (hA : ∀ᵐ t ∂volume.restrict (Ioc 0 T), actionPath (power γ b) g U t = (v t)^2)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    total (fun τ => (actionPath (power γ b) g U τ * productionB (power γ b) (g τ)) ^
      (1/2:ℝ)) s t =
    total (fun τ => productionB (power γ b) (f τ) ^ (1/2:ℝ) * v τ) s t := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hA,
    ae_restrict_mem measurableSet_Ioc] with τ hτ hm
  have hsq : ((v τ)^2) ^ (1/2:ℝ) = v τ := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [production_eq (B := power γ b) he ⟨hs.trans hm.1.le,hm.2.trans ht⟩,hτ,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),hsq,mul_comm]

theorem metric_of_speed {γ E T : ℝ} {b : ℝ → ℝ} (hl : -4 ≤ γ) (hu : γ < 0)
    (hb : Angular b) (hd : Dominates (power γ b) E T) (hr : Realizes (power γ b) E T) :
    MetricTheorem (power γ b) E T := by
  intro f hf _
  refine ⟨?_,maximal_characterization hl hu hb hd hr hf⟩
  intro ha
  obtain ⟨v,g,U,hv,he,hc,hA⟩ := hr f hf ha
  refine ⟨v,hv,?_⟩
  intro s t hs hst ht
  dsimp only [Function.comp_apply]
  intro hfin ho
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  have eq := cost_match he hA hs ht
  obtain ⟨h₁,h₂,h₃⟩ := gradient_interval hl hu hb hc hs hst ht
    (ho.imp (Radial.entropy_congr (he s hs')) (Radial.entropy_congr (he t ht'))) (eq.trans_lt hfin)
  refine ⟨Radial.entropy_congr (he s hs').symm h₁,Radial.entropy_congr (he t ht').symm h₂,?_⟩
  rw [same_entropy he ht',same_entropy he hs',← eq]
  exact h₃

end Transport

end Kinetic
end
