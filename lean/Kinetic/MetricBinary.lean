module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {E : ℝ} {x : Density}

def binaryLaw (hx : InBall E x) : ProbabilityMeasure Pair :=
  ((law hx).prod (law hx)).map centerRelative

theorem binaryLaw_eq (hx : InBall E x) :
    (binaryLaw hx : Measure Pair) =
      volume.withDensity (fun z => ENNReal.ofReal (binaryDensity x z)) := by
  have hm : Measurable centerRelative := by unfold centerRelative; fun_prop
  ext S hs
  change Measure.map centerRelative ((densityLaw x).prod (densityLaw x)) S = _
  rw [Measure.map_apply hm hs,densityLaw,prod_withDensity hx.1.1.ennreal_ofReal
    hx.1.1.ennreal_ofReal,withDensity_apply _ (hm hs),withDensity_apply _ hs,
    ← lintegral_indicator (hm hs),← lintegral_indicator hs]
  let H := (centerRelative ⁻¹' S).indicator (fun z : Pair =>
    ENNReal.ofReal (x z.1) * ENNReal.ofReal (x z.2))
  have he : H ∘ velocityEquiv =
      S.indicator (fun z => ENNReal.ofReal (binaryDensity x z)) := by
    ext1 z
    have hmem : velocityEquiv z ∈ centerRelative ⁻¹' S ↔ z ∈ S := by
      change centerRelative (velocities z) ∈ S ↔ _
      rw [centerRelative_inverse]
    unfold H
    by_cases hz : z ∈ S
    · rw [Function.comp_apply,Set.indicator_of_mem (hmem.mpr hz),Set.indicator_of_mem hz]
      rw [binaryDensity,pairValue,ENNReal.ofReal_mul (hx.1.2.1 _)]
      rfl
    · rw [Function.comp_apply,Set.indicator_of_notMem (mt hmem.mp hz),Set.indicator_of_notMem hz]
  rw [← he]
  exact (coordinate_volume.lintegral_comp (show Measurable H by
    unfold H
    exact ((hx.1.1.ennreal_ofReal.comp measurable_fst).mul
      (hx.1.1.ennreal_ofReal.comp measurable_snd)).indicator (hm hs))).symm

theorem binaryLaw_tendsto {ι : Type*} {l : Filter ι} {u : ι → Density}
    {hx : InBall E x} {hi : ∀ i, InBall E (u i)}
    (h : Tendsto (fun i => law (hi i)) l (𝓝 (law hx))) :
    Tendsto (fun i => binaryLaw (hi i)) l (𝓝 (binaryLaw hx)) := by
  have hc : Continuous centerRelative := by unfold centerRelative; fun_prop
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (law hx,law hx)).comp
    (h.prodMk_nhds h)
  exact ((ProbabilityMeasure.continuous_map hc).tendsto _).comp hp

end Transport

end Kinetic
end
