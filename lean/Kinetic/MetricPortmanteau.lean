module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  {u : ℕ → ProbabilityMeasure X} {v : ProbabilityMeasure X} {F : X → ℝ}

/-- Only continuity almost everywhere for the limit law is needed. -/
theorem lower_lintegral (h : Tendsto u atTop (𝓝 v)) (hm : Measurable F)
    (hF : ∀ᵐ x ∂(v : Measure X), ContinuousAt F x) (hp : ∀ x, 0 ≤ F x) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂(v : Measure X) ≤
      liminf (fun i => ∫⁻ x, ENNReal.ofReal (F x) ∂(u i : Measure X)) atTop := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hp) hm.aemeasurable]
  refine le_trans ?_ (lintegral_liminf_le (fun n => Antitone.measurable (fun s t hst =>
    measure_mono (fun ω hω => lt_of_le_of_lt hst hω))))
  apply lintegral_mono
  intro t
  let G := {x | t < F x}
  have hi : (v : Measure X) G ≤ (v : Measure X) (interior G) := by
    apply measure_mono_ae
    filter_upwards [hF] with x hx
    intro hh
    exact mem_interior_iff_mem_nhds.mpr (hx (lt_mem_nhds hh))
  refine hi.trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isOpen_interior (s := G))).trans ?_)
  exact liminf_le_liminf (Eventually.of_forall fun _ => measure_mono interior_subset)

theorem lower_integral (h : Tendsto u atTop (𝓝 v))
    (hm : Measurable F) (hF : ∀ᵐ x ∂(v : Measure X), ContinuousAt F x)
    (hp : ∀ x, 0 ≤ F x) (hi : ∀ n, Integrable F (u n : Measure X))
    (hv : Integrable F (v : Measure X))
    {r : ℝ} (hr : r < ∫ x, F x ∂(v : Measure X)) :
    ∀ᶠ n in atTop, r < ∫ x, F x ∂(u n : Measure X) := by
  by_cases hn : r < 0
  · exact Eventually.of_forall fun _ => hn.trans_le (integral_nonneg hp)
  have he : ENNReal.ofReal r < ∫⁻ x, ENNReal.ofReal (F x) ∂(v : Measure X) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ hp)]
    by_contra! hy
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rw [ENNReal.toReal_ofReal (integral_nonneg hp),ENNReal.toReal_ofReal (not_lt.mp hn)] at hh
    exact hr.not_ge hh
  filter_upwards [eventually_lt_of_lt_liminf (he.trans_le (lower_lintegral h hm hF hp))] with i h'
  rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ hp)] at h'
  exact lt_of_not_ge fun hle => h'.not_ge (ENNReal.ofReal_le_ofReal hle)

end Transport

end Kinetic
end
