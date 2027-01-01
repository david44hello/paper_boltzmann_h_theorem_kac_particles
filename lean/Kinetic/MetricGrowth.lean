module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricPortmanteau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  {u : ℕ → ProbabilityMeasure X} {v : ProbabilityMeasure X} {F w : X → ℝ} {M : ℝ}

def Subgrowth (w F : X → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x, |F x| ≤ C + δ * w x

theorem Subgrowth.integrable (hs : Subgrowth w F) (hm : Measurable F)
    (hi : Integrable w (v : Measure X)) : Integrable F (v : Measure X) := by
  obtain ⟨C,hC⟩ := hs 1 one_pos
  refine ((integrable_const C).add (hi.const_mul 1)).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,Pi.add_apply] using hC x

theorem eventual_upper (h : Tendsto u atTop (𝓝 v)) (hm : Measurable F)
    (hF : ∀ᵐ x ∂(v : Measure X), ContinuousAt F x) (hs : Subgrowth w F)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hi : ∀ i, Integrable w (u i : Measure X))
    (hv : Integrable w (v : Measure X)) (hM : 0 < M)
    (hb : ∀ i, (∫ x, w x ∂(u i : Measure X)) ≤ M)
    {r : ℝ} (hr : (∫ x, F x ∂(v : Measure X)) < r) :
    ∀ᶠ i in atTop, (∫ x, F x ∂(u i : Measure X)) < r := by
  let a := ∫ x, F x ∂(v : Measure X)
  let δ := (r - a) / (2*M)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  have hδ' : δ * M < r - a := by
    have he : δ * M = (r-a)/2 := by unfold δ; field_simp
    rw [he]
    change a < r at hr
    linarith
  obtain ⟨C,hC⟩ := hs δ hδ
  let G (x : X) := C + δ * w x - F x
  have hg : Measurable G := (measurable_const.add (measurable_const.mul hw.measurable)).sub hm
  have hgc : ∀ᵐ x ∂(v : Measure X), ContinuousAt G x :=
    hF.mono fun x hx => (continuousAt_const.add
      (continuousAt_const.mul hw.continuousAt)).sub hx
  have hgp (x : X) : 0 ≤ G x := sub_nonneg.mpr ((le_abs_self _).trans (hC x))
  have hgint (ν : ProbabilityMeasure X) (hν : Integrable w (ν : Measure X)) :
      Integrable G (ν : Measure X) :=
    ((integrable_const C).add (hν.const_mul δ)).sub (hs.integrable hm hν)
  have he (ν : ProbabilityMeasure X) (hν : Integrable w (ν : Measure X)) :
      ∫ x, G x ∂(ν : Measure X) = C + δ * (∫ x, w x ∂(ν : Measure X)) -
        ∫ x, F x ∂(ν : Measure X) := by
    unfold G
    have hsum : Integrable (fun x => C + δ * w x) (ν : Measure X) :=
      (integrable_const C).add (hν.const_mul δ)
    rw [integral_sub hsum (hs.integrable hm hν),
      integral_add (integrable_const C) (hν.const_mul δ),integral_const_mul]
    simp
  have hl : C + δ*M - r < ∫ x, G x ∂(v : Measure X) := by
    rw [he v hv]
    unfold a at hδ'
    linarith only [hδ',mul_nonneg hδ.le (integral_nonneg (μ := (v : Measure X)) hp)]
  filter_upwards [lower_integral h hg hgc hgp (fun i => hgint _ (hi i)) (hgint _ hv) hl]
    with i h'
  rw [he _ (hi i)] at h'
  linarith only [h',mul_le_mul_of_nonneg_left (hb i) hδ.le]

theorem tendsto_subgrowth (h : Tendsto u atTop (𝓝 v)) (hm : Measurable F)
    (hF : ∀ᵐ x ∂(v : Measure X), ContinuousAt F x) (hs : Subgrowth w F)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hi : ∀ i, Integrable w (u i : Measure X))
    (hv : Integrable w (v : Measure X)) (hM : 0 < M)
    (hb : ∀ i, (∫ x, w x ∂(u i : Measure X)) ≤ M) :
    Tendsto (fun i => ∫ x, F x ∂(u i : Measure X)) atTop (𝓝 (∫ x, F x ∂(v : Measure X))) := by
  refine tendsto_order.mpr ⟨?_,fun _ hr => eventual_upper h hm hF hs hw hp hi hv hM hb hr⟩
  intro r hr
  have hs' : Subgrowth w (fun x => -F x) := by simpa only [Subgrowth,abs_neg] using hs
  have hr' : (∫ x, -F x ∂(v : Measure X)) < -r := by rwa [integral_neg,neg_lt_neg_iff]
  simpa only [Pi.neg_apply,integral_neg,neg_lt_neg_iff] using
    eventual_upper (F := fun x => -F x) h hm.neg (hF.mono fun x hx => hx.neg) hs' hw hp hi hv hM hb hr'

end Transport

end Kinetic
end
