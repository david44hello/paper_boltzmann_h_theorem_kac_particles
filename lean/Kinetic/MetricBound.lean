module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSpeed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {f g : Path} {U : Flux}

theorem curve_control (hb : Angular b) (hf : ∀ t ∈ Icc 0 T, InBall E (f t))
    (he : Agrees T f g) (hc : CurveB (power γ b) g U T) :
    Controls T (fun s t => distB (power γ b) E (f s) (f t))
      (fun t => (lengthRate (power γ b) g U t).toReal) := by
  let L := lengthRate (power γ b) g U
  have hm : Measurable (actionPath (power γ b) g U) :=
    measurable_avg (measurable_cost hb hc.1.2.1 hc.2.1)
  have hL : Measurable L := hm.pow_const (1/2:ℝ)
  have hfin : (∫⁻ t in Ioc 0 T, L t) < ⊤ := hc.2.2.1
  have hi := integrable_toReal_of_lintegral_ne_top hL.aemeasurable hfin.ne
  refine ⟨?_,ae_of_all _ (fun _ => ENNReal.toReal_nonneg),?_⟩
  · rw [IntegrableOn,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hi
  intro s t hs hst ht
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  have hd := (Leg.from_curve hc (ball_agrees hf he hc.1)).bound hs' ht' hst.ne
    (he s hs').symm (he t ht').symm
  rw [min_eq_left hst.le,max_eq_right hst.le] at hd
  have hf' := (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt hfin
  rw [integral_toReal hL.aemeasurable (ae_lt_top hL hf'.ne),ENNReal.ofReal_toReal hf'.ne]
  exact hd

theorem dominates (ags : MetricDerivative) (γ : ℝ) (hb : Angular b) (E T : ℝ) :
    Dominates (power γ b) E T := by
  intro f g U hf he hc
  let L := lengthRate (power γ b) g U
  have hm := curve_control hb hf he hc
  have ha : MetricAC (power γ b) E T f := ⟨_,hm⟩
  obtain ⟨v,hv,_,_,hl⟩ := speed_exists ags hc.1.1 hf ha
  refine ⟨ha,_,hv,?_⟩
  filter_upwards [hl _ hm] with t ht
  have hh : ENNReal.ofReal (v t) ≤ L t :=
    (ENNReal.ofReal_le_ofReal ht).trans ENNReal.ofReal_toReal_le
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
  unfold L lengthRate actionPath
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end Transport

end Kinetic
end
