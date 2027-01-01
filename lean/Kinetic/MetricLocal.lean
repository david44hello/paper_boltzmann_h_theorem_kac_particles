module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E : ℝ} {b : ℝ → ℝ} {φ u : Density}

theorem variation_local (afp : Reshetnyak) (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hφ : IsTest φ) (h : InBall E u) {C : ℝ≥0∞} (hC : dualSize γ b φ u < C) (hc : C < ⊤) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ y, distB (power γ b) E y u < δ →
      variation φ u y ≤ distB (power γ b) E y u * C := by
  obtain ⟨δ,hδ,hh⟩ := dualSize_local afp hl hu hb hφ h hC
  refine ⟨δ,hδ,?_⟩
  intro y hd
  rw [← ENNReal.div_le_iff (ne_of_gt (zero_le.trans_lt hC)) hc.ne]
  by_contra! hn
  have he := lt_min hd hn
  rw [dist_symm _ _ y u,distB,sInf_lt_iff] at he
  obtain ⟨r,⟨f,U,hf,hb',h0,h1,rfl⟩,hr⟩ := he
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr
  apply hr₂.not_ge
  rw [ENNReal.div_le_iff (ne_of_gt (zero_le.trans_lt hC)) hc.ne,← variation_congr h0 h1 φ]
  refine variation_curve hb hf le_rfl zero_lt_one le_rfl hφ hc ?_
  intro t ht
  refine hh _ (hb' _ (Ioc_subset_Icc_self ht)) ?_
  have hl' := (Leg.from_curve hf hb').bound (s := t) (t := 0) (Ioc_subset_Icc_self ht)
    ⟨le_rfl,zero_le_one⟩ ht.1.ne' (x := f t) EventuallyEq.rfl h0
  rw [min_eq_right ht.1.le,max_eq_left ht.1.le] at hl'
  exact hl'.trans_lt ((lintegral_mono_set (Ioc_subset_Ioc le_rfl ht.2)).trans_lt hr₁)

theorem obs_variation (hφ : IsTest φ) {x y : Density} (hx : Admissible x) (hy : Admissible y) :
    variation φ x y = ENNReal.ofReal (dist (obs φ y) (obs φ x)) := by
  rw [variation,Real.dist_eq,obs_sub hφ hx hy]

end Transport

end Kinetic
end
