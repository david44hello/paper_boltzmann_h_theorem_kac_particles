module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E : ℝ} {b : ℝ → ℝ} {φ u : Density} {x : ℕ → Density}

def rootQuarter (a : ℝ) : ℝ≥0∞ := (ENNReal.ofReal a / 4) ^ (1/2:ℝ)

theorem rootQuarter_cont : Continuous rootQuarter :=
  ENNReal.continuous_rpow_const.comp ((ENNReal.continuous_div_const 4
    (by norm_num)).comp ENNReal.continuous_ofReal)

theorem rootQuarter_mono : Monotone rootQuarter :=
  fun _ _ h => ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
    (ENNReal.ofReal_le_ofReal h) _) (by norm_num)

def meanTotal (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) :=
  ∫ z, logMean (incomingWeight γ b φ u z) (outgoingWeight γ b φ u z) ∂collisionLaw

theorem dual_as_mean (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (h : InBall E u) : dualSize γ b φ u = rootQuarter (meanTotal γ b φ u) := by
  have hA := incoming_weight hl hu hb hφ h
  have hB := outgoing_weight hl hu hb hφ h
  rw [rootQuarter,meanTotal,ofReal_integral_eq_lintegral_ofReal (mean_integrable hA hB)
    (ae_of_all _ fun z => mean_nonneg (hA.nn z) (hB.nn z))]
  simp only [outgoingWeight,incomingWeight,mean_scale (scaled_nn _ _ _ _),dualSize,dual]

theorem dualSize_upper (afp : Reshetnyak) (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hφ : IsTest φ) (h : InBall E u) (hx : ∀ i, InBall E (x i))
    (hd : Tendsto (fun i => distB (power γ b) E (x i) u) atTop (𝓝 0))
    {C : ℝ≥0∞} (hC : dualSize γ b φ u < C) :
    ∀ᶠ i in atTop, dualSize γ b φ (x i) < C := by
  rw [dual_as_mean hl hu hb hφ h] at hC
  have hp : ∀ᶠ r in 𝓝[>] (meanTotal γ b φ u), meanTotal γ b φ u < r := self_mem_nhdsWithin
  have hq : ∀ᶠ r in 𝓝[>] (meanTotal γ b φ u), rootQuarter r < C :=
    rootQuarter_cont.continuousWithinAt.eventually (gt_mem_nhds hC)
  obtain ⟨r,hr,hr'⟩ := (hp.and hq).exists
  obtain ⟨hi,ho⟩ := weight_limit hl hu hb hφ (law_tendsto hl hu hb h hx hd)
  filter_upwards [mean_upper_limit afp (fun i => incoming_weight hl hu hb hφ (hx i))
    (fun i => outgoing_weight hl hu hb hφ (hx i)) (incoming_weight hl hu hb hφ h)
    (outgoing_weight hl hu hb hφ h) hi ho hr] with i h'
  rw [dual_as_mean hl hu hb hφ (hx i)]
  exact (rootQuarter_mono h'.le).trans_lt hr'

theorem dualSize_local (afp : Reshetnyak) (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hφ : IsTest φ) (h : InBall E u)
    {C : ℝ≥0∞} (hC : dualSize γ b φ u < C) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ y, InBall E y → distB (power γ b) E y u < δ →
      dualSize γ b φ y ≤ C := by
  by_contra! hn
  let r := fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))
  choose y hy hd hf using fun n => hn (r n) (by unfold r; positivity)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => distB (power γ b) E (y n) u) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le)
      (fun n => (hd n).le)
  obtain ⟨i,hi⟩ := (dualSize_upper afp hl hu hb hφ h hy ht hC).exists
  exact hi.not_ge (hf i).le

end Transport

end Kinetic
end
