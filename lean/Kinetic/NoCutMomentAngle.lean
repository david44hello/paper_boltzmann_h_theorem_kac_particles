module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMoment
public import Kinetic.NoCutMomentA
public import Kinetic.NoCutChainFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Unique Graze

variable {γ : ℝ} {b : ℝ → ℝ}

/-- The weight is the square of the sine of the angle. -/
theorem turnover_sine (k : Vel) (σ : Direction) : turnover k σ = Real.sin (angle k σ)^2 := by
  unfold turnover Tail.half
  have := Real.sin_sq_add_cos_sq (angle k σ)
  nlinarith

/-- The angular weight that the energies lose, for one cut-off. -/
def wane (b : ℝ → ℝ) (r θ : ℝ) : ℝ := cap b r θ * Real.sin θ^2

theorem wane_le (h : Steep γ b) {r θ : ℝ} (hr : 0 ≤ r) : wane b r θ ≤ max 0 (b θ) * θ^2 := by
  unfold wane
  have h₁ : Real.sin θ^2 ≤ θ^2 := Real.sin_sq_le_sq
  exact mul_le_mul (min_le_left _ _) h₁ (sq_nonneg _) (le_max_left _ _)

theorem wane_rate (h : Steep γ b) {r : ℝ} (hr : 0 ≤ r) : Rate (wane b r) := by
  refine ⟨(cap_meas h.ang.1 r).mul (Real.measurable_sin.pow_const 2),fun θ => mul_nonneg (cap_nn hr θ) (sq_nonneg _),?_⟩
  refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_).trans_lt (Link.second_rate h).fin
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have := mul_le_mul_of_nonneg_right (wane_le h (θ := θ) hr) hs
  linarith

theorem wane_total (h : Steep γ b) {r : ℝ} (hr : 0 ≤ r) {k : Vel} (hk : k ≠ 0) :
    (∫ σ, cap b r (angle k σ) * turnover k σ ∂sphereLaw) = rateMass (wane b r) := by
  rw [← rate_total (wane_rate h hr) hk]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [wane,turnover_sine]

theorem mass_mono {β β' : ℝ → ℝ} (h : Rate β') (hle : ∀ θ ∈ Ioo 0 Real.pi, β θ ≤ β' θ) : rateMass β ≤ rateMass β' := by
  refine ENNReal.toReal_mono h.fin.ne (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_)
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have := mul_le_mul_of_nonneg_right (hle θ hθ) hs
  linarith

theorem wane_pos (h : Steep γ b) : 0 < rateMass (wane b 1) := by
  have hr := wane_rate h zero_le_one
  refine ENNReal.toReal_pos ?_ hr.fin.ne
  intro h0
  have hm : Measurable fun θ => ENNReal.ofReal (wane b 1 θ * Real.sin θ/2) :=
    ((hr.meas.mul Real.measurable_sin).div_const 2).ennreal_ofReal
  have h₁ := (setLIntegral_eq_zero_iff measurableSet_Ioo hm).mp h0
  have h₂ : angularMoment b 2 = 0 := by
    have hm' : Measurable fun θ => ENNReal.ofReal (b θ * θ^(2:ℝ) * Real.sin θ/2) :=
      (((h.ang.1.mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo hm').mpr ?_
    filter_upwards [h₁] with θ hθ hmem
    have h₃ := ENNReal.ofReal_eq_zero.mp (hθ hmem)
    have hs := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    have hb : b θ ≤ 0 := by
      by_contra hn
      push Not at hn
      have hc : 0 < cap b 1 θ := lt_min (lt_max_of_lt_right hn) one_pos
      have : 0 < wane b 1 θ * Real.sin θ/2 := by unfold wane; positivity
      linarith
    have hb0 : b θ = 0 := le_antisymm hb (h.ang.2.1 θ hmem)
    simp [hb0]
  exact absurd h.act (by rw [h₂]; exact lt_irrefl _)

/-- The angular constants, uniformly in the cut-off. -/
theorem turnover_bounds (h : Steep γ b) : ∃ r₀ > (0:ℝ), ∃ c₀ > (0:ℝ), ∃ c₁ : ℝ, ∀ r ≥ r₀, ∀ k : Vel, k ≠ 0 →
    c₀ ≤ (∫ σ, cap b r (angle k σ) * turnover k σ ∂sphereLaw) ∧
      (∫ σ, cap b r (angle k σ) * turnover k σ ∂sphereLaw) ≤ c₁ := by
  refine ⟨1,one_pos,rateMass (wane b 1),wane_pos h,rateMass (fun θ => max 0 (b θ) * θ^2),fun r hr k hk => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [wane_total h hr0 hk]
  constructor
  · refine mass_mono (wane_rate h hr0) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl hr) (sq_nonneg _)
  · exact mass_mono (Link.second_rate h) fun θ _ => wane_le h hr0

end Kinetic.NoCut
end
