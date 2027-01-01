module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- A logarithmic waiting time sufficient for an exponential envelope with vanishing offset. -/
theorem waiting_time {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∀ t : ℝ, K * (1 + max 0 (Real.log (1/ε))) ≤ t →
        C * Real.exp (-c*t) + δ n ≤ ε := by
  let A : ℝ := max 0 (Real.log (2 * C))
  have hA : 0 ≤ A := le_max_left _ _
  refine ⟨(1 + A) / c, div_pos (add_pos_of_pos_of_nonneg zero_lt_one hA) hc, ?_⟩
  intro ε hε δ hδ
  have hsmall : ∀ᶠ n in atTop, δ n < ε / 2 :=
    (tendsto_order.1 hδ).2 _ (half_pos hε)
  filter_upwards [hsmall] with n hn
  intro t ht
  let B : ℝ := max 0 (Real.log (1 / ε))
  have hB : 0 ≤ B := le_max_left _ _
  have htime : (1 + A) * (1 + B) ≤ t * c := by
    apply (div_le_iff₀ hc).mp
    rw [div_mul_eq_mul_div] at ht
    exact ht
  have hlog : Real.log (2 * C) + Real.log (1 / ε) ≤ c * t := by
    calc
      _ ≤ A + B := add_le_add (le_max_right _ _) (le_max_right _ _)
      _ ≤ (1 + A) * (1 + B) := by nlinarith [mul_nonneg hA hB]
      _ ≤ t * c := htime
      _ = c * t := mul_comm _ _
  have hexp :
      Real.exp (Real.log (2 * C) + Real.log (1 / ε) + (-c * t)) ≤
        Real.exp 0 := by
    apply Real.exp_le_exp.mpr
    linarith
  rw [Real.exp_add, Real.exp_add,
    Real.exp_log (by positivity : 0 < 2 * C),
    Real.exp_log (by positivity : 0 < 1 / ε),
    Real.exp_zero] at hexp
  have hbound : 2 * (C * Real.exp (-c * t)) / ε ≤ 1 := by
    calc
      _ = (2 * C * (1 / ε)) * Real.exp (-c * t) := by ring
      _ ≤ 1 := hexp
  have hmain := (div_le_iff₀ hε).mp hbound
  linarith

end Kinetic
end
