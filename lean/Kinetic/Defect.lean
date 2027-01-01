module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Entropy and production converge separately when the limiting budget is exhausted. -/
theorem split_budget {H D I : ℕ → ℝ} {h d : ℝ}
    (hI : Tendsto I atTop (𝓝 (h + d)))
    (hH : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h - ε ≤ H n)
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, d - ε ≤ D n)
    (budget : ∀ n, H n + D n ≤ I n) :
    Tendsto H atTop (𝓝 h) ∧ Tendsto D atTop (𝓝 d) := by
  have both : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, dist (H n) h < ε ∧ dist (D n) d < ε := by
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    filter_upwards [Metric.tendsto_nhds.mp hI (ε / 3) hε3,
      hH (ε / 3) hε3, hD (ε / 3) hε3] with n hIn hHn hDn
    rw [Real.dist_eq, abs_lt] at hIn
    have hb := budget n
    have hu := hIn.2
    simp only [Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [both ε hε] with n hn
    exact hn.1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [both ε hε] with n hn
    exact hn.2

end Kinetic
end
