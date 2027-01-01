module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem truncate_pairing {J : ℕ → ℝ} {j : ℝ}
    (Jr : ℕ → ℕ → ℝ) (jr err : ℕ → ℝ)
    (he : Tendsto err atTop (𝓝 0))
    (limit : ∀ m, Tendsto (Jr m) atTop (𝓝 (jr m)))
    (bound : ∀ m, ∀ᶠ n in atTop, |J n - Jr m n| ≤ err m)
    (bound' : ∀ m, |j - jr m| ≤ err m) :
    Tendsto J atTop (𝓝 j) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp he (ε / 3) hthird).exists
  rw [Real.dist_eq, sub_zero] at hm
  have herr := (abs_lt.mp hm).2
  filter_upwards [bound m, Metric.tendsto_nhds.mp (limit m) (ε / 3) hthird]
    with n hn hl
  rw [Real.dist_eq] at hl ⊢
  obtain ⟨h₁, h₂⟩ := abs_le.mp hn
  obtain ⟨h₃, h₄⟩ := abs_lt.mp hl
  obtain ⟨h₅, h₆⟩ := abs_le.mp (bound' m)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Kinetic
end
