module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem pair_epsilon {x y d : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hx : ∀ n, 0 ≤ x n) (hd : ∀ n, d n ≤ C)
    (hy : Tendsto y atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧
      ∀ n, x n ≤ z n + ε⁻¹ * y n + ε * d n) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hC : 0 < C + 1 := by linarith
  have hne : C + 1 ≠ 0 := ne_of_gt hC
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (C + 1) = η / 2 :=
    ⟨η / 2 / (C + 1), div_pos (half_pos hη) hC, by
      first
        | exact div_mul_cancel₀ _ hne
        | field_simp⟩
  obtain ⟨z, hz, hxz⟩ := h ε hε
  have ht : Tendsto (fun n => z n + ε⁻¹ * y n) atTop (𝓝 0) := by
    simpa using hz.add (hy.const_mul ε⁻¹)
  have hev : ∀ᶠ n in atTop, z n + ε⁻¹ * y n < η / 2 :=
    ht.eventually_lt_const (half_pos hη)
  filter_upwards [hev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)]
  have h1 : ε * d n ≤ ε * C := mul_le_mul_of_nonneg_left (hd n) hε.le
  have h2 : x n ≤ z n + ε⁻¹ * y n + ε * d n := hxz n
  have h3 : ε * (C + 1) = ε * C + ε := by ring
  linarith

end Kinetic
end
