module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- A time-uniform error decaying in particle number can be chosen also for small indices. -/
theorem rate_transfer {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {a : ℕ → ℝ} {m C c : ℝ}
    (hC : 0 ≤ C) (ha : Tendsto a atTop (𝓝 m))
    (conv : TendstoUniformlyOn H h atTop (Ici 0))
    (bd : ∀ n, BddAbove ((H n) '' Ici 0))
    (rate : ∀ t ≥ 0, h t - m ≤ C * Real.exp (-c*t)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧
      ∀ n t, 0 ≤ t → H n t - a n ≤ C * Real.exp (-c*t) + δ n := by
  let S : ℕ → Set ℝ := fun n =>
    (fun t : ℝ => max 0 (H n t - a n - C * Real.exp (-c*t))) '' Ici 0
  have hbd : ∀ n, BddAbove (S n) := by
    intro n
    obtain ⟨M, hM⟩ := bd n
    refine ⟨max 0 (M - a n), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hMt : H n t ≤ M := hM ⟨t, ht, rfl⟩
    have hpos : 0 ≤ C * Real.exp (-c*t) :=
      mul_nonneg hC (Real.exp_pos _).le
    refine max_le_max le_rfl ?_
    linarith only [hMt, hpos]
  let δ : ℕ → ℝ := fun n => sSup (S n)
  have hsup (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      max 0 (H n t - a n - C * Real.exp (-c*t)) ≤ δ n :=
    le_csSup (hbd n) ⟨t, ht, rfl⟩
  have hnonneg (n : ℕ) : 0 ≤ δ n :=
    (le_max_left _ _).trans (hsup n 0 le_rfl)
  refine ⟨δ, ?_, hnonneg, ?_⟩
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have he : 0 < ε / 4 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv (ε / 4) he,
      Metric.tendsto_nhds.mp ha (ε / 4) he] with n hn han
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
    have hne : (S n).Nonempty := ⟨_, 0, le_rfl, rfl⟩
    have hbound : δ n ≤ ε / 2 := by
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩
      refine max_le (by positivity) ?_
      have hnt := hn t ht
      rw [Real.dist_eq] at hnt han
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hnt
      obtain ⟨h₃, h₄⟩ := abs_lt.mp han
      linarith only [h₁, h₂, h₃, h₄, rate t ht]
    linarith only [hbound, hε]
  · intro n t ht
    have hle := (le_max_right _ _).trans (hsup n t ht)
    linarith only [hle]

end Kinetic
end
