module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma abs_sub_min_identity (a b : ℝ) :
    |a - b| = (a + b) - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- One-sided Scheffé convergence for the production, on any interval or the full time axis. -/
theorem production_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hf0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (lower : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, g x - ε ≤ f n x)
    (mass : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hmin : ∀ n, Integrable (fun x => min (f n x) (g x)) μ := by
    intro n
    have haux :
        Integrable (fun x => (1 / 2 : ℝ) *
          ((f n x + g x) - ‖f n x - g x‖)) μ :=
      (((hf n).add hg).sub ((hf n).sub hg).norm).const_mul (1 / 2 : ℝ)
    refine haux.congr ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_sub_min_identity]
    ring
  have hnonneg : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x :=
    ae_all_iff.mpr hf0
  have hlim :
      Tendsto (fun n => ∫ x, min (f n x) (g x) ∂μ) atTop
        (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (hmin n).aestronglyMeasurable) hg ?_ ?_
    · intro n
      filter_upwards [hnonneg, hg0] with x hx hxg
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hx n) hxg)]
      exact min_le_right _ _
    · filter_upwards [lower] with x hx
      refine Metric.tendsto_nhds.mpr ?_
      intro ε hε
      filter_upwards [hx (ε / 2) (half_pos hε)] with n hn
      have hl : g x - ε / 2 ≤ min (f n x) (g x) :=
        le_min hn (by linarith)
      have hu : min (f n x) (g x) ≤ g x :=
        min_le_right _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hid (n : ℕ) :
      (∫ x, |f n x - g x| ∂μ) =
        ((∫ x, f n x ∂μ) + (∫ x, g x ∂μ)) -
          2 * (∫ x, min (f n x) (g x) ∂μ) := by
    calc
      _ = ∫ x, (f n x + g x) - 2 * min (f n x) (g x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact abs_sub_min_identity (f n x) (g x)
      _ = _ := by
        have ha : Integrable (fun x => f n x + g x) μ :=
          (hf n).add hg
        have hb : Integrable (fun x => 2 * min (f n x) (g x)) μ :=
          (hmin n).const_mul (2 : ℝ)
        rw [integral_sub ha hb, integral_add (hf n) hg, integral_const_mul]
  have hconst :
      Tendsto (fun _ : ℕ => ∫ x, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_const_nhds
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds
  have h := (mass.add hconst).sub (htwo.mul hlim)
  rw [← two_mul, sub_self] at h
  simpa only [hid] using h

end Kinetic
end
