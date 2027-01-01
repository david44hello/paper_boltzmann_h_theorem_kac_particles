module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Defect
public import Kinetic.Dissipation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Real-valued lower estimate from a pointwise liminf, with no uniform upper bound. -/
theorem mass_lower {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hf0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (lower : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, g x - ε ≤ f n x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, g x ∂μ) - ε ≤ ∫ x, f n x ∂μ := by
  have hmin : ∀ n, Integrable (fun x => min (f n x) (g x)) μ := by
    intro n
    have haux :
        Integrable (fun x => (1 / 2 : ℝ) *
          ((f n x + g x) - ‖f n x - g x‖)) μ :=
      (((hf n).add hg).sub ((hf n).sub hg).norm).const_mul (1 / 2 : ℝ)
    refine haux.congr ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, show |f n x - g x| = f n x + g x - 2 * min (f n x) (g x) by
      rcases le_total (f n x) (g x) with he|he
      · rw [min_eq_left he, abs_of_nonpos (sub_nonpos.mpr he)]; ring
      · rw [min_eq_right he, abs_of_nonneg (sub_nonneg.mpr he)]; ring]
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
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  exact le_trans (by linarith : (∫ x, g x ∂μ) - ε ≤ ∫ x, min (f n x) (g x) ∂μ)
    (integral_mono (hmin n) (hf n) fun x => min_le_left _ _)

theorem integral_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (A : Set α) :
    |(∫ x in A, f x ∂μ) - ∫ x in A, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => abs_nonneg _)
    (hf.sub hg).abs

/-- No-loss argument on the entire measure space. Applications use time and the sets
of times before each observation. The upper and lower budgets use opposite tails. -/
theorem budget_convergence {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : ι → Set α) (B : ι → Set α) (S : Set ι)
    {D : ℕ → α → ℝ} {d : α → ℝ} {H : ℕ → ι → ℝ} {h : ι → ℝ}
    {I m : ℝ} {Iₙ mₙ : ℕ → ℝ}
    (hi : Tendsto Iₙ atTop (𝓝 I)) (hm : Tendsto mₙ atTop (𝓝 m))
    (hD : ∀ n, Integrable (D n) μ) (hd : Integrable d μ)
    (hD0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ D n x) (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (lower : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, d x - ε ≤ D n x)
    (loss : ∀ n, mₙ n + (∫ x, D n x ∂μ) ≤ Iₙ n)
    (full : m + (∫ x, d x ∂μ) = I)
    (upper : ∀ n t, t ∈ S → H n t + (∫ x in A t, D n x ∂μ) ≤ Iₙ n)
    (tail : ∀ n t, t ∈ S → mₙ n + (∫ x in B t, D n x ∂μ) ≤ H n t)
    (before : ∀ t ∈ S, h t + (∫ x in A t, d x ∂μ) = I)
    (after : ∀ t ∈ S, m + (∫ x in B t, d x ∂μ) = h t) :
    TendstoUniformlyOn H h atTop S ∧
    Tendsto (fun n => ∫ x, |D n x - d x| ∂μ) atTop (𝓝 0) := by
  have hmlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, m - ε ≤ mₙ n := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hm ε hε] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  have hi' := hi
  rw [← full] at hi'
  have mass := (split_budget hi' hmlo (mass_lower hD hd hD0 hd0 lower) loss).2
  have L := production_L1 hD hd hD0 hd0 lower mass
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_, L⟩
  intro ε hε
  have hp := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp hi _ hp, Metric.tendsto_nhds.mp hm _ hp,
    Metric.tendsto_nhds.mp L _ hp] with n h₁ h₂ h₃
  intro t ht
  have a := abs_le.mp (integral_error (hD n) hd (A t))
  have b := abs_le.mp (integral_error (hD n) hd (B t))
  rw [Real.dist_eq, abs_lt] at h₁ h₂ h₃ ⊢
  constructor <;> linarith [upper n t ht, tail n t ht, before t ht, after t ht]

end Kinetic
end
