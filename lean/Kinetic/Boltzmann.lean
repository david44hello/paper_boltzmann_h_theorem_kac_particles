module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Measurable
public import Kinetic.RootBound
public import Kinetic.NaturalCurve
public import Kinetic.EntropyLimit
public import Kinetic.Truncate
public import Kinetic.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Theorem 1.2(a) reduced to the chain rule of Theorem 3.2 for this kernel and interval. -/
theorem boltzmann_of_chain {γ T : ℝ} {b : ℝ → ℝ} (hb : Angular b)
    (chain : ChainRuleB (power γ b) T)
    {f : Path} (h : HSolB (power γ b) f T) :
    Balance f (productionB (power γ b) ∘ f) T := by
  obtain ⟨hs, hp⟩ := sqrt_budget h.2.2.1
  have hm := natural_measurable (γ := γ) hb.1 h.1.2.1
  obtain ⟨curve, cross⟩ := cross_natural _ _ _ h hm hs hp
  apply balance_of_chainIdentity _ _ _ _ h.1
  · exact chain _ _ curve cross ⟨0, ⟨le_rfl, h.1.1.le⟩, h.2.1⟩
  · intro z
    unfold rateAt power
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)

/-- A family of regularized entropies whose differences converge by dominated convergence.
The anchor need not be an endpoint. -/
theorem chain_of_regularization {T : ℝ} {f : Path} {U : Flux}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (u : ℕ → ℝ → ℝ)
    (J : ℕ → ℝ → ℝ → α → ℝ) (j w : ℝ → ℝ → α → ℝ)
    (ha : ∃ a ∈ Icc 0 T, EntropyFinite (f a))
    (hf : ∀ t ∈ Icc 0 T, EntropyFinite (f t) →
      Tendsto (fun n => u n t) atTop (𝓝 (entropy (f t))))
    (hi : ∀ t ∈ Icc 0 T, ¬ EntropyFinite (f t) → Tendsto (fun n => u n t) atTop atTop)
    (hJ : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      (∀ n, u n t - u n s = ∫ x, J n s t x ∂μ) ∧
      (∀ n, AEStronglyMeasurable (J n s t) μ) ∧ Integrable (w s t) μ ∧
      (∀ n, ∀ᵐ x ∂μ, ‖J n s t x‖ ≤ w s t x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => J n s t x) atTop (𝓝 (j s t x))) ∧
      workB f U s t < ⊤ ∧ workB f (-U) s t < ⊤ ∧
      (∫ x, j s t x ∂μ) = (workB f (-U) s t).toReal - (workB f U s t).toReal) :
    ChainIdentity f U T := by
  have diff (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
      Tendsto (fun n => u n t - u n s) atTop
        (𝓝 ((workB f (-U) s t).toReal - (workB f U s t).toReal)) := by
    obtain ⟨he, hm, hw, hb, hc, _, _, eq⟩ := hJ s t hs hst ht
    simp_rw [he, ← eq]
    exact tendsto_integral_of_dominated_convergence (w s t) hm hw hb hc
  obtain ⟨fin, drop⟩ := recover_anchor ha hf hi diff
  refine ⟨fin, ?_⟩
  intro s t hs hst ht
  obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := hJ s t hs hst ht
  exact ⟨h₁, h₂, drop s t hs hst ht⟩
end Kinetic
end
