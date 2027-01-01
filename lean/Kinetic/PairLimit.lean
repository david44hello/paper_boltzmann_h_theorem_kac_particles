module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PairMin
public import Kinetic.PairError
public import Kinetic.PairEpsilon
public import Kinetic.IntegralL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- A moving majorant for one factor and a uniform integral bound for the other.
Only points with positive limiting majorant need pointwise convergence. -/
theorem pair_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g d : ℕ → α → ℝ} {F G : α → ℝ} {C : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ)
    (hg : ∀ n, Integrable (g n) μ) (hG : Integrable G μ)
    (hd : ∀ n, Integrable (d n) μ)
    (hg₀ : ∀ n z, 0 ≤ g n z) (hG₀ : ∀ z, 0 ≤ G z) (hd₀ : ∀ n z, 0 ≤ d n z)
    (hc : 0 ≤ C) (hC : ∀ n, (∫ z, d n z ∂μ) ≤ C)
    (hb : ∀ n, ∀ᵐ z ∂μ, (f n z)^2 ≤ g n z * d n z)
    (hzero : ∀ᵐ z ∂μ, G z = 0 → F z = 0)
    (hl : ∀ᵐ z ∂μ, G z ≠ 0 → Tendsto (fun n => f n z) atTop (𝓝 (F z)))
    (hk : Tendsto (fun n => ∫ z, |g n z-G z| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 (∫ z, F z ∂μ)) := by
  apply integral_converges_L1 hf hF
  refine pair_epsilon hc (fun n => integral_nonneg fun z => abs_nonneg _) hC hk ?_
  intro ε hε
  refine ⟨fun n => ∫ z, min |f n z - F z| (ε⁻¹ * G z + |F z|) ∂μ,
    pair_min hf hF hg hG hG₀ (inv_nonneg.mpr hε.le) hzero hl, ?_⟩
  exact fun n => pair_error (hf n) hF (hg n) hG (hd n) hε (hg₀ n) (hd₀ n) (hb n)

end Kinetic
end
