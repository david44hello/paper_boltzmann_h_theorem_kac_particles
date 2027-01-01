module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem ae_all_continuous_tests {K : Set Pair} (hK : IsCompact K)
    {μ : Measure ℝ} (S : Set (C(K,ℝ) × C(K,ℝ)))
    (J : ℝ → C(K,ℝ) × C(K,ℝ) → ℝ)
    (hc : ∀ᵐ t ∂μ, Continuous (J t)) (he : ∀ x ∈ S, ∀ᵐ t ∂μ, J t x = 0) :
    ∀ᵐ t ∂μ, ∀ x ∈ S, J t x = 0 := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D,hD,hsub,hcl⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hD' : ∀ᵐ t ∂μ, ∀ x ∈ D, J t x = 0 := (ae_ball_iff hD).mpr fun x hx => he x (hsub hx)
  filter_upwards [hc,hD'] with t ht hzero
  have hx : D ⊆ {x | J t x = 0} := fun x hy => hzero x hy
  exact fun x hy => closure_minimal hx (isClosed_eq ht continuous_const) (hcl hy)

end Kinetic
end
