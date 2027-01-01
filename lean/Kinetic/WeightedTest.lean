module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WideShift
public import Kinetic.EvenDifference
public import Kinetic.WeakEntropy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_weighted_test {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    weightedTestBound δ := by
  obtain ⟨C,hC,hs⟩ := gaussian_shift_wide hd
  obtain ⟨D,hD,he⟩ := gaussian_even_wide hd
  have hm := scaleMoment_nonneg (show 0 < 2*δ by positivity)
  refine ⟨(D+4*C/δ)*scaleMoment (2*δ), by positivity, ?_⟩
  intro ψ hp R z hR
  exact estimate_testWeight hd hu hC hD hp hs hR
    (fun hz x => he R ψ hp x z.2 hz hR)

namespace TurnSystem

theorem chain_of_dual {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}
    (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hc : CrossFinite (power (-a) b) f U T)
    (h0 : ∃ t ∈ Icc 0 T, EntropyFinite (f t)) (hw : S.compares f U b T)
    (hL : S.workIdentity f U T) (ht : S.continuity f T)
    (hd : ∀ δ, 0 < δ → δ ≤ 1 → S.dual f T δ) : ChainIdentity f U T :=
  S.chain_from_fixed ha hu hb h hc h0 hw hL (fun δ hδ hδ' =>
    S.fixed_of_dual ha hu hb h hw ht hδ hδ' (gaussian_weighted_test hδ hδ') (hd _ hδ hδ'))

end TurnSystem

end Kinetic
end
