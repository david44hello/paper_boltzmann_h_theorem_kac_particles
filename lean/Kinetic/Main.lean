module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Remaining issue for the Landau reduction: obtain a jointly measurable current
representative of the distributional derivative in the continuity equation. -/
def JointGradient : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ T > 0, ∀ f, HSolL γ f T →
    ∃ G : CurrentL, (∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (G t)) ∧
      Measurable (Function.uncurry (naturalL γ G)) ∧ ContinuityL f (naturalL γ G) T

theorem landau_of_chain {γ T : ℝ} {f : Path} (ht : 0 < T)
    (h : HSolL γ f T) (G : CurrentL)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (G t))
    (hm : Measurable (Function.uncurry (naturalL γ G)))
    (heq : ContinuityL f (naturalL γ G) T)
    (chain : ChainRuleL γ T) :
    Balance f (productionL γ ∘ f) T := by
  have same : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      actionL γ (f t) (naturalL γ G t) = productionL γ (f t) := by
    filter_upwards [hg] with t hgrad
    rw [production_eq_of_gradient hgrad]
    exact natural_landau_action γ (f t) (G t)
  obtain ⟨hroot, hprod⟩ := sqrt_budget h.2.2.1
  have curve : CurveL γ f (naturalL γ G) T := by
    refine ⟨h.1, hm, ?_, heq⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hroot
    filter_upwards [same] with t e
    exact congrArg (fun x : ℝ≥0∞ => x ^ (1/2 : ℝ)) e
  apply landau_balance_of_identity h.1 hg
  refine chain f _ curve ?_ ⟨0, ⟨le_rfl, ht.le⟩, h.2.1⟩ G ?_
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hprod
    filter_upwards [same] with t e
    simp only [Function.comp_apply, e]
  · filter_upwards [hg] with t e
    exact fun _ => e

theorem entropy_balance_of_chain_rules
    (bchain : thmChain) (lchain : thmLandauU) (regular : JointGradient) :
    thmMain := by
  intro γ lo hi T ht
  constructor
  · intro b hb f h
    exact boltzmann_of_chain hb (bchain γ lo hi b hb T ht) h
  · intro f h
    obtain ⟨G, hg, hm, hcont⟩ := regular γ lo hi T ht f h
    exact landau_of_chain ht h G hg hm hcont (lchain γ lo hi T ht).1
end Kinetic
end
