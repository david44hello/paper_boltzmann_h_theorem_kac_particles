module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauReduction
public import Kinetic.LandauExchange
public import Kinetic.BoltzmannChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


/-- Theorem 4.1(a), including the endpoint γ = -4. -/
theorem landau_chain_rule {γ T : ℝ} (hlo : -4 ≤ γ) (hhi : γ < 0) : ChainRuleL γ T := by
  have ha : 0 < -γ := neg_pos.mpr hhi
  have hu : -γ ≤ 4 := by linarith
  simpa only [neg_neg] using landau_chain_of_dual (T := T) ha hu (landau_duality ha hu)

/-- Theorem 4.1, with its sharpness assertion. -/
theorem landau_complete : thmLandauU := by
  intro γ hlo hhi T ht
  exact ⟨landau_chain_rule hlo hhi,landau_sharp_of_chain ht (landau_chain_rule hlo hhi)⟩

/-- Theorem 1.2, both the Boltzmann and the Landau H-theorem with equality. -/
theorem entropy_balance : thmMain :=
  thmMain_of_chain_rules boltzmann_chain_rule landau_complete

end Kinetic
end
