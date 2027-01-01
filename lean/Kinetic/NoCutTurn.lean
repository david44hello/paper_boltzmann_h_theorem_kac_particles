module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnDiss
public import Kinetic.NoCutTurnAction
public import Kinetic.NoCutTurnMotion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-- Proposition 13.2 for the exponents between 0 and 1, and the bound for small rotations. -/
theorem turns_hard {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : Turns γ := by
  intro B
  have hh := Turn.holeConst_nn
  have k₁ : 0 ≤ Turn.dissConst B := by unfold Turn.dissConst; positivity
  have k₂ : 0 ≤ Turn.actConst B := by unfold Turn.actConst nearConstant; positivity
  refine ⟨max (Turn.dissConst B) (Turn.actConst B),le_max_of_le_left k₁,fun w hw δ hd hd' F hf hm hp he R => ⟨?_,fun U hU hfin => ?_⟩,
    fun δ hd hd' => ⟨2 * max 0 (Turn.moveConst B δ),by positivity,fun w hw F hf hm hp he R ψ hψ hR => ?_⟩⟩
  · exact (Turn.hard_dissipation h0 h1 hw hd hf hm hp he R).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · exact (Turn.hard_action h0 h1 hw hd hf hm hp he hU hfin).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  · refine (Turn.hard_motion h0 h1 hw hd hd' hf hm hp he hR).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (sq_nonneg ψ)

end Kinetic.NoCut
end
