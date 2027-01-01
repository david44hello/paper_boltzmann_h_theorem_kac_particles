module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Cases
public import Kinetic.Slope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/- Statements for comparison to the paper. A proposition names a goal. -/
def thmRelax : Prop := SoftRelaxation
def thmLimit : Prop := SoftLimit
def thmChaos : Prop := SoftChaos
def thmLandau : Prop := GrazingParticles
def thmHard : Prop := HardChaos ∧ HardRelaxation
def thmRate : Prop := ExponentialRelaxation
def thmNoCut : Prop := NoncutoffLimit
def corCases : Prop := CasesB ∧ CasesL
def thmUniqueB : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ κ ≥ 0, GrowingComparison γ κ
end Kinetic
end
