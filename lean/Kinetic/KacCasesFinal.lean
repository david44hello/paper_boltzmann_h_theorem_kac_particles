module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCases
public import Kinetic.KacShortResult

@[expose] public section
noncomputable section
namespace Kinetic.Kac

/-- Corollary 1.10, from the superposition principle and the uniqueness theorems of Xu, of Fournier and Hauray,
and of Tabary. -/
theorem corollary_cases (sp : Superposition) (xu : Outside.XuUniqueness) (fh : Outside.FournierHaurayUniqueness)
    (ta : Outside.TabaryUniqueness) : CasesB ∧ CasesL :=
  cases_result sp xu fh ta Short.short_comparison_path

end Kinetic.Kac
end
