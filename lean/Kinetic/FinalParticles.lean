module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorHard
public import Kinetic.KacCasesFinal
public import Kinetic.KacFreeHard
public import Kinetic.KacGrazeFinal
public import Kinetic.KacHardFinal
public import Kinetic.KeptUnique
public import Kinetic.NoCutFinal
public import Kinetic.SuperTheorem

@[expose] public section
noncomputable section
namespace Kinetic

/-- Theorem 1.3. -/
theorem relaxation_theorem : thmRelax := Kac.relax_result Super.superposition

/-- Theorem 1.4. -/
theorem limit_theorem : thmLimit := Kac.limit_result Super.superposition

/-- Theorem 1.5. -/
theorem chaos_theorem : thmChaos := Kac.chaos_result Super.superposition

/-- Theorem 1.6. -/
theorem landau_theorem : thmLandau := Kac.landau_result Super.superposition

/-- Theorem 1.7. -/
theorem hard_theorem : thmHard :=
  Kac.Free.hard_result_two Super.superposition Kac.Hard.Uniq.unique_kept Kac.Hard.Gain.moments_kept
    fun _ _ hh hb _ h0 _ hf _ _ hl => Kac.Floor.gaussian_floor hh hb h0 hf hl

/-- Theorem 1.8, from the theorem of Lu and Mouhot on the rate of convergence of the solution in the weighted norm. -/
theorem rate_theorem (rate : Kac.RateKept) : thmRate :=
  Kac.Hard.rate_theorem Super.superposition Kac.Hard.Uniq.unique_kept Kac.Hard.Gain.moments_kept rate

/-- Theorem 1.9, from the uniqueness theorem of Heydecker, which is used only in part (c) for positive exponents. -/
theorem nocut_theorem (hey : NoCut.HeydeckerUniqueness) : thmNoCut := NoCut.nocut_theorem Super.superposition hey

/-- Corollary 1.10, from the uniqueness theorems of Xu, of Fournier and Hauray, and of Tabary. -/
theorem cases_corollary (xu : Outside.XuUniqueness) (fh : Outside.FournierHaurayUniqueness)
    (ta : Outside.TabaryUniqueness) : corCases :=
  have h := Kac.corollary_cases Super.superposition xu fh ta
  ⟨⟨h.1,force_of_cases h.1⟩,h.2⟩

end Kinetic
end
