module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardFinal
public import Kinetic.NoCutCurve
public import Kinetic.NoCutEnd
public import Kinetic.NoCutHeyResult
public import Kinetic.NoCutLaws
public import Kinetic.NoCutMomentMain
public import Kinetic.NoCutTailEnd
public import Kinetic.NoCutUnique

@[expose] public section
noncomputable section
namespace Kinetic.NoCut

/-- Theorem 1.9, from the superposition principle and the uniqueness theorem of Heydecker. -/
theorem nocut_theorem (sp : Kac.Superposition) (hey : HeydeckerUniqueness) : thmNoCut :=
  nocut_of_parts (fun _ _ h => drives_hard h (versions_hard h) fun hg => gains_hard h hg)
    (fun γ b h => carried_hard sp h (hard_chain_all γ b h)) (fun _ _ h => settles_hard h) (fun _ _ h => static_hard h)
    (fun _ h _ h0 => unique_maxwell h h0) fun _ _ h hg hk => unique_heydecker hey h hg hk

end Kinetic.NoCut
end
