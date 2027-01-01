module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlow
public import Kinetic.SuperLimit

@[expose] public section
namespace Kinetic.Super

/-- The superposition principle on sequences (Ambrosio and Trevisan, Theorem 7.1), for laws on a closed interval. -/
theorem superposition : Kac.Superposition := limiting approximable

end Kinetic.Super
end
