module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem weighted_integrable {f g : Density} (hf : Admissible f) (hg : Admissible g) :
    Integrable (fun v => (1 + ‖v‖^2) * |f v - g v|) := by
  have h : Integrable (fun v =>
      (f v - g v) + (‖v‖^2 * f v - ‖v‖^2 * g v)) :=
    (hf.2.2.1.sub hg.2.2.1).add (hf.2.2.2.sub hg.2.2.2)
  refine h.abs.congr (Filter.Eventually.of_forall fun v => ?_)
  change |(f v - g v) + (‖v‖^2 * f v - ‖v‖^2 * g v)| =
    (1 + ‖v‖^2) * |f v - g v|
  have heq : (f v - g v) + (‖v‖^2 * f v - ‖v‖^2 * g v) =
      (1 + ‖v‖^2) * (f v - g v) := by ring
  rw [heq, abs_mul, abs_of_nonneg (show 0 ≤ 1 + ‖v‖^2 by positivity)]

end Kinetic
end
