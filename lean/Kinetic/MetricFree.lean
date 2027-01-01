module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricFreeLower
public import Kinetic.MetricFreeSpeed
public import Kinetic.MetricRecovery

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ : ℝ} {b : ℝ → ℝ}

/-- Proposition 3.6, the lower bound for the speed, without any cited theorem as a hypothesis. -/
theorem dominates_free (γ : ℝ) (hb : Angular b) (E T : ℝ) : Dominates (power γ b) E T :=
  dominates metric_derivative γ hb E T

/-- Proposition 3.6, the current of least action, without any cited theorem as a hypothesis. -/
theorem realizes_free (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (E : ℝ) {T : ℝ} (ht : 0 < T) : Realizes (power γ b) E T :=
  realizes metric_derivative reshetnyak hl hu hb E ht

/-- Theorem 3.7, without any cited theorem as a hypothesis. -/
theorem metric_theorem_free : thmMetric := metric_theorem metric_derivative reshetnyak

end Transport

end Kinetic
end
