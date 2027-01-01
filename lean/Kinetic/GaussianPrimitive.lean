module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.VelocityBounds
public import Kinetic.GaussianTime
public import Kinetic.LogEnvelopes

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem const_test : boundedTestLimit (fun _ => 1) := constant_test_sequence

theorem gaussian_test {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    boundedTestLimit (gaussianTest δ v) := gaussian_test_sequence hd v

namespace TurnSystem

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T s t δ : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

theorem integrable_weight (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable S.W (testMeasure ν s t) :=
  S.flow_integrable ha hu h.1 hs ht (S.active_of_curve hb h hw hs ht)
    (S.motion_budget hb h hw hs ht)

theorem mass_fixed (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hc : S.continuity f T) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    mass (f t) = mass (f s) :=
  S.conserve_mass h.1 hc hs hst ht (S.integrable_weight ha hu hb h hw hs ht) const_test

theorem primitive (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hc : S.continuity f T) (hs : 0 ≤ s) (ht : t ≤ T) (hd : 0 < δ) (v : Vel)
    (r : ℝ) (hr : r ∈ Icc s t) :
    smooth δ (f r) v - smooth δ (f s) v = ∫ τ in Ioc s r, S.Z δ τ v :=
  S.gaussian_primitive h.1 hc hs ht (S.integrable_weight ha hu hb h hw hs ht)
    hd (gaussian_test hd v) r hr

end TurnSystem

end Kinetic
end
