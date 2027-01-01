module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.DissEnvelope
public import Kinetic.SmallPower
public import Kinetic.DampingEnvelope
public import Kinetic.OuterRatio
public import Kinetic.SymmetryKernel
public import Kinetic.RelDoubling
public import Kinetic.ScaleOuter

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem action_tail {δ B a : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {k h : Vel}
    (hk : 0 < ‖k‖) (hh : δ ≤ ‖h‖) :
    gRel δ (k-h) * w h ≤ gRel (2*δ) (k-h) * ((8 * B^2 * Real.exp 24) * w k) := by
  have hbound := outer_singular_bound hw ha hu hd (k := h) (h := k) hk hh
  rw [mul_comm (w h)] at hbound
  unfold gRel at hbound ⊢
  rw [norm_sub_rev h k] at hbound
  exact hbound

end Kinetic
end
