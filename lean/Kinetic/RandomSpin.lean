module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ProjectionLaw
public import Kinetic.PlanarSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


attribute [local instance] frame_topological

abbrev Spin := ℝ × Frame

def spinLaw (μ : Measure ℝ) : Measure Spin := μ.prod (normalizedHaar Frame)

instance spinLaw_sfinite (μ : Measure ℝ) [SFinite μ] : SFinite (spinLaw μ) := by
  unfold spinLaw
  infer_instance

def spin (r : Spin) : Vel ≃ₗᵢ[ℝ] Vel :=
  ((frameAction r.2⁻¹).trans (spinPlane r.1)).trans (frameAction r.2)

theorem spin_apply (r : Spin) (x : Vel) :
    spin r x = frameAction r.2 (spinPlane r.1 (frameAction r.2⁻¹ x)) := rfl

theorem spin_measurable : Measurable (fun z : Spin × Vel => spin z.1 z.2) :=
  continuous_frame.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
    (spinPlane_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (continuous_inverse_frame.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))

theorem spin_move (r : Spin) (k : Vel) :
    ‖k - spin r k‖ ≤ 2 * Real.sqrt r.1 * ‖k‖ := by
  rw [← (frameAction r.2⁻¹).norm_map (k-spin r k),map_sub,spin_apply,frame_inv]
  by_cases h : r.1 ∈ Icc (0:ℝ) 1
  · simpa only [LinearIsometryEquiv.norm_map] using spinPlane_bound h (frameAction r.2⁻¹ k)
  · rw [spinPlane,dite_eq_right h]
    change ‖frameAction r.2⁻¹ k - frameAction r.2⁻¹ k‖ ≤ _
    rw [sub_self,norm_zero]
    positivity

theorem spin_conjugation (a g : Frame) (q : ℝ) (x : Vel) :
    spin (q,a*g) (frameAction a x) = frameAction a (spin (q,g) x) := by
  simp only [spin_apply,frame_mul,frame_change]

theorem spin_drop (g : Frame) {e : Vel} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    halfDrop e (spin (q,g) e) = q * (1-(inner ℝ north (frameAction g⁻¹ e))^2) := by
  rw [halfDrop,north_inner,← (frameAction g⁻¹).inner_map_map e, spin_apply,frame_inv]
  exact spinPlane_drop hq _ ((frameAction g⁻¹).norm_map e |>.trans he)

end Kinetic
end
