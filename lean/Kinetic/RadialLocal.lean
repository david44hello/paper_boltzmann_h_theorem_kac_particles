module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialGain
public import Kinetic.RadialProfile
public import Kinetic.RadialUniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T R D : ℝ} {g : Path}

theorem Profile.zero (h : Profile γ T g) : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.pos.le⟩

theorem Profile.mass_nn (h : Profile γ T g) : 0 ≤ mass (g 0) :=
  integral_nonneg (h.nn 0)

theorem Profile.clip_le (h : Profile γ T g) (hr : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    clipped R (g t) ≤ R * mass (g 0) := by
  rw [← h.conserved t ht,mass,← integral_const_mul]
  exact integral_mono (cap_int hr (h.int t ht)) ((h.int t ht).const_mul R) fun v =>
    mul_le_mul_of_nonneg_right (min_le_left ..) (h.nn t v)


theorem Profile.local_bound (h : Profile γ T g) (hr : 0 ≤ R) (hd : 1 ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) (b : Bool) :
    Integrable (localTerm γ b (g t) (cap R)) ∧
    (∫ v, localTerm γ b (g t) (cap R) v) ≤
      2 * lossBound γ D (mass (g 0)) (clipped R (g t)) := by
  obtain ⟨hi,hu⟩ := weighted_both h.lo h.hi hr hd (slice_measurable h.meas t)
    (h.nn t) (h.int t ht) (h.rad t ht) b
  obtain ⟨hj,hj'⟩ := local_int (slice_measurable h.meas t) (h.nn t) hi
  rw [h.conserved t ht] at hu
  exact ⟨hj,hj'.trans_le hu⟩

theorem Profile.source_bound (h : Profile γ T g) (hr : 0 ≤ R) (hd : 1 ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun v => cap R v * source γ g (t,v)) ∧
    (∫ v, ‖cap R v * source γ g (t,v)‖) ≤
      4 * lossBound γ D (mass (g 0)) (clipped R (g t)) := by
  obtain ⟨hi,hu⟩ := h.local_bound hr hd ht true
  obtain ⟨hj,hv⟩ := h.local_bound hr hd ht false
  have he (v : Vel) : cap R v * source γ g (t,v) =
      localTerm γ true (g t) (cap R) v - localTerm γ false (g t) (cap R) v := by
    simp only [localTerm,source,Matter.Q,mul_sub]
  simp_rw [he]
  refine ⟨hi.sub hj,le_trans (integral_mono (hi.sub hj).norm (hi.add hj) ?_) ?_⟩
  · intro v
    have hp (b) : 0 ≤ localTerm γ b (g t) (cap R) v :=
      mul_nonneg (cap_nonneg hr _) ENNReal.toReal_nonneg
    simpa only [Pi.sub_apply,Pi.add_apply,Real.norm_of_nonneg (hp true),
      Real.norm_of_nonneg (hp false)] using norm_sub_le
        (localTerm γ true (g t) (cap R) v) (localTerm γ false (g t) (cap R) v)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj]
    linarith only [hu,hv]

end Radial

end Kinetic
end
