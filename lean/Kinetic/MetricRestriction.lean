module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSublinear

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

open scoped Classical

variable {T : ℝ} {w : ℝ → ℝ} {s : Set ℝ}

def clip (hs : MeasurableSet s) (H : Space T) : Space T :=
  ((Lp.memLp H).indicator (measurable_fst hs).nullMeasurableSet).toLp _

theorem clip_ae (hs : MeasurableSet s) (H : Space T) :
    ∀ᵐ t ∂times T, ∀ᵐ z ∂collisionLaw,
      clip hs H (t,z) = if t ∈ s then H (t,z) else 0 := by
  classical
  let := collision_sigma_finite
  have hh : ⇑(clip hs H) =ᵐ[slab T] (Prod.fst ⁻¹' s).indicator (⇑H) :=
    MemLp.coeFn_toLp _
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with t ht
  filter_upwards [ht] with z hz
  by_cases h : t ∈ s <;> simp [hz,h]

theorem clip_inner (hs : MeasurableSet s) (H U : Space T) :
    inner ℝ H (clip hs U) = ∫ t in s, ∫ z, H (t,z) * U (t,z) ∂collisionLaw ∂times T := by
  let := collision_sigma_finite
  have hi : Integrable (fun p => H p * clip hs U p) (slab T) :=
    (Lp.memLp H).integrable_mul (Lp.memLp _)
  rw [inner_mul,integral_prod _ hi,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [clip_ae hs U] with t ht
  by_cases h : t ∈ s
  · rw [Set.indicator_of_mem h]
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    rw [hz,if_pos h]
  · rw [Set.indicator_of_notMem h]
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    filter_upwards [ht] with z hz
    rw [hz,if_neg h,mul_zero]

theorem clip_bound (hs : MeasurableSet s) (H : Space T) (w : ℝ → ℝ) :
    boundPair w (clip hs H) = ∫ t in s, w t * fiber H t ∂times T := by
  rw [boundPair,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [clip_ae hs H] with t ht
  have h := size_congr ht
  change w t * size collisionLaw (fun z => clip hs H (t,z)) = _
  rw [h]
  by_cases h' : t ∈ s <;> simp [h',fiber,size]

theorem point_bound (hw : MemLp w 2 (times T)) (hp : ∀ t, 0 ≤ w t)
    {H : Space T} (h : ∀ U : Space T, inner ℝ H U ≤ boundPair w U) :
    ∀ᵐ t ∂times T, fiber H t ≤ w t := by
  have he : (fun t => fiber H t ^ 2) ≤ᵐ[times T] (fun t => w t * fiber H t) := by
    refine ae_le_of_forall_setIntegral_le (fiber_mem H).integrable_sq
      (boundPair_int hw H) (fun s hs _ => ?_)
    have h' := h (clip hs H)
    rw [clip_inner hs,clip_bound hs] at h'
    simp only [fiber_sq]
    simpa only [sq] using h'
  filter_upwards [he] with t ht
  by_cases hz : 0 < fiber H t
  · rw [sq] at ht
    exact le_of_mul_le_mul_right ht hz
  · exact (not_lt.mp hz).trans (hp t)

end Transport

end Kinetic
end
