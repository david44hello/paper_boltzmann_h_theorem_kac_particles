module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricRecover

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def shift (s : ℝ) : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight s

theorem shift_preserving (s a b : ℝ) :
    MeasurePreserving (shift s) (volume.restrict (Ioc a b))
      (volume.restrict (Ioc (a+s) (b+s))) := by
  have hp : MeasurePreserving (shift s) volume volume := measurePreserving_add_right _ _
  have he : shift s ⁻¹' Ioc (a+s) (b+s) = Ioc a b := by
    ext t
    change t+s ∈ Ioc (a+s) (b+s) ↔ t ∈ Ioc a b
    simp
  refine ⟨hp.measurable,?_⟩
  rw [← he,← Measure.restrict_map hp.measurable measurableSet_Ioc,hp.map_eq]

theorem total_shift (s t : ℝ) (D : ℝ → ℝ≥0∞) :
    total (fun u => D (u+s)) 0 (t-s) = total D s t := by
  have H := (shift_preserving s 0 (t-s)).lintegral_comp_emb (shift s).measurableEmbedding D
  rw [zero_add,sub_add_cancel] at H
  exact H

theorem curve_shift {B : Kernel} {f : Path} {U : Flux} {T s t : ℝ}
    (h : CurveB B f U T) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    CurveB B (fun u => f (u+s)) (fun u => U (u+s)) (t-s) := by
  let := collision_sigma_finite
  have hc (u) (hu : u ∈ Icc 0 (t-s)) : u+s ∈ Icc 0 T :=
    ⟨add_nonneg hu.1 hs,by linarith [hu.2]⟩
  obtain ⟨C,hC⟩ := h.1.2.2.2
  refine ⟨⟨sub_pos.mpr hst, h.1.2.1.comp (show Measurable
    (fun p : ℝ × Vel => (p.1+s,p.2)) by fun_prop), fun u hu => h.1.2.2.1 _ (hc u hu),
    C,fun u hu => hC _ (hc u hu)⟩,
    h.2.1.comp (show Measurable (fun p : ℝ × Collision => (p.1+s,p.2)) by fun_prop),?_,?_⟩
  · exact (total_shift s t (fun τ => actionB B (f τ) (U τ) ^ (1/2:ℝ))).trans_lt
      ((lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt h.2.2.1)
  · intro a d ha had hd φ hφ
    obtain ⟨hi,he⟩ := h.2.2.2 (a+s) (d+s) (add_nonneg ha hs)
      (add_lt_add_left had _) (by linarith) φ hφ
    have hm := shift_preserving s a d
    refine ⟨(hm.prod (MeasurePreserving.id collisionLaw)).integrable_comp_of_integrable hi,
      he.trans (congrArg (· / 4) ?_)⟩
    exact (hm.integral_comp' (fun τ => ∫ z, U τ z * jump φ z ∂collisionLaw)).symm

end Transport

end Kinetic
end
