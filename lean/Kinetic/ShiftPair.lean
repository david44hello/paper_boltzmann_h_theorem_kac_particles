module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.GaussianSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem shift_pair_identity {δ : ℝ} (hd : 0 < δ)
    (hi : Integrable (fun k => gRel δ k))
    (hm : Integrable (fun k => gRel δ k * ‖k‖))
    (hu : (∫ k, gRel δ k) = 1) (h v : Vel) :
    Integrable (fun k => (gRel δ (k-h) - gRel δ (k-v)) * inner ℝ k (h-v)) ∧
    (∫ k, (gRel δ (k-h) - gRel δ (k-v)) * inner ℝ k (h-v)) = ‖h-v‖^2 := by
  have hlin : Integrable (fun k : Vel => gRel δ k * inner ℝ k (h-v)) := by
    have hc : Continuous (fun k : Vel => inner ℝ k (h-v)) := by
      fun_prop
    refine (hm.norm.mul_const ‖h-v‖).mono'
      (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with k
    change ‖gRel δ k * inner ℝ k (h-v)‖ ≤ ‖gRel δ k * ‖k‖‖ * ‖h-v‖
    rw [norm_mul, norm_mul, norm_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm k (h-v)) (norm_nonneg _)
  have hshift (a : Vel) :
      Integrable (fun k : Vel => gRel δ (k-a) * inner ℝ k (h-v)) ∧
      (∫ k : Vel, gRel δ (k-a) * inner ℝ k (h-v)) =
        (∫ k : Vel, gRel δ k * inner ℝ k (h-v)) + inner ℝ a (h-v) := by
    let F : Vel → ℝ := fun t => gRel δ t * inner ℝ (t+a) (h-v)
    have hF : Integrable F := by
      simp only [F, inner_add_left, mul_add]
      exact hlin.add (hi.mul_const (inner ℝ a (h-v)))
    let τ : Vel → Vel := fun k => k + -a
    have ht : MeasurePreserving τ volume volume :=
      measurePreserving_add_right (μ := (volume : Measure Vel)) (-a)
    have hmap : Integrable F (Measure.map τ volume) := by
      rw [ht.map_eq]
      exact hF
    have heq : (fun k : Vel => gRel δ (k-a) * inner ℝ k (h-v)) = F ∘ τ := by
      funext k
      simp only [Function.comp_apply, τ, F, ← sub_eq_add_neg, sub_add_cancel]
    rw [heq]
    constructor
    · exact (integrable_map_measure hmap.aestronglyMeasurable
        ht.measurable.aemeasurable).mp hmap
    · change (∫ k : Vel, F (τ k)) = _
      rw [← integral_map ht.measurable.aemeasurable hmap.aestronglyMeasurable,
        ht.map_eq]
      simp only [F, inner_add_left, mul_add]
      rw [integral_add hlin (hi.mul_const (inner ℝ a (h-v))),
        integral_mul_const, hu, one_mul]
  obtain ⟨ih, eh⟩ := hshift h
  obtain ⟨iv, ev⟩ := hshift v
  simp only [sub_mul]
  refine ⟨ih.sub iv, ?_⟩
  rw [integral_sub ih iv, eh, ev, add_sub_add_left_eq_sub,
    ← inner_sub_left, real_inner_self_eq_norm_sq]

end Kinetic
end
