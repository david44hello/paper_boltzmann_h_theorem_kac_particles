module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricFiber

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {T : ℝ} {w : ℝ → ℝ}

def boundPair (w : ℝ → ℝ) (U : Space T) := ∫ t, w t * fiber U t ∂times T

theorem boundPair_int (hw : MemLp w 2 (times T)) (U : Space T) :
    Integrable (fun t => w t * fiber U t) (times T) :=
  hw.integrable_mul (fiber_mem U)

theorem boundPair_le (hw : MemLp w 2 (times T)) (U : Space T) :
    boundPair w U ≤ size (times T) w * ‖U‖ := by
  simpa only [fiber_norm,boundPair] using size_product hw (fiber_mem U)

theorem boundPair_smul (w : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (U : Space T) :
    boundPair w (c • U) = c * boundPair w U := by
  rw [boundPair,boundPair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [fiber_smul U c] with t h
  rw [h,abs_of_pos hc,mul_left_comm]

theorem boundPair_add (hw : MemLp w 2 (times T)) (hp : ∀ t, 0 ≤ w t) (U V : Space T) :
    boundPair w (U+V) ≤ boundPair w U + boundPair w V := by
  rw [boundPair,boundPair,boundPair,← integral_add (boundPair_int hw U) (boundPair_int hw V)]
  refine integral_mono_ae (boundPair_int hw _) ((boundPair_int hw U).add
    (boundPair_int hw V)) ?_
  filter_upwards [fiber_add U V] with t h
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h (hp t)

theorem extend_functional (hw : MemLp w 2 (times T)) (hp : ∀ t, 0 ≤ w t)
    (S : Submodule ℝ (Space T)) (f : S →ₗ[ℝ] ℝ)
    (hf : ∀ x : S, f x ≤ boundPair w (x : Space T)) :
    ∃ H : Space T, (∀ x : S, inner ℝ H (x : Space T) = f x) ∧
      ∀ x : Space T, inner ℝ H x ≤ boundPair w x := by
  obtain ⟨g,hg,h⟩ := exists_extension_of_le_sublinear ⟨S,f⟩ (boundPair w) (boundPair_smul w)
    (boundPair_add hw hp) hf
  have hbound (U : Space T) : ‖g U‖ ≤ size (times T) w * ‖U‖ := by
    have hu (V : Space T) := (h V).trans (boundPair_le hw V)
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨neg_le.mp (by simpa only [map_neg,norm_neg] using hu (-U)),hu U⟩
  let L := g.mkContinuous _ hbound
  let H := (InnerProductSpace.toDual ℝ (Space T)).symm L
  have he (x : Space T) : inner ℝ H x = g x := InnerProductSpace.toDual_symm_apply
  exact ⟨H,fun x => (he _).trans (hg x),fun x => (he x).trans_le (h x)⟩

end Transport

end Kinetic
end
