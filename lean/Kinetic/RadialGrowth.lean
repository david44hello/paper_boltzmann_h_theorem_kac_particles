module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialExtend
public import Kinetic.RadialSoft

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ R D T B : ℝ} {g : Path}

theorem Profile.growth (h : Profile γ T g) (hr : 0 < R) (hd : 1 ≤ D)
    (hb : ∀ τ ∈ Icc 0 T, clipped R (g τ) ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    clipped R (g t) ≤ 2 * (energy (g 0) + T * (4 * lossBound γ D (mass (g 0)) B)) := by
  have he := h.extend hr.le (soft_smooth hr) (soft_norm hr) le_rfl ht.1 ht.2
  obtain ⟨hi,hk⟩ := h.time_bound hr.le hd le_rfl ht.1 ht.2 hb
  have hj := (h.weighted_source hr.le (soft_smooth hr).continuous.measurable
    (soft_norm hr)).mono_measure (restrict_slab (le_refl 0) ht.2)
  have hu : (∫ z : Slab, soft R z.2 * source γ g z ∂(volume.restrict (Ioc 0 t)).prod volume)
      ≤ T * (4 * lossBound γ D (mass (g 0)) B) := by
    refine le_trans (integral_mono hj hi.norm ?_) hk
    intro z
    change soft R z.2 * source γ g z ≤ ‖cap R z.2 * source γ g z‖
    refine (le_abs_self _).trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (soft_bounds hr _).1,
      abs_of_nonneg (cap_nonneg hr.le _)]
    exact mul_le_mul_of_nonneg_right (soft_bounds hr _).2.1 (abs_nonneg _)
  linarith only [he,hu,cap_to_soft hr (h.int t ht) (h.nn t),
    soft_to_energy hr (h.int 0 h.zero) (h.nn 0) h.start]

end Radial

end Kinetic
end
