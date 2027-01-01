module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialTaylor
public import Kinetic.RadialSymmetry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T s t : ℝ} {g : Path} {φ : Density}

theorem Profile.source_identity (h : Profile γ T g) (hφ : IsTest φ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ v, φ v * (g t v - g s v)) =
      ∫ z : Slab, remainder φ z.2 * source γ g z ∂(volume.restrict (Ioc s t)).prod volume := by
  obtain ⟨χ,hχ,hb,he,_⟩ := smooth_cutoff
  have hq := remainder_quadratic hφ
  have hm := remainder_smooth hφ
  have hi := (h.source_test hq).mono_measure (restrict_slab hs ht)
  have ha := h.energy_bound.2.2.1
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  obtain ⟨it,jt,et⟩ := remainder_int hφ (ha t ht') (h.rad t ht')
  obtain ⟨is',js,es⟩ := remainder_int hφ (ha s hs') (h.rad s hs')
  have hl : (∫ v, φ v * (g t v - g s v)) =
      (∫ v, remainder φ v * g t v) - (∫ v, remainder φ v * g s v) := by
    simp_rw [mul_sub]
    rw [integral_sub it is',et,es,h.conserved t ht',h.conserved s hs',sub_sub_sub_cancel_right]
  rw [hl]
  refine tendsto_nhds_unique (((multiply_cutoff jt hχ hb he measurable_id).sub
    (multiply_cutoff js hχ hb he measurable_id)).congr' ?_) (multiply_cutoff hi hχ hb he measurable_snd)
  filter_upwards with n
  have htest : IsTest (fun v => χ n v * remainder φ v) :=
    ⟨(hχ n).1.mul hm,(hχ n).2.mul_right⟩
  have hqt : QuadraticTest (fun v => χ n v * remainder φ v) := by
    obtain ⟨_,C,hC,hbound⟩ := hq
    refine ⟨htest.1.continuous.measurable,C,hC,?_⟩
    intro v
    rw [norm_mul,Real.norm_of_nonneg (hb n v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb n v).2).trans (hbound v)
  simpa only [mul_assoc,id_eq] using h.test _ htest (h.source_test hqt) s t hs hst ht

theorem Profile.weak (h : Profile γ T g) :
    ContinuityB g (naturalFlux (power γ (fun _ => 1)) g) T := by
  let := collision_sigma_finite
  intro s t hs hst ht φ hφ
  have hq := remainder_quadratic hφ
  obtain ⟨hi,he⟩ := h.symmetry hq hs hst.le ht
  have hj := h.net_int hq hs hst.le ht
  have hk := (h.source_test hq).mono_measure (restrict_slab hs ht)
  have heq : directTermB γ (fun _ => 1) g (remainder φ) = directTermB γ (fun _ => 1) g φ := by
    ext p
    simp [directTermB,jump_rem]
  rw [heq] at hi he
  refine ⟨hi,?_⟩
  change _ = (∫ τ in Ioc s t, ∫ z, directTermB γ (fun _ => 1) g φ (τ,z) ∂collisionLaw) / 4
  rw [h.source_identity hφ hs hst.le ht,integral_prod _ hk, ← integral_prod _ hi,he,
    mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0), integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact (h.net_slice hq ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩).symm

theorem Profile.solution (h : Profile γ T g) : HSolB (power γ (fun _ => 1)) g T :=
  ⟨h.energy_bound,h.h0,h.finite,h.weak⟩

end Radial

end Kinetic
end
