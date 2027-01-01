module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialFullWeight
public import Kinetic.CollisionSymmetry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T s t : ℝ} {g : Path} {φ : Density}

def net (γ : ℝ) (g : Path) (φ : Density) (p : ℝ × Collision) :=
  weighted γ true (g p.1) φ p.2 - weighted γ false (g p.1) φ p.2

theorem net_meas (hm : Measurable (Function.uncurry g)) (γ : ℝ)
    (hφ : Measurable φ) : Measurable (net γ g φ) :=
  (((probe_meas hφ).comp measurable_snd).mul (side_meas hm γ true)).sub
    (((probe_meas hφ).comp measurable_snd).mul (side_meas hm γ false))

theorem Profile.net_int (h : Profile γ T g) (hφ : QuadraticTest φ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Integrable (net γ g φ) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let := collision_sigma_finite
  obtain ⟨A,hA⟩ := h.weighted_test hφ
  have hi (b : Bool) : Integrable (fun p : ℝ × Collision => weighted γ b (g p.1) φ p.2)
      ((volume.restrict (Ioc s t)).prod collisionLaw) := by
    have hm : Measurable (fun p : ℝ × Collision => weighted γ b (g p.1) φ p.2) :=
      ((probe_meas hφ.1).comp measurable_snd).mul (side_meas h.meas γ b)
    exact (uniform_integral (C := A) hs hst ht hm (fun r hr => hA r hr b)).1
  exact (hi true).sub (hi false)

theorem Profile.net_slice (h : Profile γ T g) (hφ : QuadraticTest φ)
    {τ : ℝ} (ht : τ ∈ Icc 0 T) :
    (∫ z, net γ g φ (τ,z) ∂collisionLaw) = ∫ v, φ v * source γ g (τ,v) := by
  obtain ⟨_,hA⟩ := h.weighted_test hφ
  have hi b := (hA τ ht b).1
  have hj b := local_int (slice_measurable h.meas τ) (h.nn τ) (hi b)
  unfold net
  rw [integral_sub (hi true) (hi false), ← (hj true).2, ← (hj false).2,
    ← integral_sub (hj true).1 (hj false).1]
  simp only [localTerm,source,Matter.Q,mul_sub]

theorem Profile.local_test (h : Profile γ T g) (hφ : QuadraticTest φ) (b : Bool) :
    Integrable (fun z : Slab => localTerm γ b (g z.1) φ z.2) (slab T) := by
  have ha : QuadraticTest (fun v => |φ v|) := by
    obtain ⟨hm,C,hC,hb⟩ := hφ
    exact ⟨hm.abs,C,hC,fun v => by simpa only [Real.norm_eq_abs,abs_abs] using hb v⟩
  obtain ⟨A,hA⟩ := h.weighted_test ha
  obtain ⟨_,hB⟩ := h.weighted_test hφ
  have hm : Measurable (fun z : Slab => localTerm γ b (g z.1) φ z.2) :=
    (hφ.1.comp measurable_snd).mul (rate_meas h.meas γ b).ennreal_toReal
  rw [slab,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine (uniform_integral (C := A) le_rfl h.pos.le le_rfl hm ?_).1
  intro τ hτ
  have hj := local_int (slice_measurable h.meas τ) (h.nn τ) (hB τ hτ b).1
  refine ⟨hj.1,?_⟩
  have he (v) : ‖localTerm γ b (g τ) φ v‖ = localTerm γ b (g τ) (fun v => |φ v|) v := by
    rw [localTerm,localTerm,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [he]
  rw [(local_int (slice_measurable h.meas τ) (h.nn τ) (hA τ hτ b).1).2]
  have hi := (hA τ hτ b).1
  exact (integral_mono hi hi.norm (fun z => (le_abs_self _).trans_eq
    (Real.norm_eq_abs _).symm)).trans (hA τ hτ b).2

theorem Profile.source_test (h : Profile γ T g) (hφ : QuadraticTest φ) :
    Integrable (fun p : Slab => φ p.2 * source γ g p) (slab T) := by
  refine ((h.local_test hφ true).sub (h.local_test hφ false)).congr ?_
  filter_upwards with p
  simp only [Pi.sub_apply,localTerm,source,Matter.Q,mul_sub]

end Radial

end Kinetic
end
