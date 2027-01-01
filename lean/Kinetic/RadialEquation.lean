module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialUncut
public import Kinetic.RadialTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {T γ : ℝ} {f g : Path}

theorem f_slab (h : Matter.HomSolution (Matter.power γ) (Icc 0 T) f)
    (hc : ∀ t ∈ Icc 0 T, mass (f t) = mass (f 0)) :
    Integrable (Function.uncurry f) (slab T) := by
  have hf := h.measurable
  rw [← slab_eq] at hf
  unfold slab at *
  rw [integrable_prod_iff hf]
  refine ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht => h.integrable t ht, ?_⟩
  apply (integrable_const (mass (f 0))).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← hc t ht]
  refine integral_congr_ae ?_
  filter_upwards [h.nonneg t ht] with v hv
  exact (Real.norm_of_nonneg hv).symm

theorem homogeneous_product {φ : Density} {ρ : ℝ → ℝ} (hφ : IsTest φ) (hρ : testTime T ρ) :
    Matter.HomTest (Icc 0 T) (fun p => ρ p.1 * φ p.2) := by
  have hs : tsupport (fun p : Slab => ρ p.1 * φ p.2) ⊆ tsupport ρ ×ˢ tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro p hp
    exact ⟨subset_closure (left_ne_zero_of_mul hp), subset_closure (right_ne_zero_of_mul hp)⟩
  refine ⟨(hρ.1.comp contDiff_fst).mul (hφ.1.comp contDiff_snd),
    (hρ.2.1.isCompact.prod hφ.2.isCompact).of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  rw [interior_Icc]
  exact hs.trans (Set.prod_mono hρ.2.2 (subset_univ _))


def source (γ : ℝ) (f : Path) (z : Slab) := Matter.Q (Matter.power γ) (f z.1) z.2

set_option maxHeartbeats 480000 in
theorem transfer_ae (h : Matter.HomSolution (Matter.power γ) (Icc 0 T) f)
    (hm : Measurable (Function.uncurry g)) (hn : ∀ t v, 0 ≤ g t v)
    (he : ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t) (hq : Measurable (source γ g)) :
    Function.uncurry f =ᵐ[slab T] Function.uncurry g ∧
      source γ f =ᵐ[slab T] source γ g := by
  have hf := h.measurable.aemeasurable
  rw [← slab_eq] at hf
  have hae : Function.uncurry f =ᵐ[slab T] Function.uncurry g :=
    equiv_from_slices hf hm.aemeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => he t ht)
  have hd (b : Bool) : AEMeasurable
      (fun z : Slab => (Matter.collision (Matter.power γ) (f z.1) b z.2).toReal) (slab T) := by
    have h₁ := (h.rates b).2.aestronglyMeasurable.aemeasurable
    rw [← slab_eq] at h₁
    have h₂ : AEMeasurable (fun z => 1 + Function.uncurry f z) (slab T) :=
      aemeasurable_const.add hf
    refine (h₁.mul h₂).congr ?_
    filter_upwards [hae] with z hz
    have hh : 0 ≤ Function.uncurry f z := by rw [hz]; exact hn _ _
    change _ / (1 + Function.uncurry f z) * (1 + Function.uncurry f z) = _
    exact div_mul_cancel₀ _ (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hh))
  have hqf : AEMeasurable (source γ f) (slab T) := (hd true).sub (hd false)
  refine ⟨hae,equiv_from_slices hqf hq.aemeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact Q_congr γ (he t ht)

end Radial

end Kinetic
end
