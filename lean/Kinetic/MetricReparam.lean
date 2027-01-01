module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSegment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def run (U : Flux) (k d : ℝ) : Flux := fun t z => k * U (k*t+d) z

variable {B : Kernel} {E a b s t k d : ℝ} {g : Path} {U : Flux}

theorem length_invariant (B : Kernel) (g : Path) (U : Flux)
    (hk : k ≠ 0) (d : ℝ) (hab : a ≤ b) :
    total (lengthRate B (fun t => g (k*t+d)) (run U k d)) a b =
      total (lengthRate B g U) (min (k*a+d) (k*b+d)) (max (k*a+d) (k*b+d)) := by
  refine Eq.trans ?_ (affine_total hk d hab (lengthRate B g U))
  apply lintegral_congr
  intro t
  unfold lengthRate run
  rw [scaled_action,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem Leg.oriented (h : Leg B E a b g U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hne : s ≠ t) {φ : Density} (hφ : IsTest φ) :
    Integrable (tested U φ) ((volume.restrict (Ioc (min s t) (max s t))).prod collisionLaw) ∧
    (∫ v, φ v * (g t v - g s v)) =
      (∫ τ in s..t, ∫ z, tested U φ (τ,z) ∂collisionLaw) / 4 := by
  rcases lt_or_gt_of_ne hne with hh|hh
  · rw [min_eq_left hh.le,max_eq_right hh.le,intervalIntegral.integral_of_le hh.le]
    exact h.evolves s t hs.1 hh ht.2 φ hφ
  rw [min_eq_right hh.le,max_eq_left hh.le,intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hh.le,neg_div]
  obtain ⟨hi,he⟩ := h.evolves t s ht.1 hh hs.2 φ hφ
  refine ⟨hi,?_⟩
  rw [← he,← integral_neg]
  simp only [← mul_neg,neg_sub]

theorem Leg.reparam {p q : ℝ} (h : Leg B E a b g U) (hk : k ≠ 0)
    (hc : ∀ t ∈ Icc p q, k*t+d ∈ Icc a b) :
    Leg B E p q (fun t => g (k*t+d)) (run U k d) := by
  have hm : Measurable (fun t : ℝ => k*t+d) := by fun_prop
  refine ⟨h.meas.comp ((hm.comp measurable_fst).prodMk measurable_snd),
    measurable_const.mul (h.current.comp ((hm.comp measurable_fst).prodMk measurable_snd)),
    fun t ht => h.ball _ (hc t ht),?_⟩
  intro s t hs hst ht φ hφ
  have hne : k*s+d ≠ k*t+d := fun he => hst.ne (mul_left_cancel₀ hk (add_right_cancel he))
  obtain ⟨hi,he⟩ := h.oriented (hc s ⟨hs,hst.le.trans ht⟩) (hc t ⟨hs.trans hst.le,ht⟩) hne hφ
  constructor
  · refine (affine_integrable hk d hst.le hi).congr ?_
    filter_upwards with x
    simp only [tested,run,mul_assoc]
  · refine he.trans (congrArg (· / 4) ?_)
    rw [← intervalIntegral.smul_integral_comp_mul_add,intervalIntegral.integral_of_le hst.le,
      smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [← integral_const_mul]
    simp only [tested,run,mul_assoc]

end Transport

end Kinetic
end
