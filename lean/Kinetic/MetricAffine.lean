module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricShift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

theorem affine_interval {k : ℝ} (hk : k ≠ 0) (d a b : ℝ) (hab : a ≤ b) :
    (fun x => k*x+d) ⁻¹' Icc (min (k*a+d) (k*b+d)) (max (k*a+d) (k*b+d)) = Icc a b := by
  ext x
  simp only [mem_preimage,mem_Icc]
  rcases lt_or_gt_of_ne hk with hn|hp
  · have h : k*b+d ≤ k*a+d := add_le_add_left (mul_le_mul_of_nonpos_left hab hn.le) _
    have hneg (u v : ℝ) : k*u ≤ k*v ↔ v ≤ u := by
      rw [← neg_le_neg_iff,← neg_mul,← neg_mul,mul_le_mul_iff_right₀ (neg_pos.mpr hn)]
    rw [min_eq_right h,max_eq_left h,add_le_add_iff_right,add_le_add_iff_right,
      hneg,hneg,and_comm]
  · have h : k*a+d ≤ k*b+d := by gcongr
    rw [min_eq_left h,max_eq_right h,add_le_add_iff_right,add_le_add_iff_right,
      mul_le_mul_iff_right₀ hp,mul_le_mul_iff_right₀ hp]

theorem affine_preserving {k : ℝ} (hk : k ≠ 0) (d a b : ℝ) (hab : a ≤ b) :
    MeasurePreserving (fun x => k*x+d) (ENNReal.ofReal |k| • volume.restrict (Ioc a b))
      (volume.restrict (Ioc (min (k*a+d) (k*b+d)) (max (k*a+d) (k*b+d)))) := by
  have h₁ : MeasurePreserving (fun x => k*x) (ENNReal.ofReal |k| • volume) volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_smul _ (by fun_prop)]
    exact Real.smul_map_volume_mul_left hk
  have h₂ : MeasurePreserving (fun x => k*x+d) (ENNReal.ofReal |k| • volume) volume :=
    (measurePreserving_add_right volume d).comp h₁
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Measure.restrict_smul]
  refine ⟨h₂.measurable,?_⟩
  rw [← affine_interval hk d a b hab,← Measure.restrict_map h₂.measurable measurableSet_Icc,
    h₂.map_eq]

theorem affine_integrable {k a b : ℝ} (hk : k ≠ 0) (d : ℝ) (hab : a ≤ b)
    {F : ℝ × Collision → ℝ}
    (hi : Integrable F ((volume.restrict
      (Ioc (min (k*a+d) (k*b+d)) (max (k*a+d) (k*b+d)))).prod collisionLaw)) :
    Integrable (fun p : ℝ × Collision => k * F (k*p.1+d,p.2))
      ((volume.restrict (Ioc a b)).prod collisionLaw) := by
  let := collision_sigma_finite
  have h := ((affine_preserving hk d a b hab).prod
    (MeasurePreserving.id collisionLaw)).integrable_comp_of_integrable hi
  rw [Measure.prod_smul_left,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hk)).ne' ENNReal.ofReal_ne_top] at h
  exact h.const_mul k

theorem affine_total {k a b : ℝ} (hk : k ≠ 0) (d : ℝ) (hab : a ≤ b)
    (D : ℝ → ℝ≥0∞) :
    total (fun x => ENNReal.ofReal |k| * D (k*x+d)) a b =
      total D (min (k*a+d) (k*b+d)) (max (k*a+d) (k*b+d)) := by
  have h : MeasurableEmbedding (fun x => k*x+d) :=
    ((Homeomorph.mulLeft₀ k hk).trans (Homeomorph.addRight d)).measurableEmbedding
  have hp := (affine_preserving hk d a b hab).lintegral_comp_emb h D
  rw [lintegral_smul_measure,smul_eq_mul] at hp
  rw [total,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact hp

end Transport

end Kinetic
end
