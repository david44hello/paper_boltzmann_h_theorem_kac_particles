module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauPreserve

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem gaussian_ratio_bound {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4) (k : Vel) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Vel, 0 < ‖y‖ → (gRel δ (k-y))^2 ≤ B * radialPower a y := by
  let r := max δ ‖k‖
  let A := (4 * Real.pi * δ^2)^(-3/2:ℝ)
  have hr : δ ≤ r := le_max_left _ _
  have hr' : 0 < r^(-a) := Real.rpow_pos_of_pos (hd.trans_le hr) _
  refine ⟨A^2 / r^(-a) * Real.exp 24,by positivity,?_⟩
  intro y hy
  have h := outer_power_gaussian ha hu hd hr hy (norm_nonneg (k-y))
    ((norm_le_norm_add_norm_sub k y).trans (add_le_add (le_max_right _ _) le_rfl))
  have he : Real.exp (-‖k-y‖^2/(4*δ^2)) ^ 2 ≤
      Real.exp (-(3:ℝ)/16 * (‖k-y‖/δ)^2) := by
    rw [sq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    field_simp
    nlinarith [sq_nonneg ‖k-y‖]
  rw [gRel,mul_pow]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg A)).trans ?_
  unfold radialPower
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ A^2/r^(-a) by positivity) using 1
  · field_simp
  · ring

theorem gaussian_gradient_integrable {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    {F G : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hg : Measurable G) (hfin : scalarAction (-a) F G < ⊤) (c k : Vel) :
    Integrable (fun z => smoothWeight δ c k z * G z) := by
  obtain ⟨B,hB,h⟩ := gaussian_ratio_bound hd ha hu k
  obtain ⟨hi,he⟩ := scalar_energy_real hm hp hg hfin
  let A := (Real.pi*δ^2)^(-3/2:ℝ)
  have h₀ (z) : 0 ≤ A^2*B * F z := mul_nonneg (mul_nonneg (sq_nonneg _) hB) (hp _)
  refine (weighted_cs (hf.const_mul (A^2*B)) hi (ae_of_all _ h₀)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    ((measurable_smoothWeight δ c k).mul hg).aestronglyMeasurable ?_ le_rfl).1
  filter_upwards [he,pair_norm_pos] with z hz hn
  have hc := center_bound hd (c-z.1)
  have hw := mul_le_mul (pow_le_pow_left₀ hc.1.le hc.2 2) (h z.2 hn) (sq_nonneg _) (sq_nonneg _)
  change (smoothWeight δ c k z * G z)^2 ≤ A^2*B*F z * (scalarEnergy a F G z).toReal
  rw [smoothWeight, mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq ?_
  change A^2 * (B * radialPower a z.2) * G z^2 = _
  rw [mul_assoc (A^2),mul_assoc B,hz]
  ring

theorem derivative_kernel_integrable {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (i : Fin 3) (x : Pair) : Integrable (fun z => kernelDerivative δ i x z * F z) := by
  obtain ⟨C,hC,h⟩ := gRel_lipschitz δ hd
  have hm : Measurable (kernelDerivative δ i x) := by
    unfold kernelDerivative gCenter gRel
    fun_prop
  apply hf.bdd_mul (c := (Real.pi*δ^2)^(-3/2:ℝ) * (C*‖tangent i x.2‖)) hm.aestronglyMeasurable
  filter_upwards with z
  let v := tangent i x.2
  let y := x.2-z.2
  have he : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hh := (gRel_along hd he).tendsto_slope_zero_right.norm
  rw [zero_smul,add_zero] at hh
  rw [kernelDerivative,norm_mul,Real.norm_of_nonneg (center_bound hd _).1.le]
  refine mul_le_mul (center_bound hd _).2 (le_of_tendsto hh ?_) (norm_nonneg _) (by positivity)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [zero_add,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht']
  rw [inv_mul_le_iff₀ ht']
  refine (h _ _).trans_eq ?_
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht'.le]
  ring

end Kinetic
end
