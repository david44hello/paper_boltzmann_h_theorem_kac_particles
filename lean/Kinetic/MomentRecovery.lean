module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MomentCutoff

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def VanishingTests (f g : Density) :=
  ∀ p φ M, MomentTests p φ M →
    Tendsto (fun n => ∫ v, φ n v * (f v - g v)) atTop (𝓝 0)

theorem moment_recovery {f g : Density} (hf : Admissible f) (hg : Admissible g)
    (h : VanishingTests f g) {p : Density} {φ : ℕ → Density} {M : ℝ}
    (ht : MomentTests p φ M)
    (hi : Integrable (fun v => p v * f v)) (hj : Integrable (fun v => p v * g v)) :
    (∫ v, p v * f v) = ∫ v, p v * g v := by
  have hlim := h p φ M ht
  obtain ⟨_,_,_,hφ,he,hb,_⟩ := ht
  rw [← sub_eq_zero,← integral_sub hi hj]
  refine tendsto_nhds_unique ?_ hlim
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((hφ n).1.continuous.measurable.mul (hf.1.sub hg.1)).aestronglyMeasurable)
    (hi.sub hj).norm ?_ ?_
  · intro n
    filter_upwards with v
    simp only [Real.norm_eq_abs,Pi.sub_apply,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb n v) (abs_nonneg _)
  · filter_upwards with v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he v] with n hn
    simp only [hn.eq_of_nhds,mul_sub]

theorem linear_moment {f : Density} (hf : Admissible f) (L : Vel →L[ℝ] ℝ) :
    Integrable (fun v => L v * f v) ∧ (∫ v, L v * f v) = L (momentum f) := by
  have hi : Integrable (fun v : Vel => f v • v) := by
    refine (hf.2.2.1.add hf.2.2.2).mono' (hf.1.smul measurable_id).aestronglyMeasurable ?_
    filter_upwards with v
    change ‖f v • v‖ ≤ f v + ‖v‖^2 * f v
    rw [norm_smul, Real.norm_of_nonneg (hf.2.1 v)]
    have he : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (2*‖v‖-1)]
    exact (mul_le_mul_of_nonneg_left he (hf.2.1 v)).trans_eq (by ring)
  have he : (fun v => L v * f v) = fun v => L (f v • v) := by
    funext v
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [he]
  refine ⟨(hi.norm.const_mul ‖L‖).mono' ?_ ?_,L.integral_comp_comm hi⟩
  · exact (L.continuous.measurable.comp (hf.1.smul measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun v => L.le_opNorm _

theorem recover_moments {f g : Density} (hf : Admissible f) (hg : Admissible g)
    (h : VanishingTests f g) : SameMoments f g := by
  refine ⟨?_,?_,?_⟩
  · have hl (z) : testL (fun _ => 1) z = 0 := by
      ext i
      rw [testL_component constant_approx.1]
      simp
    obtain ⟨φ,M,ht⟩ := moment_tests constant_approx.1 (fun z => by simp [jump,pairTest]) hl
      (fun r hr hu => ⟨1,zero_le_one,by simpa using pow_le_one₀ hr.le hu (n := 2),
        fun _ => one_mul _⟩)
    simpa only [mass,one_mul] using moment_recovery hf hg h ht
      (by simpa using hf.2.2.1) (by simpa using hg.2.2.1)
  · ext i
    let L := (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)
    obtain ⟨φ,M,ht⟩ := moment_tests L.contDiff (jump_momentum L) (rotationD_pair L)
      (fun r hr hu => ⟨r⁻¹,by positivity,by rw [sq,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]; exact hu,
        fun v => by rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ hr.ne']⟩)
    have e := moment_recovery hf hg h ht (linear_moment hf L).1 (linear_moment hg L).1
    exact (linear_moment hf L).2.symm.trans (e.trans (linear_moment hg L).2)
  · obtain ⟨φ,M,ht⟩ := moment_tests (contDiff_norm_sq ℝ) jump_energy rotationD_energy
      (fun r hr _ => ⟨(r^2)⁻¹,by positivity,(inv_mul_cancel₀ (by positivity : r^2 ≠ 0)).le,
        fun v => by rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow,
          inv_mul_cancel_left₀ (by positivity : r^2 ≠ 0)]⟩)
    exact moment_recovery hf hg h ht hf.2.2.2 hg.2.2.2

end Kinetic
end
