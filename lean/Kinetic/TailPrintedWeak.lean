module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedMild
public import Kinetic.MildPairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Printed
open Tail Weak Graze

variable {b : ℝ → ℝ} {γ M B : ℝ} {φ : Density}

/-- Test functions of linear growth as limits of functions with compact support and the same bounds. -/
theorem linear_approx {φ : Density} {B C : ℝ} (h : Mild φ B) (hC0 : 0 ≤ C) (hC : ∀ v, |φ v| ≤ C*(1+‖v‖)) :
    ∃ (ψ : ℕ → Density) (A : ℝ), (∀ n, IsTest (ψ n)) ∧ (∀ n, Mild (ψ n) A) ∧ Mild φ A ∧
      (∀ n v, |ψ n v| ≤ C*(1+‖v‖)) ∧ ∀ v, ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 v] φ := by
  let χ : ContDiffBump (0 : Vel) := ⟨1,2,by norm_num,by norm_num⟩
  have hχ : IsTest χ := ⟨χ.contDiff,χ.hasCompactSupport⟩
  obtain ⟨D,hD⟩ := Mild.of_test hχ
  have hB := h.nn
  have hD0 := hD.nn
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr1 (n) : r n ≤ 1 := by
    unfold r
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  let η (n : ℕ) (v : Vel) := χ (r n • v)
  let ψ (n : ℕ) (v : Vel) := φ v * η n v
  have hηs (n) : ContDiff ℝ ∞ (η n) := χ.contDiff.comp (contDiff_const_smul (r n))
  have hηd (n) (v : Vel) : fderiv ℝ (η n) v = r n • fderiv ℝ χ (r n • v) := by
    have h₁ : HasFDerivAt (fun v : Vel => r n • v) (r n • ContinuousLinearMap.id ℝ Vel) v :=
      (hasFDerivAt_id v).const_smul (r n)
    have h₂ := ((hD.smooth.differentiable (by simp) (r n • v)).hasFDerivAt.comp v h₁).fderiv
    change fderiv ℝ (η n) v = _ at h₂
    rw [h₂]
    ext x
    simp
  have hη0 (n v) : |η n v| ≤ 1 := by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hη1 (n v) : ‖fderiv ℝ (η n) v‖ ≤ D := by
    rw [hηd,norm_smul,Real.norm_of_nonneg (hr n).le]
    calc r n * ‖fderiv ℝ χ (r n • v)‖ ≤ 1 * D := mul_le_mul (hr1 n) (hD.der _) (norm_nonneg _) zero_le_one
      _ = D := one_mul D
  have hχ0 (x : Vel) (hx : 2 < ‖x‖) : fderiv ℝ χ x = 0 := by
    refine fderiv_of_notMem_tsupport (𝕜 := ℝ) ?_
    rw [χ.tsupport_eq,mem_closedBall_zero_iff]
    exact not_le.mpr hx
  have hout (n) (v : Vel) (hv : 2 < r n * ‖v‖) : fderiv ℝ (η n) v = 0 := by
    rw [hηd,hχ0,smul_zero]
    rwa [norm_smul,Real.norm_of_nonneg (hr n).le]
  have hin (n) (v : Vel) (hv : r n * ‖v‖ ≤ 2) : |φ v| * r n ≤ 3*C := by
    calc |φ v| * r n ≤ C*(1+‖v‖) * r n := mul_le_mul_of_nonneg_right (hC v) (hr n).le
      _ = C*(r n + r n * ‖v‖) := by ring
      _ ≤ C*(1+2) := by gcongr; exact hr1 n
      _ = _ := by ring
  have hφη (n) (v : Vel) : |φ v| * ‖fderiv ℝ (η n) v‖ ≤ 3*C*D := by
    rcases le_or_gt (r n * ‖v‖) 2 with hv | hv
    · rw [hηd,norm_smul,Real.norm_of_nonneg (hr n).le,← mul_assoc]
      exact mul_le_mul (hin n v hv) (hD.der _) (norm_nonneg _) (by positivity)
    · rw [hout n v hv,norm_zero,mul_zero]; positivity
  have hφη2 (n) (v w : Vel) (hwv : ‖w‖ ≤ ‖v‖) : |φ w| * ‖fderiv ℝ (η n) v - fderiv ℝ (η n) w‖ ≤ 3*C*D*‖v-w‖ := by
    rcases le_or_gt (r n * ‖w‖) 2 with hv | hv
    · rw [hηd,hηd,← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le,← mul_assoc]
      have h₁ := hD.lip (r n • v) (r n • w)
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le] at h₁
      have h₂ : D * (r n * ‖v-w‖) ≤ D * ‖v-w‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hr1 n)) hD0
      calc _ ≤ 3*C*(D*‖v-w‖) := mul_le_mul (hin n w hv) (h₁.trans h₂) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hout n w hv,hout n v (hv.trans_le (mul_le_mul_of_nonneg_left hwv (hr n).le)),sub_zero,norm_zero,mul_zero]; positivity
  have hη2 (n) (v w : Vel) : ‖fderiv ℝ (η n) v - fderiv ℝ (η n) w‖ ≤ D * ‖v-w‖ := by
    rw [hηd,hηd,← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le]
    have h₁ := hD.lip (r n • v) (r n • w)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le] at h₁
    have h₂ : D * (r n * ‖v-w‖) ≤ D * ‖v-w‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hr1 n)) hD0
    calc r n * ‖fderiv ℝ χ (r n • v) - fderiv ℝ χ (r n • w)‖ ≤ 1 * (D * ‖v-w‖) :=
          mul_le_mul (hr1 n) (h₁.trans h₂) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hd (n) (v : Vel) : fderiv ℝ (ψ n) v = φ v • fderiv ℝ (η n) v + η n v • fderiv ℝ φ v := by
    have := ((h.smooth.differentiable (by simp) v).hasFDerivAt.mul
      ((hηs n).differentiable (by simp) v).hasFDerivAt).fderiv
    exact this
  -- Lipschitz bounds from the derivative
  have lip {g : Density} (hg : ContDiff ℝ ∞ g) {L : ℝ} (hL : ∀ v, ‖fderiv ℝ g v‖ ≤ L) (v w : Vel) :
      |g v - g w| ≤ L * ‖v-w‖ := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
      (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => hL x)
      convex_univ (mem_univ _) (mem_univ _)
  let A := B + 2*(B*D) + 3*C*D
  have hA : B ≤ A := by
    have : 0 ≤ 2*(B*D) + 3*C*D := by positivity
    simp only [A]
    linarith
  refine ⟨ψ,A,fun n => ?_,fun n => ⟨h.smooth.mul (hηs n),by positivity,fun v => ?_,fun v w => ?_⟩,
    h.mono hA,fun n v => ?_,fun v => ?_⟩
  · have hs : HasCompactSupport (η n) := HasCompactSupport.comp_smul χ.hasCompactSupport (hr n).ne'
    exact ⟨h.smooth.mul (hηs n),hs.mul_left⟩
  · rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have h₁ := hφη n v
    have h₂ := mul_le_mul (hη0 n v) (h.der v) (norm_nonneg _) zero_le_one
    have : 0 ≤ 2*(B*D) := by positivity
    simp only [A]
    linarith
  · have key : ∀ v w : Vel, ‖w‖ ≤ ‖v‖ → ‖fderiv ℝ (ψ n) v - fderiv ℝ (ψ n) w‖ ≤ A*‖v-w‖ := by
      intro v w hwv
      rw [hd,hd]
      have e : φ v • fderiv ℝ (η n) v + η n v • fderiv ℝ φ v - (φ w • fderiv ℝ (η n) w + η n w • fderiv ℝ φ w) =
          (φ v - φ w) • fderiv ℝ (η n) v + φ w • (fderiv ℝ (η n) v - fderiv ℝ (η n) w) +
          ((η n v - η n w) • fderiv ℝ φ v + η n w • (fderiv ℝ φ v - fderiv ℝ φ w)) := by module
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
      simp only [norm_smul,Real.norm_eq_abs]
      have k₁ := mul_le_mul (lip h.smooth h.der v w) (hη1 n v) (norm_nonneg _) (by positivity)
      have k₂ := hφη2 n v w hwv
      have k₃ := mul_le_mul (lip (hηs n) (hη1 n) v w) (h.der v) (norm_nonneg _) (by positivity)
      have k₄ := mul_le_mul (hη0 n w) (h.lip v w) (norm_nonneg _) zero_le_one
      simp only [A]
      linarith
    rcases le_total ‖w‖ ‖v‖ with hh | hh
    · exact key v w hh
    · rw [norm_sub_rev,norm_sub_rev v w]; exact key w v hh
  · change |φ v * η n v| ≤ C*(1+‖v‖)
    rw [abs_mul]
    calc |φ v| * |η n v| ≤ C*(1+‖v‖) * 1 := mul_le_mul (hC v) (hη0 n v) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  · obtain ⟨N,hN⟩ := exists_nat_gt ‖v‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hν : ‖v‖ < (n:ℝ)+1 := by
      have : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hν)] with w hw
    have he : r n • w ∈ Metric.closedBall (0 : Vel) χ.rIn := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (hr n).le]
      change ((n:ℝ)+1)⁻¹ * ‖w‖ ≤ 1
      rw [inv_mul_le_one₀ (by positivity)]
      exact hw.le
    change φ w * χ (r n • w) = φ w
    rw [χ.one_of_mem_closedBall he,mul_one]

/-- The weak equation for test functions of linear growth. -/
theorem weak_linear (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Active K) {T : ℝ} {f : Path}
    (h : Sol γ K f T) {C : ℝ} (hφ : Mild φ B) (hC0 : 0 ≤ C) (hC : ∀ v, |φ v| ≤ C*(1+‖v‖)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) : IntegrableOn (fun r => pairing γ K φ (f r)) (Ioc s t) ∧
      (∫ v, φ v * f t v) - (∫ v, φ v * f s v) = ∫ r in Ioc s t, pairing γ K φ (f r) := by
  obtain ⟨ψ,A,h₁,h₂,h₃,h₄,h₅⟩ := linear_approx hφ hC0 hC
  have hK' := admits_of_active hK
  have hE := sol_energy h
  obtain ⟨hT,hfm,hadm,M,hM⟩ := hE
  have hev := evolves_of_sol h
  have hext := extends_active hl hg hK
  obtain ⟨D,hD0,hD⟩ := hext.bound A M
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hdm := sol_measurable hK' h
  have hfin := (sol_data h).2
  have hdi : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc s t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hdm hfin.ne) hsub
  have hgood : ∀ᵐ r ∂volume.restrict (Ioc s t), Admissible (f r) ∧ mass (f r) + energy (f r) ≤ M ∧
      prodD γ K (f r) < ⊤ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfin.ne),
      ae_restrict_mem measurableSet_Ioc] with r hr hm
    have := Ioc_subset_Icc_self (hsub hm)
    exact ⟨hadm r this,hM r this,hr⟩
  have hlim : ∀ᵐ r ∂volume.restrict (Ioc s t), Tendsto (fun n => pairing γ K (ψ n) (f r)) atTop
      (𝓝 (pairing γ K φ (f r))) := hgood.mono fun r hr => hext.limit ψ φ A h₂ h₃ h₅ _ hr.1 hr.2.2
  have hi (n) := (hev (ψ n) (h₁ n) s t hs hst ht).1
  have hb := (root_int hdi).const_mul D
  have hdom (n) : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖pairing γ K (ψ n) (f r)‖ ≤
      D * Real.sqrt (prodD γ K (f r)).toReal := hgood.mono fun r hr => hD _ (h₂ n) _ hr.1 hr.2.1 hr.2.2
  have hφm : AEStronglyMeasurable (fun r => pairing γ K φ (f r)) (volume.restrict (Ioc s t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) hlim
  refine ⟨hb.mono' hφm (hgood.mono fun r hr => hD _ h₃ _ hr.1 hr.2.1 hr.2.2),?_⟩
  have hR := tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable) hb hdom hlim
  have hL (r : ℝ) (hr : r ∈ Icc 0 T) : Tendsto (fun n => ∫ v, ψ n v * f r v) atTop (𝓝 (∫ v, φ v * f r v)) := by
    have hgi : Integrable fun v => C * (1+‖v‖) * f r v := by
      have ha := hadm r hr
      refine ((ha.2.2.1.add ha.2.2.2).const_mul (2*C)).mono' (((by fun_prop : Measurable fun v : Vel => C*(1+‖v‖)).mul ha.1).aestronglyMeasurable)
        (ae_of_all _ fun v => ?_)
      have h0 := ha.2.1 v
      rw [Real.norm_of_nonneg (by positivity)]
      have h₁ : 1+‖v‖ ≤ 2*(1+‖v‖^2) := by nlinarith [sq_nonneg (‖v‖-1),norm_nonneg v]
      calc C*(1+‖v‖)*f r v ≤ C*(2*(1+‖v‖^2))*f r v := by gcongr
        _ = _ := by simp only [Pi.add_apply]; ring
    refine tendsto_integral_of_dominated_convergence (fun v => C * (1+‖v‖) * f r v)
      (fun n => ((h₂ n).smooth.continuous.measurable.mul (hadm r hr).1).aestronglyMeasurable)
      hgi (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hadm r hr).2.1 v)]
      exact mul_le_mul_of_nonneg_right (h₄ n v) ((hadm r hr).2.1 v)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₅ v] with n hn
      rw [hn.eq_of_nhds]
  have hsm : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have htm : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  refine tendsto_nhds_unique ((hL t htm).sub (hL s hsm)) (hR.congr fun n => ?_)
  rw [← (hev (ψ n) (h₁ n) s t hs hst ht).2,test_difference (h₁ n) (hadm t htm).2.2.1 (hadm s hsm).2.2.1]

end Kinetic.Printed
end
