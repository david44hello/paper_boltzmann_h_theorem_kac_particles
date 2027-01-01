module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauMomentBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem directTermL_integrable {V : CurrentL} {μ : Measure (ℝ × Pair)}
    (hv : Measurable (Function.uncurry V)) (hi : Integrable (arcCurrent V) μ)
    {φ : Density} (h : IsTest φ) (i : Fin 3) :
    Integrable (directTermL V φ i) μ := by
  obtain ⟨M,hM,hd,hl⟩ := compact_test_bound h
  refine (hi.const_mul M).mono' (directTermL_measurable hv h i).aestronglyMeasurable ?_
  filter_upwards with p
  rw [directTermL,norm_mul,Real.norm_eq_abs (testL φ p.2 i)]
  refine (mul_le_mul (PiLp.norm_apply_le (V p.1 p.2) i)
    (testL_component_bound h.1 hM hd hl p.2 i) (abs_nonneg _) (norm_nonneg _)).trans ?_
  have h₁ := le_mul_of_one_le_right (show 0 ≤ ‖p.2.2‖ * min ‖p.2.2‖ 1 by positivity)
    (arcLog_one p.2)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) hM

theorem moment_ibp {γ : ℝ} {f : Path} {G : CurrentL} {φ : Density} (h : IsTest φ)
    (i : Fin 3) {τ : ℝ} (hg : AngularGradient (f τ) (G τ))
    (hi : Integrable (fun z => directTermL (naturalL γ G) φ i (τ,z) -
      nearTermL (naturalL γ G) φ i (τ,z)))
    (hj : Integrable (fun z => farTermL γ f φ i (τ,z))) :
    (∫ z, directTermL (naturalL γ G) φ i (τ,z) - nearTermL (naturalL γ G) φ i (τ,z)) =
      ∫ z, farTermL γ f φ i (τ,z) := by
  let ψ := fun z => outerRateL γ z * testL φ z i
  have e₁ (z) : directTermL (naturalL γ G) φ i (τ,z) - nearTermL (naturalL γ G) φ i (τ,z) =
      -(ψ z * G τ z i) := by
    simp only [nearTermL,directTermL,naturalL,PiLp.smul_apply,smul_eq_mul,ψ,outerRateL]
    ring
  have e₂ (z) : rotationD ψ z i * binaryDensity (f τ) z = farTermL γ f φ i (τ,z) := by
    rw [show rotationD ψ z i = _ from angular_cut_product (smooth_testL h.1 i)
      (outerRateL_smooth γ) (outerRateL_angular γ) z i]
    rfl
  have h₁ : Integrable (fun z => ψ z * G τ z i) := by
    apply hi.neg.congr
    filter_upwards with z
    simp only [Pi.neg_apply,e₁,neg_neg]
  have h₂ : Integrable (fun z => rotationD ψ z i * binaryDensity (f τ) z) := by
    simp_rw [e₂]
    exact hj
  have h₃ := extended_angular_test (φ := ψ) hg ((outerRateL_smooth γ).mul (smooth_testL h.1 i)) i h₁ h₂
  simp_rw [e₁,integral_neg, h₃,neg_neg,e₂]

theorem moment_exchange {γ : ℝ} {f : Path} {G : CurrentL} {φ : Density} (h : IsTest φ)
    (i : Fin 3) {μ : Measure ℝ} [SFinite μ]
    (hg : ∀ᵐ τ ∂μ, AngularGradient (f τ) (G τ))
    (hi : Integrable (directTermL (naturalL γ G) φ i) (μ.prod volume))
    (hj : Integrable (nearTermL (naturalL γ G) φ i) (μ.prod volume))
    (hk : Integrable (farTermL γ f φ i) (μ.prod volume)) :
    (∫ p, directTermL (naturalL γ G) φ i p ∂μ.prod volume) =
      (∫ p, nearTermL (naturalL γ G) φ i p ∂μ.prod volume) +
      (∫ p, farTermL γ f φ i p ∂μ.prod volume) := by
  have hd : Integrable (fun p => directTermL (naturalL γ G) φ i p -
      nearTermL (naturalL γ G) φ i p) (μ.prod volume) := hi.sub hj
  rw [add_comm,← sub_eq_iff_eq_add,← integral_sub hi hj,integral_prod _ hd,integral_prod _ hk]
  apply integral_congr_ae
  filter_upwards [hg,hd.prod_right_ae,hk.prod_right_ae] with τ hτ hx hy
  exact moment_ibp h i hτ hx hy

end Kinetic
end
