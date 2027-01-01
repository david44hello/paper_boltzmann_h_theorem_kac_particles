module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedLevel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze

variable {β : ℝ → ℝ} {R x : ℝ}

/-- The rate Λ_R at which a particle with the speed `x` loses energy above the level `R`. -/
def levelRate (β : ℝ → ℝ) (R x : ℝ) : ℝ := ∫ θ in Ioo (0:ℝ) Real.pi, β θ * lossLevel R x (bow θ) * Real.sin θ / 2

theorem lossLevel_le (hR : 0 < R) {θ : ℝ} (R x : ℝ) : lossLevel R x θ ≤ θ^2 * x^2 * rise1 (x^2/R^2) := min_le_left _ _

theorem loss_meas (R x : ℝ) : Measurable (lossLevel R x) := by unfold lossLevel; fun_prop

theorem weight_rise (ha : 0 ≤ x) : x*rise2 x ≤ 320*rise1 x := by
  rcases le_total x 1 with h | h
  · have h₁ := rise1_low ha
    rw [min_eq_left h] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (rise2_pow ha) ha
    calc x*rise2 x ≤ x*x^4 := h₂
      _ ≤ _ := by linarith
  · have := unit_low ha h
    have := (rise2_half ha).2
    linarith

theorem kappa_eq (hR : 0 < R) (x : ℝ) : kappaLevel R x = x^2/R^2 * rise2 (x^2/R^2) := by unfold kappaLevel; ring

theorem kappa_loss (hR : 0 < R) (hx : 0 ≤ x) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2) :
    θ^2*(x^2*kappaLevel R x) ≤ 320*lossLevel R x θ := by
  have ha : 0 ≤ x^2/R^2 := by positivity
  have h₁ := weight_rise ha
  have hk0 := kappaLevel_nn R x
  rw [lossLevel,mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ?_ ?_
  · rw [kappa_eq hR]
    calc θ^2*(x^2*(x^2/R^2*rise2 (x^2/R^2))) ≤ θ^2*(x^2*(320*rise1 (x^2/R^2))) := by gcongr
      _ = _ := by ring
  · have h₂ := (rise2_half ha).1
    have es : Real.sqrt (x^2/R^2) = x/R := by rw [← div_pow,Real.sqrt_sq (by positivity)]
    have h₃ : x^2*kappaLevel R x ≤ R*x := by
      rw [kappa_eq hR]
      rcases le_total x R with h | h
      · have := (rise2_half ha).2
        calc x^2*(x^2/R^2*rise2 (x^2/R^2)) ≤ x^2*1 := by gcongr
          _ ≤ _ := by nlinarith
      · have hx0 : 0 < x := by linarith
        have h₄ := rise2_root ha
        rw [es] at h₄
        have h₅ : x^2/R^2*rise2 (x^2/R^2) ≤ R/x := by
          rw [le_div_iff₀ hx0]
          calc x^2/R^2*rise2 (x^2/R^2)*x = R*(x^2/R^2*(x/R)*rise2 (x^2/R^2)) := by field_simp
            _ ≤ R*1 := by gcongr
            _ = R := mul_one R
        calc x^2*(x^2/R^2*rise2 (x^2/R^2)) ≤ x^2*(R/x) := by gcongr
          _ = R*x := by field_simp
    have hθ2 : θ ≤ 2 := h1.trans (by linarith [Real.pi_lt_four])
    calc θ^2*(x^2*kappaLevel R x) ≤ θ^2*(R*x) := by gcongr
      _ = θ*θ*(R*x) := by ring
      _ ≤ 2*θ*(R*x) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h0 (mul_nonneg hR.le hx)]

/-- The angular weights that occur. -/
structure Soft (β : ℝ → ℝ) : Prop where
  meas : Measurable β
  nn : ∀ θ, 0 ≤ β θ
  fin : bowMoment β < ⊤

theorem bow_range {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) : 0 ≤ bow θ ∧ bow θ ≤ Real.pi/2 :=
  (part_bow θ hθ.1.le hθ.2.le).2

theorem moment_real (h : Soft β) : IntegrableOn (fun θ => β θ * bow θ^2 * Real.sin θ/2) (Ioo 0 Real.pi) ∧
    (∫ θ in Ioo (0:ℝ) Real.pi, β θ * bow θ^2 * Real.sin θ/2) = (bowMoment β).toReal := by
  have hm : Measurable fun θ => β θ * bow θ^2 * Real.sin θ/2 := ((h.meas.mul (bow_meas.pow_const 2)).mul Real.measurable_sin).div_const 2
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)] fun θ => β θ * bow θ^2 * Real.sin θ/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have := Real.sin_pos_of_mem_Ioo hθ
    have := h.nn θ
    positivity
  have hi : IntegrableOn (fun θ => β θ * bow θ^2 * Real.sin θ/2) (Ioo 0 Real.pi) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn]
    exact h.fin
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  rfl

theorem rate_integrable (h : Soft β) (hR : 0 < R) (hx : 0 ≤ x) :
    IntegrableOn (fun θ => β θ * lossLevel R x (bow θ) * Real.sin θ/2) (Ioo 0 Real.pi) := by
  have hm : Measurable fun θ => β θ * lossLevel R x (bow θ) * Real.sin θ/2 :=
    ((h.meas.mul ((loss_meas R x).comp bow_meas)).mul Real.measurable_sin).div_const 2
  refine ((moment_real h).1.const_mul (x^2*rise1 (x^2/R^2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have h₁ := Real.sin_pos_of_mem_Ioo hθ
  have h₂ := h.nn θ
  have h₃ := lossLevel_nn hR hx (bow_range hθ).1
  rw [Real.norm_of_nonneg (by positivity)]
  have h₄ := lossLevel_le hR (θ := bow θ) R x
  calc β θ * lossLevel R x (bow θ) * Real.sin θ/2 ≤ β θ * (bow θ^2*x^2*rise1 (x^2/R^2)) * Real.sin θ/2 := by gcongr
    _ = _ := by ring

/-- Bounds of the rate. -/
theorem rate_bounds (h : Soft β) (hR : 0 < R) (hx : 0 ≤ x) : 0 ≤ levelRate β R x ∧
    levelRate β R x ≤ (bowMoment β).toReal*(x^2*rise1 (x^2/R^2)) ∧ (bowMoment β).toReal*(x^2*kappaLevel R x) ≤ 320*levelRate β R x := by
  obtain ⟨i₁,e₁⟩ := moment_real h
  have i₂ := rate_integrable h hR hx
  refine ⟨?_,?_,?_⟩
  · refine setIntegral_nonneg measurableSet_Ioo fun θ hθ => ?_
    have h₁ := Real.sin_pos_of_mem_Ioo hθ
    have h₂ := h.nn θ
    have h₃ := lossLevel_nn hR hx (bow_range hθ).1
    positivity
  · rw [← e₁,← integral_mul_const]
    refine setIntegral_mono_on i₂ (i₁.mul_const _) measurableSet_Ioo fun θ hθ => ?_
    have h₁ := Real.sin_pos_of_mem_Ioo hθ
    have h₂ := h.nn θ
    have h₄ := lossLevel_le hR (θ := bow θ) R x
    calc β θ * lossLevel R x (bow θ) * Real.sin θ/2 ≤ β θ * (bow θ^2*x^2*rise1 (x^2/R^2)) * Real.sin θ/2 := by gcongr
      _ = _ := by ring
  · unfold levelRate
    rw [← e₁,← integral_mul_const,← integral_const_mul]
    refine setIntegral_mono_on (i₁.mul_const _) (i₂.const_mul _) measurableSet_Ioo fun θ hθ => ?_
    have h₁ := Real.sin_pos_of_mem_Ioo hθ
    have h₂ := h.nn θ
    have h₄ := kappa_loss hR hx (bow_range hθ).1 (bow_range hθ).2
    calc β θ * bow θ^2 * Real.sin θ/2*(x^2*kappaLevel R x) = β θ * (bow θ^2*(x^2*kappaLevel R x)) * Real.sin θ/2 := by ring
      _ ≤ β θ * (320*lossLevel R x (bow θ)) * Real.sin θ/2 := by gcongr
      _ = _ := by ring

theorem rate_mono {β' : ℝ → ℝ} (h : Soft β) (h' : Soft β') (hle : ∀ θ, β' θ ≤ β θ) (hR : 0 < R) (hx : 0 ≤ x) :
    levelRate β' R x ≤ levelRate β R x := by
  refine setIntegral_mono_on (rate_integrable h' hR hx) (rate_integrable h hR hx) measurableSet_Ioo fun θ hθ => ?_
  have h₁ := Real.sin_pos_of_mem_Ioo hθ
  have h₃ := lossLevel_nn hR hx (bow_range hθ).1
  have := hle θ
  gcongr

theorem rate_meas (h : Soft β) (R : ℝ) : Measurable (levelRate β R) := by
  have : Measurable fun p : ℝ × ℝ => β p.2 * lossLevel R p.1 (bow p.2) * Real.sin p.2/2 := by
    have h₁ : Measurable fun p : ℝ × ℝ => lossLevel R p.1 (bow p.2) := by
      unfold lossLevel
      have hb : Measurable fun p : ℝ × ℝ => bow p.2 := bow_meas.comp measurable_snd
      have hr : Measurable fun p : ℝ × ℝ => rise1 (p.1^2/R^2) :=
        (rise1_cont.comp_continuous (by fun_prop) fun p => mem_Ici.mpr (by positivity)).measurable
      exact (((hb.pow_const 2).mul (measurable_fst.pow_const 2)).mul hr).min ((hb.mul_const R).mul measurable_fst)
    exact (((h.meas.comp measurable_snd).mul h₁).mul (Real.measurable_sin.comp measurable_snd)).div_const 2
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0:ℝ) Real.pi))).measurable

end Kinetic.Printed
end
