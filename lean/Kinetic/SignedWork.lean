module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CurveWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem work_real_difference (u x y : ℝ) :
    (logWork (-u) x y).toReal - (logWork u x y).toReal = u * Real.log (y/x) := by
  by_cases hu : u = 0
  · simp [logWork, hu]
  by_cases he : x = y
  · by_cases hx : x = 0
    · subst y
      simp [logWork, hx]
    · subst y
      simp [logWork, div_self hx]
  by_cases hx : x = 0
  · subst x
    simp [logWork, he, hu]
    split_ifs <;> simp
  by_cases hy : y = 0
  · subst y
    simp [logWork, hx, hu]
    split_ifs <;> simp
  have hr : Real.log (y/x) = -Real.log (x/y) := by
    rw [Real.log_div hx hy, Real.log_div hy hx]
    ring
  simp only [logWork, hu, neg_eq_zero, he, hx, hy, or_self, ite_false, neg_mul, hr, mul_neg]
  rcases le_total 0 (u * Real.log (x/y)) with h|h
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
    simp
  · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_eq_zero.mpr h]
    simp

theorem real_difference_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n p : α → ℝ≥0∞} {j : α → ℝ} (mn : Measurable n) (mp : Measurable p)
    (hn : (∫⁻ z, n z ∂μ) < ⊤) (hp : (∫⁻ z, p z ∂μ) < ⊤)
    (he : ∀ᵐ z ∂μ, (n z).toReal - (p z).toReal = j z) :
    Integrable j μ ∧
    (∫ z, j z ∂μ) = (∫⁻ z, n z ∂μ).toReal - (∫⁻ z, p z ∂μ).toReal := by
  have hi := integrable_toReal_of_lintegral_ne_top mn.aemeasurable hn.ne
  have hj := integrable_toReal_of_lintegral_ne_top mp.aemeasurable hp.ne
  refine ⟨(hi.sub hj).congr he, ?_⟩
  have h : (fun z => (n z).toReal - (p z).toReal) =ᵐ[μ] j := he
  rw [← integral_congr_ae h, integral_sub hi hj,
    integral_toReal mn.aemeasurable (ae_lt_top mn hn.ne),
    integral_toReal mp.aemeasurable (ae_lt_top mp hp.ne)]

def signedPower (f : Path) (U : Flux) (t : ℝ) (z : Collision) : ℝ :=
  U t z * Real.log (outgoing (f t) z / incoming (f t) z)

def powerAverage (f : Path) (U : Flux) (t : ℝ) : ℝ :=
  (∫ z, signedPower f U t z ∂collisionLaw) / 4

theorem work_slice {f : Path} {U : Flux} {t : ℝ}
    (mn : Measurable (work f (-U) t)) (mp : Measurable (work f U t))
    (hn : avg (work f (-U)) t < ⊤) (hp : avg (work f U) t < ⊤) :
    Integrable (signedPower f U t) collisionLaw ∧
    (avg (work f (-U)) t).toReal - (avg (work f U) t).toReal = powerAverage f U t := by
  have htop (W : Flux) (h : avg (work f W) t < ⊤) :
      (∫⁻ z, work f W t z ∂collisionLaw) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    unfold avg at h
    rw [ht, ENNReal.top_div_of_ne_top (by norm_num)] at h
    exact (lt_irrefl _ h)
  obtain ⟨hi, hw⟩ := real_difference_integral (j := signedPower f U t) mn mp
    (htop _ hn) (htop _ hp) (ae_of_all _ fun z =>
      work_real_difference (U t z) (incoming (f t) z) (outgoing (f t) z))
  refine ⟨hi, ?_⟩
  unfold powerAverage avg
  rw [hw, ENNReal.toReal_div, ENNReal.toReal_div, sub_div]
  norm_num

/-- Both signed pieces are finite. Their difference gives the work on every interval. -/
theorem collision_work_identity {γ T s t : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : CurveB (power γ b) f U T)
    (hc : CrossFinite (power γ b) f U T) (hs : 0 ≤ s) (ht : t ≤ T) :
    workB f U s t < ⊤ ∧ workB f (-U) s t < ⊤ ∧
    (∀ᵐ τ ∂volume.restrict (Ioc s t), Integrable (signedPower f U τ) collisionLaw) ∧
    IntegrableOn (powerAverage f U) (Ioc s t) ∧
    (∫ τ in Ioc s t, powerAverage f U τ) = (workB f (-U) s t).toReal - (workB f U s t).toReal := by
  obtain ⟨hp,hn⟩ := curve_work_finite hb h hc hs ht
  have mp := measurable_power_work hb h.1.2.1 h.2.1
  have mn := measurable_power_work (U := -U) hb h.1.2.1 h.2.1.neg
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  have hnp := ae_lt_top (μ := μ) (measurable_avg mn) hn.ne
  have hpp := ae_lt_top (μ := μ) (measurable_avg mp) hp.ne
  have he : ∀ᵐ τ ∂μ, Integrable (signedPower f U τ) collisionLaw ∧
      (avg (work f (-U)) τ).toReal - (avg (work f U) τ).toReal = powerAverage f U τ := by
    filter_upwards [hnp, hpp] with τ hx hy
    exact work_slice (input_slice mn τ) (input_slice mp τ) hx hy
  exact ⟨hp, hn, he.mono fun _ hz => hz.1,
    real_difference_integral (μ := μ) (measurable_avg mn) (measurable_avg mp) hn hp
      (he.mono fun _ hx => hx.2)⟩

end Kinetic
end
