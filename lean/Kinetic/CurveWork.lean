module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AbsoluteWork
public import Kinetic.Sharp

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem action_finite_ae {γ T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : CurveB (power γ b) f U T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫⁻ z, cost (power γ b) f U t z ∂collisionLaw) < ⊤ := by
  have hm : Measurable (actionPath (power γ b) f U) :=
    measurable_avg (measurable_cost hb h.1.2.1 h.2.1)
  have hm' : Measurable (fun t => actionPath (power γ b) f U t ^ (1/2:ℝ)) := hm.pow_const _
  have he := ae_lt_top hm' (μ := volume.restrict (Ioc 0 T)) h.2.2.1.ne
  filter_upwards [he] with t ht
  change ((∫⁻ z, cost (power γ b) f U t z ∂collisionLaw) / 4) ^ (1/2:ℝ) < ⊤ at ht
  apply lt_top_iff_ne_top.mpr
  intro hx
  rw [hx, ENNReal.top_div_of_ne_top (by norm_num), ENNReal.top_rpow_of_pos (by norm_num)] at ht
  exact lt_irrefl _ ht

theorem curve_work_pointwise {γ T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : CurveB (power γ b) f U T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      let g := (actionPath (power γ b) f U t * productionB (power γ b) (f t)) ^ (1/2:ℝ)
      avg (work f U) t ≤ g ∧ avg (work f (-U)) t ≤ g := by
  have hm := measurable_cost (γ := γ) hb h.1.2.1 h.2.1
  have hd := measurable_heat (γ := γ) hb h.1.2.1
  filter_upwards [action_finite_ae hb h, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  let A := cost (power γ b) f U t
  let D := heat (power γ b) f t
  have ha := ae_lt_top (input_slice hm t) ht.ne
  have hp := (h.1.2.2.1 t (Ioc_subset_Icc_self hmem)).2.1
  have hev : ∀ᵐ z ∂collisionLaw,
      work f U t z ≤ (A z * D z) ^ (1/2 : ℝ) ∧
      work f (-U) t z ≤ (A z * D z) ^ (1/2 : ℝ) := by
    filter_upwards [ha] with z hz
    exact point_work_le (b := rateAt (power γ b) z) (u := U t z)
      (x := incoming (f t) z) (y := outgoing (f t) z)
      (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)) hz
  have hi := root_product_lintegral (μ := collisionLaw) (input_slice hm t) (input_slice hd t)
  have haux (W : Flux)
      (hw : ∀ᵐ z ∂collisionLaw, work f W t z ≤ (A z * D z) ^ (1/2 : ℝ)) :
      avg (work f W) t ≤
        (actionPath (power γ b) f U t * productionB (power γ b) (f t)) ^ (1/2:ℝ) := by
    change (∫⁻ z, work f W t z ∂collisionLaw) / 4 ≤
      ((∫⁻ z, A z ∂collisionLaw)/4 * ((∫⁻ z, D z ∂collisionLaw)/4)) ^ (1/2:ℝ)
    rw [← root_scale]
    exact ENNReal.div_le_div_right ((lintegral_mono_ae hw).trans hi) _
  exact ⟨haux U (hev.mono fun _ hz => hz.1), haux (-U) (hev.mono fun _ hz => hz.2)⟩

theorem curve_work_finite {γ T s t : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : CurveB (power γ b) f U T)
    (hc : CrossFinite (power γ b) f U T) (hs : 0 ≤ s) (ht : t ≤ T) :
    workB f U s t < ⊤ ∧ workB f (-U) s t < ⊤ := by
  have hsub := Measure.restrict_mono (μ := (volume : Measure ℝ))
    (Ioc_subset_Ioc hs ht) le_rfl
  have hp := curve_work_pointwise hb h
  constructor
  · exact lt_of_le_of_lt ((lintegral_mono' hsub (le_refl (avg (work f U)))).trans
      (lintegral_mono_ae (hp.mono fun _ hz => hz.1))) hc
  · exact lt_of_le_of_lt ((lintegral_mono' hsub (le_refl (avg (work f (-U))))).trans
      (lintegral_mono_ae (hp.mono fun _ hz => hz.2))) hc

end Kinetic
end
