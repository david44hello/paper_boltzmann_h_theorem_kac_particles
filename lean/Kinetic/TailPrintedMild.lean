module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedLemma
public import Kinetic.MildTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Printed

variable {R : ℝ}

theorem rise_smooth : ContDiffOn ℝ ∞ rise (Ioi (-1)) ∧ ContDiffOn ℝ ∞ rise1 (Ioi (-1)) := by
  have h₂ : ContDiffOn ℝ ∞ rise2 (Ioi (-1)) := by
    unfold rise2
    refine (contDiffOn_id.pow 4).mul (ContDiffOn.rpow_const_of_ne (by fun_prop) fun x hx => ?_)
    have : -1 < x := hx
    linarith
  have h₁ : ContDiffOn ℝ ∞ rise1 (Ioi (-1)) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun x hx => (rise1_deriv_all hx).differentiableAt.differentiableWithinAt,
      h₂.congr fun x hx => (rise1_deriv_all hx).deriv⟩
  refine ⟨?_,h₁⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun x hx => (rise_deriv_all hx).differentiableAt.differentiableWithinAt,
    h₁.congr fun x hx => (rise_deriv_all hx).deriv⟩

/-- The energy minus the test function, up to the factor at infinity. -/
def lowR (R : ℝ) : Density := fun v => cap*‖v‖^2 - phiR R v

theorem lowR_smooth (R : ℝ) : ContDiff ℝ ∞ (lowR R) := by
  have hn : ContDiff ℝ ∞ fun v : Vel => ‖v‖^2 := contDiff_norm_sq ℝ
  have h₁ : ContDiff ℝ ∞ fun v : Vel => rise (‖v‖^2/R^2) := by
    have := (rise_smooth.1).comp (s := univ) (hn.div_const (R^2)).contDiffOn fun v _ => by
      have : 0 ≤ ‖v‖^2/R^2 := by positivity
      exact mem_Ioi.mpr (by linarith)
    exact contDiffOn_univ.mp this
  unfold lowR phiR
  exact (contDiff_const.mul hn).sub (contDiff_const.mul h₁)

def lowSlope (R : ℝ) (v : Vel) : Vel := (2*(cap - rise1 (‖v‖^2/R^2))) • v

theorem lowR_fderiv (hR : 0 < R) (v : Vel) : fderiv ℝ (lowR R) v = innerSL ℝ (lowSlope R v) := by
  have h : HasFDerivAt (fun v : Vel => ‖v‖^2) (2 • innerSL ℝ v) v := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have h₀ : HasFDerivAt (fun v : Vel => ‖v‖^2/R^2) ((R^2)⁻¹ • (2 • innerSL ℝ v)) v := by
    simpa [div_eq_inv_mul] using h.const_mul (R^2)⁻¹
  have hp : -1 < ‖v‖^2/R^2 := by have : 0 ≤ ‖v‖^2/R^2 := by positivity
                                 linarith
  have h₁ := ((rise_deriv_all hp).comp_hasFDerivAt v h₀).const_mul (R^2)
  have h₂ := ((h.const_mul cap).sub h₁).fderiv
  change fderiv ℝ (lowR R) v = _ at h₂
  rw [h₂]
  ext x
  simp [lowSlope,real_inner_smul_left]
  field_simp

theorem slope_radial {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : p*(rise1 (q^2) - rise1 (p^2)) ≤ 2*(q-p) := by
  have hd (z : ℝ) : HasDerivAt (fun z => 2*z - p*rise1 (z^2)) (2 - p*(rise2 (z^2)*(2*z))) z := by
    have h₁ : HasDerivAt (fun z : ℝ => z^2) (2*z) z := by simpa using hasDerivAt_pow 2 z
    have h₂ : HasDerivAt (fun z => rise1 (z^2)) (rise2 (z^2)*(2*z)) z :=
      HasDerivAt.comp (h := fun z : ℝ => z^2) z (rise1_deriv_all (show -1 < z^2 by nlinarith [sq_nonneg z])) h₁
    exact (((hasDerivAt_id z).const_mul 2).sub (h₂.const_mul p)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun z => 2*z - p*rise1 (z^2)) (Ici p) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici p) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt) fun z hz => ?_
    have hz' : p ≤ z := interior_subset hz
    have h₁ := (rise2_half (sq_nonneg z)).2
    have h₂ := rise2_nn (sq_nonneg z)
    have h₃ : p*(rise2 (z^2)*(2*z)) ≤ z*(rise2 (z^2)*(2*z)) := mul_le_mul_of_nonneg_right hz' (by have := hp.trans hz'; positivity)
    nlinarith
  have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  simp only at this
  linarith

theorem low_gradient (hR : 0 < R) (v : Vel) : ‖lowSlope R v‖ ≤ 4*R := by
  obtain ⟨h₁,h₂⟩ := cap_bounds (show 0 ≤ ‖v‖^2/R^2 by positivity)
  have hs : 0 < Real.sqrt (1+‖v‖^2/R^2) := Real.sqrt_pos.mpr (by positivity)
  have hv : ‖v‖ ≤ R*Real.sqrt (1+‖v‖^2/R^2) := by
    have : ‖v‖/R ≤ Real.sqrt (1+‖v‖^2/R^2) := Real.le_sqrt_of_sq_le (by rw [div_pow]; linarith)
    rwa [div_le_iff₀ hR,mul_comm] at this
  rw [lowSlope,norm_smul,Real.norm_of_nonneg (by linarith)]
  calc 2*(cap - rise1 (‖v‖^2/R^2))*‖v‖ ≤ 2*(2/Real.sqrt (1+‖v‖^2/R^2))*(R*Real.sqrt (1+‖v‖^2/R^2)) := by
        exact mul_le_mul (by linarith) hv (norm_nonneg _) (by positivity)
    _ = 4*R := by field_simp; norm_num

theorem low_lipschitz (hR : 0 < R) (v u : Vel) : ‖lowSlope R v - lowSlope R u‖ ≤ 8*‖v-u‖ := by
  have key : ∀ v u : Vel, ‖u‖ ≤ ‖v‖ → ‖lowSlope R v - lowSlope R u‖ ≤ 8*‖v-u‖ := by
    intro v u h
    obtain ⟨h₁,h₂⟩ := cap_bounds (show 0 ≤ ‖v‖^2/R^2 by positivity)
    have h₃ : rise1 (‖v‖^2/R^2) ≤ cap := h₁
    have hc2 : cap - rise1 (‖v‖^2/R^2) ≤ 2 := by
      have h0 := rise1_nn (show 0 ≤ ‖v‖^2/R^2 by positivity)
      have hc := (cap_bounds le_rfl).2
      rw [rise1_zero] at hc
      norm_num at hc
      linarith
    have hr := slope_radial (p := ‖u‖/R) (q := ‖v‖/R) (by positivity) (by gcongr)
    rw [div_pow,div_pow] at hr
    have hm := rise1_mono (show 0 ≤ ‖u‖^2/R^2 by positivity) (show ‖u‖^2/R^2 ≤ ‖v‖^2/R^2 by gcongr)
    have e : lowSlope R v - lowSlope R u = (2*(cap - rise1 (‖v‖^2/R^2))) • (v-u) -
        (2*(rise1 (‖v‖^2/R^2) - rise1 (‖u‖^2/R^2))) • u := by unfold lowSlope; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by linarith)]
    have b₁ : 2*(cap - rise1 (‖v‖^2/R^2))*‖v-u‖ ≤ 4*‖v-u‖ := by gcongr; linarith
    have b₂ : ‖u‖*(rise1 (‖v‖^2/R^2) - rise1 (‖u‖^2/R^2)) ≤ 2*(‖v‖-‖u‖) := by
      have := mul_le_mul_of_nonneg_left hr hR.le
      have e₁ : R*(‖u‖/R*(rise1 (‖v‖^2/R^2) - rise1 (‖u‖^2/R^2))) = ‖u‖*(rise1 (‖v‖^2/R^2) - rise1 (‖u‖^2/R^2)) := by field_simp
      have e₂ : R*(2*(‖v‖/R-‖u‖/R)) = 2*(‖v‖-‖u‖) := by field_simp
      rwa [e₁,e₂] at this
    have b₃ := norm_sub_norm_le v u
    linarith
  rcases le_total ‖u‖ ‖v‖ with h | h
  · exact key v u h
  · rw [norm_sub_rev,norm_sub_rev v u]; exact key u v h

theorem low_mildR (hR : 1 ≤ R) : Mild (lowR R) (8*R) := by
  have hR0 : 0 < R := by linarith
  refine ⟨lowR_smooth R,by positivity,fun v => ?_,fun v u => ?_⟩
  · rw [lowR_fderiv hR0,innerSL_apply_norm]
    exact (low_gradient hR0 v).trans (by linarith)
  · rw [lowR_fderiv hR0,lowR_fderiv hR0,← map_sub,innerSL_apply_norm]
    refine (low_lipschitz hR0 v u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem phi_bounds (hR : 0 < R) (v : Vel) : 0 ≤ phiR R v ∧ phiR R v ≤ 2*‖v‖^2 := by
  have h0 : 0 ≤ ‖v‖^2/R^2 := by positivity
  have h := (rise_chord le_rfl h0).1
  have h' := (rise_chord le_rfl h0).2
  rw [rise_zero,rise1_zero] at h
  rw [rise_zero] at h'
  have h2 := rise1_two h0
  unfold phiR
  constructor
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  · calc R^2*rise (‖v‖^2/R^2) ≤ R^2*(‖v‖^2/R^2*2) := by gcongr; nlinarith
      _ = _ := by field_simp

theorem low_growth (hR : 1 ≤ R) (v : Vel) : |lowR R v| ≤ 8*R*(1+‖v‖) := by
  have hm := low_mildR hR
  have h0 : lowR R 0 = 0 := by simp [lowR,phiR,rise_zero]
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ) (f := lowR R) (x := 0) (y := v)
    (fun x _ => (hm.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => hm.der x)
    convex_univ (mem_univ _) (mem_univ _)
  rw [h0,sub_zero,sub_zero,Real.norm_eq_abs] at this
  nlinarith [norm_nonneg v]

end Kinetic.Printed
end
