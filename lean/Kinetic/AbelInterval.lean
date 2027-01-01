module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma abel_alg (c r : ℝ) (hc : c ≠ 0) : 1 / (c * r) * c = 1 / r := by
  simp only [one_div]
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc, one_mul]

private lemma abel_key {p s : ℝ} (hne : s - p ≠ 0) (q : ℝ) :
    1 - ((2 * q - s - p) / (s - p)) ^ 2 =
      (2 / (s - p)) ^ 2 * ((s - q) * (q - p)) := by
  have hu : (s - p) * (s - p)⁻¹ = 1 := mul_inv_cancel₀ hne
  simp only [div_eq_mul_inv]
  generalize (s - p)⁻¹ = v at hu ⊢
  linear_combination (-(1 + (s - p) * v)) * hu

private lemma abel_hasDerivAt {p s q : ℝ} (hp : p < q) (hs : q < s) :
    HasDerivAt (fun x : ℝ => Real.arcsin ((2 * x - s - p) / (s - p)))
      (1 / Real.sqrt ((s - q) * (q - p))) q := by
  have hd : 0 < s - p := by linarith
  have hne : s - p ≠ 0 := hd.ne'
  have h1 : (2 * q - s - p) / (s - p) ≠ -1 := by
    intro h
    rw [div_eq_iff hne] at h
    linarith
  have h2 : (2 * q - s - p) / (s - p) ≠ 1 := by
    intro h
    rw [div_eq_iff hne] at h
    linarith
  have hlin : HasDerivAt (fun x : ℝ => (2 * x - s - p) / (s - p)) (2 / (s - p)) q := by
    have h0 := ((((hasDerivAt_id q).const_mul (2 : ℝ)).sub_const s).sub_const p).div_const
      (s - p)
    exact h0.congr_deriv (by rw [mul_one])
  have h := HasDerivAt.comp (h₂ := Real.arcsin)
    (h := fun x : ℝ => (2 * x - s - p) / (s - p)) q
    (Real.hasDerivAt_arcsin h1 h2) hlin
  have hc : 0 < 2 / (s - p) := div_pos two_pos hd
  have hval : 1 / Real.sqrt (1 - ((2 * q - s - p) / (s - p)) ^ 2) * (2 / (s - p)) =
      1 / Real.sqrt ((s - q) * (q - p)) := by
    rw [abel_key hne q, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    exact abel_alg _ _ hc.ne'
  exact h.congr_deriv hval

private lemma abel_continuous (p s : ℝ) :
    Continuous (fun x : ℝ => Real.arcsin ((2 * x - s - p) / (s - p))) := by
  have hlin : Continuous (fun x : ℝ => (2 * x - s - p) / (s - p)) :=
    (((continuous_const.mul continuous_id).sub continuous_const).sub
      continuous_const).div_const _
  exact Real.continuous_arcsin.comp hlin

private lemma abel_integrableOn {p s : ℝ} :
    IntegrableOn (fun q : ℝ => 1 / Real.sqrt ((s - q) * (q - p))) (Ioc p s) volume :=
  intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun x : ℝ => Real.arcsin ((2 * x - s - p) / (s - p)))
    (abel_continuous p s).continuousOn
    (fun _ hx => abel_hasDerivAt hx.1 hx.2)
    (fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))

private lemma abel_integral {p s : ℝ} (h : p < s) :
    (∫ q in Ioo p s, 1 / Real.sqrt ((s - q) * (q - p))) = Real.pi := by
  have hne : s - p ≠ 0 := (sub_pos.mpr h).ne'
  have hftc : (∫ q in p..s, 1 / Real.sqrt ((s - q) * (q - p))) =
      Real.arcsin ((2 * s - s - p) / (s - p)) -
        Real.arcsin ((2 * p - s - p) / (s - p)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x : ℝ => Real.arcsin ((2 * x - s - p) / (s - p))) h.le
      (abel_continuous p s).continuousOn
      (fun _ hx => abel_hasDerivAt hx.1 hx.2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr abel_integrableOn)
  have hs : (2 * s - s - p) / (s - p) = 1 := by
    rw [div_eq_iff hne]
    ring
  have hp : (2 * p - s - p) / (s - p) = -1 := by
    rw [div_eq_iff hne]
    ring
  rw [hs, hp, Real.arcsin_one, Real.arcsin_neg_one] at hftc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le, hftc]
  ring

theorem abel_interval {p s : ℝ} (h : p < s) :
    (∫⁻ q in Ioo p s, ENNReal.ofReal (1 / Real.sqrt ((s-q)*(q-p)))) =
      ENNReal.ofReal Real.pi := by
  have hint : Integrable (fun q : ℝ => 1 / Real.sqrt ((s - q) * (q - p)))
      (volume.restrict (Ioo p s)) :=
    abel_integrableOn.mono_set Ioo_subset_Ioc_self
  have hnn : ∀ q : ℝ, (0 : ℝ) ≤ 1 / Real.sqrt ((s - q) * (q - p)) :=
    fun _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h1 : ENNReal.ofReal (∫ q in Ioo p s, 1 / Real.sqrt ((s - q) * (q - p))) =
      ∫⁻ q in Ioo p s, ENNReal.ofReal (1 / Real.sqrt ((s - q) * (q - p))) :=
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  rw [← h1, abel_integral h]

end Kinetic
end
