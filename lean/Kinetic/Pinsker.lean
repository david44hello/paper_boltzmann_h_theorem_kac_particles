module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/- Adapted from Dave Goel, HardSphereGas.Equal.Pinsker, general measure-space part. -/
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology

private lemma pk_slope {F D : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : ∀ x, 0 < x → HasDerivAt F (D x) x) :
    ∃ c ∈ Ioo a b, F b - F a = D c * (b - a) := by
  have hc : ContinuousOn F (Icc a b) := by
    intro x hx
    exact (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ F (Ioo a b) := by
    intro x hx
    exact (hd x (ha.trans hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hcm, he⟩ := exists_deriv_eq_slope F hab hc hf
  rw [(hd c (ha.trans hcm.1)).deriv] at he
  exact ⟨c, hcm, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

private lemma pk_scalar {x : ℝ} (hx : 0 ≤ x) :
    (x - 1) ^ 2 ≤ 2 / 3 * (x + 2) * klFun x := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    norm_num [klFun]
  let F : ℝ → ℝ := fun y =>
    y * Real.log y - y + 1 - 3 / 2 * (y - 4 + 9 / (y + 2))
  let D : ℝ → ℝ := fun y =>
    Real.log y - 3 / 2 + (27 / 2) / (y + 2) ^ 2
  let E : ℝ → ℝ := fun y => 1 / y - 27 / (y + 2) ^ 3
  have hd : ∀ y, 0 < y → HasDerivAt F (D y) y := by
    intro y hy
    have hy2 : y + 2 ≠ 0 := by positivity
    have h₁ := (((hasDerivAt_id' y).mul (Real.hasDerivAt_log hy.ne')).sub
      (hasDerivAt_id' y)).add_const (1 : ℝ)
    have h₂ := ((hasDerivAt_id' y).sub_const (4 : ℝ)).add
      ((hasDerivAt_const y (9 : ℝ)).div ((hasDerivAt_id' y).add_const (2 : ℝ)) hy2)
    dsimp [F, D]
    convert h₁.sub (h₂.const_mul (3 / 2 : ℝ)) using 1 <;> field_simp <;> ring
  have he : ∀ y, 0 < y → HasDerivAt D (E y) y := by
    intro y hy
    have hy2 : (y + 2) ^ 2 ≠ 0 := by positivity
    have h₁ := (Real.hasDerivAt_log hy.ne').sub_const (3 / 2 : ℝ)
    have h₃ : HasDerivAt (fun x : ℝ => (x + 2) ^ 2) (2 * (y + 2)) y := by
      simpa using ((hasDerivAt_id' y).add_const (2 : ℝ)).fun_pow 2
    have h₂ : HasDerivAt (fun x : ℝ => (27 / 2 : ℝ) / (x + 2) ^ 2)
        ((0 * (y + 2) ^ 2 - 27 / 2 * (2 * (y + 2))) / ((y + 2) ^ 2) ^ 2) y :=
      (hasDerivAt_const y (27 / 2 : ℝ)).fun_div h₃ hy2
    refine (h₁.fun_add h₂).congr_deriv ?_
    have hy3 : y + 2 ≠ 0 := by positivity
    dsimp only [E]
    field_simp
    ring
  have he0 : ∀ y, 0 < y → 0 ≤ E y := by
    intro y hy
    dsimp [E]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hy]
    nlinarith [mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ y + 8 by linarith)]
  have hmono : ∀ {a b : ℝ}, 0 < a → a < b → D a ≤ D b := by
    intro a b ha hab
    obtain ⟨c, hc, h⟩ := pk_slope ha hab he
    apply sub_nonneg.mp
    rw [h]
    exact mul_nonneg (he0 c (ha.trans hc.1)) (sub_nonneg.mpr hab.le)
  have hd1 : D 1 = 0 := by norm_num [D]
  have hf1 : F 1 = 0 := by norm_num [F]
  have hF : 0 ≤ F x := by
    rcases lt_trichotomy x 1 with h | h | h
    · obtain ⟨c, hc, hs⟩ := pk_slope hx h hd
      have hdc : D c ≤ 0 := by
        rw [← hd1]
        exact hmono (hx.trans hc.1) hc.2
      have hn := mul_nonpos_of_nonpos_of_nonneg hdc (sub_nonneg.mpr h.le)
      linarith
    · rw [h, hf1]
    · obtain ⟨c, hc, hs⟩ := pk_slope one_pos h hd
      have hdc : 0 ≤ D c := by
        rw [← hd1]
        exact hmono one_pos hc.1
      have hn := mul_nonneg hdc (sub_nonneg.mpr h.le)
      linarith
  have hmul := mul_nonneg (show 0 ≤ x + 2 by linarith) hF
  have hid : (x + 2) * (x - 4 + 9 / (x + 2)) = (x - 1) ^ 2 := by
    field_simp
    <;> ring
  dsimp only [F] at hmul
  unfold klFun
  linarith only [hmul, hid]

private lemma pk_kl_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klFun x := by
  have h := pk_scalar hx
  by_contra! hn
  have hh := mul_neg_of_pos_of_neg (show 0 < 2 / 3 * (x + 2) by positivity) hn
  exact (not_lt_of_ge ((sq_nonneg _).trans h)) hh

lemma pk_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : b = 0 → a = 0) :
    (a - b) ^ 2 ≤ 2 / 3 * (a + 2 * b) * (b * klFun (a / b)) := by
  rcases hb.eq_or_lt with hb | hb
  · have ha0 := hz hb.symm
    simp [← hb, ha0]
  have h := pk_scalar (div_nonneg ha hb.le)
  calc
    (a - b) ^ 2 = b ^ 2 * (a / b - 1) ^ 2 := by
      field_simp
      <;> ring
    _ ≤ b ^ 2 * (2 / 3 * (a / b + 2) * klFun (a / b)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg b)
    _ = 2 / 3 * (a + 2 * b) * (b * klFun (a / b)) := by
      field_simp
      <;> ring

private lemma pk_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : b = 0 → a = 0) (u v : ℝ) :
    2 * (u * v) * |a - b| ≤
      (u ^ 2 * (2 / 3)) * (a + 2 * b) + v ^ 2 * (b * klFun (a / b)) := by
  rcases hb.eq_or_lt with hb | hb
  · have ha0 := hz hb.symm
    simp [← hb, ha0]
  have hw : 0 < 2 / 3 * (a + 2 * b) := by positivity
  have h := pk_point ha hb.le hz
  rw [← sq_abs (a - b)] at h
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg v)
  have h₂ := sq_nonneg (u * (2 / 3 * (a + 2 * b)) - v * |a - b|)
  apply (mul_le_mul_iff_right₀ hw).mp
  linarith only [h₁, h₂]

private lemma pk_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {m : ℝ} (hm : 0 < m)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0)
    (iF : Integrable f μ) (iG : Integrable g μ)
    (hfm : ∫ x, f x ∂μ = m) (hgm : ∫ x, g x ∂μ = m)
    (iH : Integrable (fun x => g x * klFun (f x / g x)) μ) :
    (∫ x, |f x - g x| ∂μ) ^ 2 ≤
      2 * m * ∫ x, g x * klFun (f x / g x) ∂μ := by
  let d : ℝ := ∫ x, |f x - g x| ∂μ
  have iD : Integrable (fun x => |f x - g x|) μ := (iF.sub iG).abs
  have iW : Integrable (fun x => f x + 2 * g x) μ :=
    iF.add (iG.const_mul 2)
  have hle : ∀ᵐ x ∂μ, 2 * (d * (2 * m)) * |f x - g x| ≤
      (d ^ 2 * (2 / 3)) * (f x + 2 * g x) +
        (2 * m) ^ 2 * (g x * klFun (f x / g x)) := by
    filter_upwards [hfg] with x hx
    exact pk_young (hf0 x) (hg0 x) hx d (2 * m)
  have hi :
      (∫ x, 2 * (d * (2 * m)) * |f x - g x| ∂μ) ≤
        ∫ x, (d ^ 2 * (2 / 3)) * (f x + 2 * g x) +
          (2 * m) ^ 2 * (g x * klFun (f x / g x)) ∂μ :=
    integral_mono_ae (iD.const_mul _)
      ((iW.const_mul _).add (iH.const_mul _)) hle
  rw [integral_const_mul,
    integral_add (iW.const_mul (d ^ 2 * (2 / 3))) (iH.const_mul ((2 * m) ^ 2)),
    integral_const_mul, integral_const_mul, integral_add iF (iG.const_mul 2),
    integral_const_mul, hfm, hgm] at hi
  change 2 * (d * (2 * m)) * d ≤
    d ^ 2 * (2 / 3) * (m + 2 * m) +
      (2 * m) ^ 2 * (∫ x, g x * klFun (f x / g x) ∂μ) at hi
  change d ^ 2 ≤ 2 * m * (∫ x, g x * klFun (f x / g x) ∂μ)
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [hi]

private lemma pk_integrable_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} {m : ℝ} (h : ∫ x, F x ∂μ = m) (hm : 0 < m) :
    Integrable F μ := by
  by_contra hi
  rw [integral_undef hi] at h
  exact hm.ne h

private lemma pk_integrable_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {H : α → ℝ} (hH : Measurable H) (hH0 : ∀ x, 0 ≤ H x)
    (hfin : (∫⁻ x, ENNReal.ofReal (H x) ∂μ) < ⊤) : Integrable H μ := by
  refine ⟨hH.aestronglyMeasurable, ?_⟩
  change (∫⁻ x, ‖H x‖ₑ ∂μ) < ⊤
  apply lt_of_eq_of_lt _ hfin
  apply lintegral_congr_ae
  filter_upwards with x
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hH0 x)]

/-- The inequality of Csiszár, Kullback and Pinsker for two densities with the same integral. -/
theorem pinsker {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {m : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfg : ∀ᵐ x ∂μ, g x = 0 → f x = 0) (iF : Integrable f μ) (iG : Integrable g μ)
    (hfm : ∫ x, f x ∂μ = m) (hgm : ∫ x, g x ∂μ = m) :
    (∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ) ^ 2 ≤
      ENNReal.ofReal (2 * m) * ∫⁻ x, ENNReal.ofReal (g x * klFun (f x / g x)) ∂μ := by
  have hm : 0 ≤ m := hfm ▸ integral_nonneg hf0
  rcases hm.eq_or_lt with hm | hm
  · have hF : f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ hf0) iF).mp (hfm.trans hm.symm)
    have hG : g =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ hg0) iG).mp (hgm.trans hm.symm)
    have hz : (∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ) = 0 := by
      calc
        _ = ∫⁻ _x : α, (0 : ℝ≥0∞) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hF, hG] with x hx hy
          simp [hx, hy]
        _ = 0 := by simp
    simp [hz]
  let H : α → ℝ := fun x => g x * klFun (f x / g x)
  have hH0 : ∀ x, 0 ≤ H x := fun x =>
    mul_nonneg (hg0 x) (pk_kl_nonneg (div_nonneg (hf0 x) (hg0 x)))
  have hHm : Measurable H := by
    unfold H klFun
    fun_prop
  change (∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ) ^ 2 ≤
    ENNReal.ofReal (2 * m) * ∫⁻ x, ENNReal.ofReal (H x) ∂μ
  by_cases htop : (∫⁻ x, ENNReal.ofReal (H x) ∂μ) = ⊤
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  have iH := pk_integrable_of_lintegral hHm hH0 (lt_top_iff_ne_top.mpr htop)
  have iD : Integrable (fun x => |f x - g x|) μ := (iF.sub iG).abs
  have hd0 : ∀ x, 0 ≤ |f x - g x| := fun x => abs_nonneg _
  have hr := pk_real hm hf0 hg0 hfg iF iG hfm hgm iH
  rw [← ofReal_integral_eq_lintegral_ofReal iD (ae_of_all μ hd0),
    ← ofReal_integral_eq_lintegral_ofReal iH (ae_of_all μ hH0),
    ← ENNReal.ofReal_pow (integral_nonneg hd0),
    ← ENNReal.ofReal_mul (show 0 ≤ 2 * m by positivity)]
  exact ENNReal.ofReal_le_ofReal hr

end Kinetic
end
