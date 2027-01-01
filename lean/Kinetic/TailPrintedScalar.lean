module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

/-! The function ω of Section 6 with ω(0) = ω'(0) = 0, and its two derivatives. -/

/-- The second derivative. -/
def rise2 (x : ℝ) : ℝ := x^4 * (1+x) ^ (-11/2 : ℝ)
/-- The first derivative. -/
def rise1 (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, rise2 y
/-- The function itself. -/
def rise (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, rise1 y

variable {x y a s p h : ℝ}

theorem rise2_eq (hx : 0 ≤ x) : rise2 x = x^4/((1+x)^5 * Real.sqrt (1+x)) := by
  have h1 : 0 < 1+x := by linarith
  have e : (1+x) ^ (-11/2 : ℝ) = ((1+x)^5 * Real.sqrt (1+x))⁻¹ := by
    rw [show (-11/2:ℝ) = -((5:ℕ) + 1/2 : ℝ) by norm_num,Real.rpow_neg h1.le,Real.rpow_add h1,Real.rpow_natCast,Real.sqrt_eq_rpow]
  rw [rise2,e,div_eq_mul_inv]

theorem rise2_nn (hx : 0 ≤ x) : 0 ≤ rise2 x := by rw [rise2_eq hx]; positivity

theorem rise2_pow (hx : 0 ≤ x) : rise2 x ≤ x^4 := by
  rw [rise2_eq hx]
  refine div_le_self (by positivity) ?_
  have h₁ : 1 ≤ (1+x)^5 := one_le_pow₀ (by linarith)
  have h₂ : 1 ≤ Real.sqrt (1+x) := Real.one_le_sqrt.mpr (by linarith)
  nlinarith

theorem rise2_root (hx : 0 ≤ x) : x * Real.sqrt x * rise2 x ≤ 1 := by
  rw [rise2_eq hx,← mul_div_assoc,div_le_one (by positivity)]
  have h₁ : x^5 ≤ (1+x)^5 := pow_le_pow_left₀ hx (by linarith) 5
  have h₂ : Real.sqrt x ≤ Real.sqrt (1+x) := Real.sqrt_le_sqrt (by linarith)
  calc x * Real.sqrt x * x^4 = x^5 * Real.sqrt x := by ring
    _ ≤ _ := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)

theorem rise2_one (hx : 0 ≤ x) : rise2 x ≤ 1 := by
  rcases le_total x 1 with h | h
  · exact (rise2_pow hx).trans (pow_le_one₀ hx h)
  · have h₁ := rise2_root hx
    have h₂ : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr h
    have h₃ := rise2_nn hx
    have : 1 ≤ x * Real.sqrt x := by nlinarith
    nlinarith

/-- The bound that the terms of the second order use. -/
theorem rise2_half (hx : 0 ≤ x) : x * rise2 x ≤ Real.sqrt x ∧ x * rise2 x ≤ 1 := by
  have h₃ := rise2_nn hx
  have hs := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg x
  rcases le_total x 1 with h | h
  · have h₁ := rise2_one hx
    have h₂ : x ≤ Real.sqrt x := by
      have : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr h
      nlinarith
    exact ⟨by nlinarith,by nlinarith⟩
  · have h₁ := rise2_root hx
    have h₂ : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr h
    have h₄ : 0 ≤ x * rise2 x := mul_nonneg hx h₃
    have h₅ : x * rise2 x ≤ 1 := by nlinarith
    exact ⟨h₅.trans h₂,h₅⟩

theorem rise2_low (hx : 0 ≤ x) (h : x ≤ 1) : x^4/64 ≤ rise2 x := by
  rw [rise2_eq hx]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h₁ : (1+x)^5 ≤ 2^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h₂ : Real.sqrt (1+x) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  nlinarith [Real.sqrt_nonneg (1+x),pow_pos (show 0 < 1+x by linarith) 5]

theorem rise2_high (h : 1 ≤ x) : 1/(64*(x * Real.sqrt x)) ≤ rise2 x := by
  have hx : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx
  rw [rise2_eq hx.le,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : (1+x)^5 ≤ (2*x)^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h₂ : Real.sqrt (1+x) ≤ 2*Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hx.le]; linarith
  calc 1 * ((1+x)^5 * Real.sqrt (1+x)) ≤ (2*x)^5 * (2*Real.sqrt x) := by
        rw [one_mul]; exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)
    _ = x^4 * (64*(x * Real.sqrt x)) := by ring

theorem rise2_compare {L : ℝ} (hL : 1 ≤ L) (hx : 0 ≤ x) (h₁ : x/L ≤ y) (h₂ : y ≤ L*x) : rise2 y ≤ L^10 * rise2 x := by
  have hL0 : 0 < L := by linarith
  have hy : 0 ≤ y := (div_nonneg hx hL0.le).trans h₁
  have h₃ : 1+x ≤ L*(1+y) := by
    have := (div_le_iff₀ hL0).mp h₁
    nlinarith
  have h₄ : (1+x)^5 ≤ (L*(1+y))^5 := pow_le_pow_left₀ (by linarith) h₃ 5
  have h₅ : Real.sqrt (1+x) ≤ L*Real.sqrt (1+y) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by linarith)]
    nlinarith
  have h₆ : y^4 ≤ (L*x)^4 := pow_le_pow_left₀ hy h₂ 4
  rw [rise2_eq hx,rise2_eq hy,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc y^4 * ((1+x)^5 * Real.sqrt (1+x)) ≤ (L*x)^4 * ((L*(1+y))^5 * (L*Real.sqrt (1+y))) := by gcongr
    _ = L^10 * x^4 * ((1+y)^5 * Real.sqrt (1+y)) := by ring

theorem rise2_cont : ContinuousOn rise2 (Ioi (-1)) := by
  unfold rise2
  refine (continuousOn_id.pow 4).mul (ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_)
  have : -1 < x := hx
  linarith

theorem rise2_meas : Measurable rise2 := by unfold rise2; fun_prop

theorem rise2_int (hx : 0 ≤ x) (hy : 0 ≤ y) : IntervalIntegrable rise2 volume x y :=
  (rise2_cont.mono fun z (hz : z ∈ uIcc x y) => mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) ((le_min hx hy).trans hz.1))).intervalIntegrable

theorem rise1_deriv (hx : 0 ≤ x) : HasDerivAt rise1 (rise2 x) x :=
  intervalIntegral.integral_hasDerivAt_right (rise2_int le_rfl hx) rise2_meas.stronglyMeasurable.stronglyMeasurableAtFilter
    (rise2_cont.continuousAt (Ioi_mem_nhds (by linarith)))

theorem rise1_sub (hx : 0 ≤ x) (hy : 0 ≤ y) : rise1 y - rise1 x = ∫ z in x..y, rise2 z :=
  intervalIntegral.integral_interval_sub_left (rise2_int le_rfl hy) (rise2_int le_rfl hx)

theorem rise1_zero : rise1 0 = 0 := by simp [rise1]
theorem rise_zero : rise 0 = 0 := by simp [rise]

theorem rise1_mono (hx : 0 ≤ x) (h : x ≤ y) : rise1 x ≤ rise1 y := by
  have h₁ := rise1_sub hx (hx.trans h)
  have h₂ : 0 ≤ ∫ z in x..y, rise2 z := intervalIntegral.integral_nonneg h fun z hz => rise2_nn (hx.trans hz.1)
  linarith

theorem rise1_nn (hx : 0 ≤ x) : 0 ≤ rise1 x := by have := rise1_mono le_rfl hx; rwa [rise1_zero] at this

/-- The growth over an interval on which the second derivative is at least `m`. -/
theorem rise1_gain {m lo hi : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ lo) (h₂ : lo ≤ hi) (h₃ : hi ≤ y) (hm : ∀ z ∈ Icc lo hi, m ≤ rise2 z) :
    m * (hi-lo) ≤ rise1 y - rise1 x := by
  have h0 : 0 ≤ lo := hx.trans h₁
  have h₄ := rise1_mono hx h₁
  have h₅ := rise1_mono (h0.trans h₂) h₃
  have h₆ := rise1_sub h0 (h0.trans h₂)
  have h₇ : (∫ _ in lo..hi, m) ≤ ∫ z in lo..hi, rise2 z :=
    intervalIntegral.integral_mono_on h₂ intervalIntegrable_const (rise2_int h0 (h0.trans h₂)) hm
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₇
  linarith

theorem rise1_lip {lo hi N : ℝ} (h0 : 0 ≤ lo) (hN : ∀ z ∈ Icc lo hi, rise2 z ≤ N) (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    |rise1 y - rise1 x| ≤ N * |y-x| := by
  have := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le (f := rise1) (f' := rise2) (C := N)
    (fun z (hz : z ∈ Icc lo hi) => (rise1_deriv (h0.trans hz.1)).hasDerivWithinAt)
    (fun z (hz : z ∈ Icc lo hi) => by rw [Real.norm_of_nonneg (rise2_nn (h0.trans hz.1))]; exact hN z hz) hx hy
  simpa [Real.norm_eq_abs] using this

/-- The derivative is bounded, and the rest of it is small at infinity. -/
theorem rise1_far (hx : 0 ≤ x) (h : x ≤ y) : rise1 y ≤ rise1 x + 2/Real.sqrt (1+x) := by
  have hd (z : ℝ) (hz : z ∈ Ici x) : HasDerivAt (fun z => rise1 z + 2 * (1+z) ^ (-1/2:ℝ)) (rise2 z - (1+z) ^ (-3/2:ℝ)) z := by
    have hz0 : 0 ≤ z := hx.trans hz
    have h₁ : HasDerivAt (fun z : ℝ => (1+z) ^ (-1/2:ℝ)) ((-1/2) * (1+z) ^ (-1/2-1:ℝ) * 1) z := by
      have := (((hasDerivAt_id z).const_add 1).rpow_const (p := (-1/2:ℝ)) (Or.inl (by simp only [id]; linarith)))
      simpa [mul_comm,mul_assoc] using this
    refine ((rise1_deriv hz0).add (h₁.const_mul 2)).congr_deriv ?_
    norm_num
    ring
  have hanti : AntitoneOn (fun z => rise1 z + 2 * (1+z) ^ (-1/2:ℝ)) (Ici x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) fun z hz => ?_
    have hz0 : 0 ≤ z := hx.trans (interior_subset hz)
    have h1 : 0 < 1+z := by linarith
    have h₁ : z^4 ≤ (1+z)^4 := pow_le_pow_left₀ hz0 (by linarith) 4
    have h₂ : (1+z) ^ (-3/2:ℝ) = (1+z)^4 * (1+z) ^ (-11/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add h1]; norm_num
    have h₃ := Real.rpow_pos_of_pos h1 (-11/2:ℝ)
    rw [h₂,rise2]
    nlinarith
  have h₁ := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have e (z : ℝ) (hz : 0 ≤ z) : 2 * (1+z) ^ (-1/2:ℝ) = 2/Real.sqrt (1+z) := by
    rw [show (-1/2:ℝ) = -(1/2) by norm_num,Real.rpow_neg (by linarith),← Real.sqrt_eq_rpow,div_eq_mul_inv]
  simp only at h₁
  rw [e x hx,e y (hx.trans h)] at h₁
  have : 0 ≤ 2/Real.sqrt (1+y) := by positivity
  linarith

theorem rise1_two (hx : 0 ≤ x) : rise1 x ≤ 2 := by
  have := rise1_far le_rfl hx
  simpa [rise1_zero] using this

theorem rise1_low (hx : 0 ≤ x) : (min x 1)^5/320 ≤ rise1 x := by
  let m := min x 1
  have hm0 : 0 ≤ m := le_min hx zero_le_one
  have h₁ : (∫ y in (0:ℝ)..m, y^4/64) ≤ ∫ y in (0:ℝ)..m, rise2 y :=
    intervalIntegral.integral_mono_on hm0 (Continuous.intervalIntegrable (by fun_prop) _ _) (rise2_int le_rfl hm0)
      fun z hz => rise2_low hz.1 (hz.2.trans (min_le_right _ _))
  rw [intervalIntegral.integral_div,integral_pow] at h₁
  have h₂ := rise1_mono hm0 (min_le_left x 1)
  change _ ≤ rise1 m at h₁
  norm_num at h₁
  change m^5/320 ≤ _
  linarith

theorem rise1_pow (hx : 0 ≤ x) : rise1 x ≤ x^5 := by
  have h₁ : rise1 x ≤ ∫ y in (0:ℝ)..x, y^4 :=
    intervalIntegral.integral_mono_on hx (rise2_int le_rfl hx) (Continuous.intervalIntegrable (by fun_prop) _ _) fun z hz => rise2_pow hz.1
  rw [integral_pow] at h₁
  norm_num at h₁
  have := pow_nonneg hx 5
  linarith

theorem rise1_cont : ContinuousOn rise1 (Ici 0) := fun x hx => (rise1_deriv hx).continuousAt.continuousWithinAt

theorem rise_deriv (hx : 0 < x) : HasDerivAt rise (rise1 x) x := by
  have hc : ContinuousOn rise1 (uIcc 0 x) := rise1_cont.mono fun z hz => by
    rw [uIcc_of_le hx.le] at hz; exact hz.1
  refine intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable ?_ (rise1_deriv hx.le).continuousAt
  exact ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin (s := Ioi 0) (rise1_cont.mono Ioi_subset_Ici_self) measurableSet_Ioi x |>.filter_mono (by rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hx)])

theorem rise_within (hx : 0 ≤ x) : HasDerivWithinAt rise (rise1 x) (Ici 0) x := by
  rcases hx.eq_or_lt with rfl | hx'
  · have hc : ContinuousOn rise1 (uIcc 0 (1:ℝ)) := rise1_cont.mono fun z hz => by
      rw [uIcc_of_le zero_le_one] at hz; exact hz.1
    have : HasDerivWithinAt (fun u => ∫ y in (0:ℝ)..u, rise1 y) (rise1 0) (Ici 0) 0 := by
      refine intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0) (by simp) ?_ ?_
      · exact ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin (rise1_cont.mono Ioi_subset_Ici_self) measurableSet_Ioi 0
      · exact (rise1_deriv le_rfl).continuousAt.continuousWithinAt
    exact this
  · exact (rise_deriv hx').hasDerivWithinAt

/-- Taylor's formula with a bound of the second derivative on an interval. -/
theorem rise_taylor {lo hi N : ℝ} (h0 : 0 ≤ lo) (hN : ∀ z ∈ Icc lo hi, rise2 z ≤ N) (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    |rise y - rise x - rise1 x * (y-x)| ≤ N * (y-x)^2 := by
  have hN0 : 0 ≤ N := (rise2_nn (h0.trans hx.1)).trans (hN x hx)
  have hsub : uIcc x y ⊆ Icc lo hi := uIcc_subset_Icc hx hy
  have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => rise z - rise1 x * z)
    (f' := fun z => rise1 z - rise1 x) (C := N*|y-x|) (fun z hz => ?_) (fun z hz => ?_) left_mem_uIcc right_mem_uIcc
  · rw [Real.norm_eq_abs,Real.norm_eq_abs] at this
    calc |rise y - rise x - rise1 x * (y-x)| = |rise y - rise1 x * y - (rise x - rise1 x * x)| := by ring_nf
      _ ≤ N * |y-x| * |y-x| := this
      _ = _ := by rw [mul_assoc,abs_mul_abs_self]; ring
  · have h₁ := (rise_within (h0.trans (hsub hz).1)).mono fun w hw => h0.trans (hsub hw).1
    exact h₁.sub (by simpa using (hasDerivWithinAt_id z (uIcc x y)).const_mul (rise1 x))
  · rw [Real.norm_eq_abs]
    refine (rise1_lip h0 hN hx (hsub hz)).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    exact abs_sub_left_of_mem_uIcc hz

end Kinetic.Printed
end
