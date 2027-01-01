module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedScalar

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {x y a s p q : ℝ}

/-- The mean over a circle. -/
def circleMean (F : ℝ → ℝ) : ℝ := (2*Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2*Real.pi), F α

/-- The fluctuation of the energy. -/
def sway (p q α : ℝ) : ℝ := p * Real.cos α + q * Real.sin α

theorem sway_cont (p q : ℝ) : Continuous (sway p q) := by unfold sway; fun_prop

theorem circle_add {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    circleMean (fun α => F α + G α) = circleMean F + circleMean G := by
  unfold circleMean
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  ring

theorem circle_mul (c : ℝ) (F : ℝ → ℝ) : circleMean (fun α => c * F α) = c * circleMean F := by
  unfold circleMean
  rw [intervalIntegral.integral_const_mul]
  ring

theorem circle_const (c : ℝ) : circleMean (fun _ => c) = c := by
  unfold circleMean
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem circle_mono {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ∀ α, F α ≤ G α) : circleMean F ≤ circleMean G :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity) (hF.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _) fun α _ => h α) (by positivity)

theorem circle_abs {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ∀ α, |F α| ≤ G α) : |circleMean F| ≤ circleMean G := by
  refine abs_le.mpr ⟨?_,circle_mono hF hG fun α => (abs_le.mp (h α)).2⟩
  have := circle_mono (F := fun α => -1 * G α) (by fun_prop) hF fun α => by linarith [(abs_le.mp (h α)).1]
  rw [circle_mul] at this
  linarith

theorem circle_sway (p q : ℝ) : circleMean (sway p q) = 0 := by
  unfold circleMean sway
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_cos,integral_sin]
  simp

theorem circle_square (p q : ℝ) : circleMean (fun α => sway p q α ^ 2) = (p^2+q^2)/2 := by
  have e : (fun α => sway p q α ^ 2) = fun α => p^2 * Real.cos α ^ 2 + (q^2 * Real.sin α ^ 2 + 2*p*q * (Real.sin α * Real.cos α)) := by
    ext α; unfold sway; ring
  have i₁ : Continuous fun α => p^2 * Real.cos α ^ 2 := by fun_prop
  have i₂ : Continuous fun α => q^2 * Real.sin α ^ 2 := by fun_prop
  have i₃ : Continuous fun α => 2*p*q * (Real.sin α * Real.cos α) := by fun_prop
  rw [e,circle_add (G := fun α => q^2 * Real.sin α ^ 2 + 2*p*q * (Real.sin α * Real.cos α)) i₁ (i₂.add i₃),circle_add i₂ i₃,
    circle_mul,circle_mul,circle_mul]
  have c₁ : circleMean (fun α => Real.cos α ^ 2) = 1/2 := by
    unfold circleMean
    rw [integral_cos_sq]
    simp
    field_simp
  have c₂ : circleMean (fun α => Real.sin α ^ 2) = 1/2 := by
    unfold circleMean
    rw [integral_sin_sq]
    simp
    field_simp
  have c₃ : circleMean (fun α => Real.sin α * Real.cos α) = 0 := by
    unfold circleMean
    rw [integral_sin_mul_cos₁]
    simp
  rw [c₁,c₂,c₃]
  ring

theorem sway_le (p q α : ℝ) : sway p q α ^ 2 ≤ p^2+q^2 := by
  unfold sway
  nlinarith [sq_nonneg (p*Real.sin α - q*Real.cos α),Real.sin_sq_add_cos_sq α]

theorem rise_cont : ContinuousOn rise (Ici 0) := fun _ hx => (rise_within hx).continuousWithinAt

theorem rise_comp {w : ℝ → ℝ} (hw : Continuous w) (h0 : ∀ α, 0 ≤ w α) : Continuous fun α => rise (w α) :=
  rise_cont.comp_continuous hw h0

/-- The mean of the function at a fluctuating energy. -/
theorem mean_taylor {b lo hi N : ℝ} (h0 : 0 ≤ lo) (hN : ∀ z ∈ Icc lo hi, rise2 z ≤ N) (hb : b ∈ Icc lo hi)
    (hw : ∀ α, b + sway p q α ∈ Icc lo hi) : |circleMean (fun α => rise (b + sway p q α)) - rise b| ≤ N * (p^2+q^2)/2 := by
  have hc : Continuous fun α => rise (b + sway p q α) :=
    rise_comp (continuous_const.add (sway_cont p q)) fun α => h0.trans (hw α).1
  have h₁ := circle_abs (F := fun α => rise (b + sway p q α) + (-rise b + -rise1 b * sway p q α)) (G := fun α => N * sway p q α ^ 2)
    (hc.add (continuous_const.add ((sway_cont p q).const_mul _))) (((sway_cont p q).pow 2).const_mul _) fun α => by
      have := rise_taylor h0 hN hb (hw α)
      rw [show b + sway p q α - b = sway p q α by ring] at this
      calc _ = |rise (b + sway p q α) - rise b - rise1 b * sway p q α| := by ring_nf
        _ ≤ _ := this
  rw [circle_mul,circle_square,circle_add (G := fun α => -rise b + -rise1 b * sway p q α) hc
      (continuous_const.add ((sway_cont p q).const_mul _)),circle_add (F := fun _ => -rise b) continuous_const ((sway_cont p q).const_mul _),circle_const,circle_mul,circle_sway] at h₁
  calc _ = |circleMean (fun α => rise (b + sway p q α)) + (-rise b + -rise1 b * 0)| := by ring_nf
    _ ≤ _ := h₁
    _ = _ := by ring

/-- The chords of the convex function. -/
theorem rise_chord (hx : 0 ≤ x) (h : x ≤ y) : (y-x) * rise1 x ≤ rise y - rise x ∧ rise y - rise x ≤ (y-x) * rise1 y := by
  have hi {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : IntervalIntegrable rise1 volume c d :=
    (rise1_cont.mono fun z (hz : z ∈ uIcc c d) => mem_Ici.mpr ((le_min hc hd).trans hz.1)).intervalIntegrable
  have e : rise y - rise x = ∫ z in x..y, rise1 z :=
    intervalIntegral.integral_interval_sub_left (hi le_rfl (hx.trans h)) (hi le_rfl hx)
  have h₁ : (∫ _ in x..y, rise1 x) ≤ ∫ z in x..y, rise1 z := intervalIntegral.integral_mono_on h intervalIntegrable_const
    (hi hx (hx.trans h)) fun z hz => rise1_mono hx hz.1
  have h₂ : (∫ z in x..y, rise1 z) ≤ ∫ _ in x..y, rise1 y := intervalIntegral.integral_mono_on h (hi hx (hx.trans h))
    intervalIntegrable_const fun z hz => rise1_mono (hx.trans hz.1) hz.2
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  rw [e]
  exact ⟨h₁,h₂⟩

/-- The change at the mean energies. -/
theorem base_loss (hs : 0 ≤ s) (hx : 0 ≤ x) (h : 2*x ≤ a-s) :
    rise (a-x) + rise (s+x) - rise a - rise s ≤ -(x/2*(rise1 (a-x/2) - rise1 (s+x/2))) := by
  have h₁ := (rise_chord (show 0 ≤ a-x/2 by linarith) (show a-x/2 ≤ a by linarith)).1
  have h₂ := (rise_chord (show 0 ≤ a-x by linarith) (show a-x ≤ a-x/2 by linarith)).1
  have h₃ := (rise_chord (show 0 ≤ s+x/2 by linarith) (show s+x/2 ≤ s+x by linarith)).2
  have h₄ := (rise_chord hs (show s ≤ s+x/2 by linarith)).2
  have h₅ := rise1_mono (show 0 ≤ s+x by linarith) (show s+x ≤ a-x by linarith)
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ x/2 by linarith)
  rw [show a - (a-x/2) = x/2 by ring] at h₁
  rw [show a-x/2 - (a-x) = x/2 by ring] at h₂
  rw [show s+x - (s+x/2) = x/2 by ring] at h₃
  rw [show s+x/2 - s = x/2 by ring] at h₄
  linarith

/-- The loss in units of the level. -/
def lossUnit (a X : ℝ) : ℝ := min (X * rise1 a) (Real.sqrt X)

theorem loss_nn (ha : 0 ≤ a) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ lossUnit a X := le_min (mul_nonneg hX (rise1_nn ha)) (Real.sqrt_nonneg _)

/-- The loss at the mean energies has the right size. -/
theorem base_lower {X : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hs₁ : s ≤ a/8) (hs₂ : s ≤ 1/8) (hx : 0 ≤ x) (hX : X ≤ 2*x) (hX0 : 0 ≤ X)
    (hxa : 2*x ≤ a-s) : rise (a-x) + rise (s+x) - rise a - rise s ≤ -(lossUnit a X/2^23) := by
  refine (base_loss hs hx hxa).trans (neg_le_neg ?_)
  have hw := rise1_nn ha
  have hL₁ : lossUnit a X ≤ X * rise1 a := min_le_left _ _
  have hL₂ : lossUnit a X ≤ Real.sqrt X := min_le_right _ _
  rcases le_total a 8 with h8 | h8
  · -- moderate energies
    have hJ : rise2 a/2^10 * (3*a/4 - a/2) ≤ rise1 (a-x/2) - rise1 (s+x/2) := by
      refine rise1_gain (by linarith) (by linarith) (by linarith) (by linarith) fun z hz => ?_
      have hz0 : 0 ≤ z := by linarith [hz.1]
      have := rise2_compare (L := 2) (by norm_num) hz0 (show z/2 ≤ a by linarith [hz.2]) (show a ≤ 2*z by linarith [hz.1])
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hr : rise1 a/384 ≤ a * rise2 a := by
      rcases le_total a 1 with h1 | h1
      · have h₁ := rise1_pow ha
        have h₂ := mul_le_mul_of_nonneg_left (rise2_low ha h1) ha
        have h₃ := pow_nonneg ha 5
        calc rise1 a/384 ≤ a^5/384 := by gcongr
          _ ≤ a*(a^4/64) := by linarith
          _ ≤ _ := h₂
      · have h₁ := rise1_two ha
        have h₂ := mul_le_mul_of_nonneg_left (rise2_high h1) ha
        have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
        have h₃ : Real.sqrt a ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
        have h₄ : 1/192 ≤ a*(1/(64*(a*Real.sqrt a))) := by
          rw [mul_one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        linarith
    have h₁ : rise1 a/2^21 ≤ rise1 (a-x/2) - rise1 (s+x/2) := by
      refine le_trans ?_ hJ
      have : rise2 a/2^10 * (3*a/4 - a/2) = a*rise2 a/2^12 := by ring
      rw [this]
      have h₂ : rise1 a/384/2^12 ≤ a*rise2 a/2^12 := by gcongr
      refine le_trans ?_ h₂
      rw [div_div]
      exact div_le_div_of_nonneg_left hw (by norm_num) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ x/2 by linarith)
    have h₃ : X * rise1 a ≤ 2*x * rise1 a := mul_le_mul_of_nonneg_right hX hw
    linarith
  · rcases le_total x 1 with h1 | h1
    · have hJ : 1/256 * (2-1) ≤ rise1 (a-x/2) - rise1 (s+x/2) := by
        refine rise1_gain (by linarith) (by linarith) (by norm_num) (by linarith) fun z hz => ?_
        refine le_trans ?_ (rise2_high hz.1)
        have h₁ : Real.sqrt z ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [hz.2]
        have h₂ : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith [hz.1])
        have h₃ : 0 < z := by linarith [hz.1]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have := mul_le_mul hz.2 h₁ h₂.le (by norm_num)
        linarith
      have h₂ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ x/2 by linarith)
      have h₃ : X * rise1 a ≤ 2*x * 2 := mul_le_mul hX (rise1_two ha) hw (by linarith)
      linarith
    · have hx0 : 0 < x := by linarith
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hJ : 1/(256*(x*Real.sqrt x)) * (3*x/2 - x) ≤ rise1 (a-x/2) - rise1 (s+x/2) := by
        refine rise1_gain (by linarith) (by linarith) (by linarith) (by linarith) fun z hz => ?_
        have hz1 : 1 ≤ z := h1.trans hz.1
        refine le_trans ?_ (rise2_high hz1)
        have h₁ : Real.sqrt z ≤ 2*Real.sqrt x := by
          rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hx0.le]; linarith [hz.2]
        have h₂ : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith)
        have h₃ : 0 < z := by linarith
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have := mul_le_mul (show z ≤ 2*x by linarith [hz.2]) h₁ h₂.le (by positivity)
        linarith
      have h₂ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ x/2 by linarith)
      have h₃ : x/2*(1/(256*(x*Real.sqrt x)) * (3*x/2 - x)) = Real.sqrt x/1024 := by
        have := Real.sq_sqrt hx0.le
        field_simp
        nlinarith
      rw [h₃] at h₂
      have h₄ : Real.sqrt X ≤ 2*Real.sqrt x := by
        rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hx0.le]; linarith
      linarith

end Kinetic.Printed
end
