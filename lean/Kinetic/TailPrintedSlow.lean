module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedShift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {x a s h X ε : ℝ}

/-- Two opposite fluctuations. -/
theorem pair_taylor {b lo hi N : ℝ} (h0 : 0 ≤ lo) (hN : ∀ z ∈ Icc lo hi, rise2 z ≤ N) (hb : b ∈ Icc lo hi)
    (h₁ : b + h ∈ Icc lo hi) (h₂ : b - h ∈ Icc lo hi) : |rise (b+h) + rise (b-h) - 2*rise b| ≤ 2*N*h^2 := by
  have a₁ := abs_le.mp (rise_taylor h0 hN hb h₁)
  have a₂ := abs_le.mp (rise_taylor h0 hN hb h₂)
  rw [show b+h-b = h by ring] at a₁
  rw [show b-h-b = -h by ring] at a₂
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- The change of the energies of two particles, if the energy `g` passes from the first to the second. -/
def shiftBy (a s g : ℝ) : ℝ := rise (a-g) + rise (s+g) - rise a - rise s

theorem unit_low (ha : 0 ≤ a) : 1 ≤ a → 1/320 ≤ rise1 a := fun h => by
  have := rise1_low ha
  rw [min_eq_right h] at this
  simpa using this

theorem min_rise1 (ha : 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) (hza : a ≤ 1 → z ≤ a) : min a 1 * rise2 z ≤ 320 * rise1 a := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h]
    have h₁ := rise1_low ha
    rw [min_eq_left h] at h₁
    have h₂ : rise2 z ≤ a^4 := (rise2_pow hz).trans (pow_le_pow_left₀ hz (hza h) 4)
    have := mul_le_mul_of_nonneg_left h₂ ha
    calc a * rise2 z ≤ a*a^4 := this
      _ ≤ _ := by linarith
  · rw [min_eq_right h]
    have := unit_low ha h
    have := rise2_one hz
    linarith

/-- The fluctuations of the energy of the fast particle. -/
theorem fast_part (ha : 0 ≤ a) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hs₁ : s ≤ ε * min a 1) (hε₁ : ε ≤ 1/64) (hx : 0 ≤ x) (hX0 : 0 ≤ X)
    (hxX : x ≤ X) (hXa : X ≤ a/2) (hr : h^2 ≤ 4*X*s) :
    |rise (a-x+h) + rise (a-x-h) - 2*rise (a-x)| ≤ 2^32 * ε * lossUnit a X := by
  have hm0 : 0 ≤ min a 1 := le_min ha zero_le_one
  have hsa : s ≤ a/64 := hs₁.trans ((mul_le_mul hε₁ (min_le_left a 1) hm0 (by norm_num)).trans (le_of_eq (by ring)))
  have hw : |h| ≤ a/4 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h₂ : 4*X*s ≤ 4*(a/2)*(a/64) := by gcongr
    nlinarith
  have hN (z : ℝ) (hz : z ∈ Icc (a/4) (4*a)) : rise2 z ≤ 4^10 * rise2 a := rise2_compare (by norm_num) ha hz.1 hz.2
  have hw' := abs_le.mp hw
  have h₁ := pair_taylor (b := a-x) (h := h) (by positivity : 0 ≤ a/4) hN ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩
  refine h₁.trans ?_
  have hr2 := rise2_nn ha
  have h₂ : 2*(4^10 * rise2 a) * h^2 ≤ 2^23 * ε * (X * (min a 1 * rise2 a)) := by
    calc 2*(4^10 * rise2 a) * h^2 ≤ 2*(4^10 * rise2 a) * (4*X*(ε * min a 1)) := by gcongr; exact hr.trans (by gcongr)
      _ = _ := by ring
  have h₃ : X * (min a 1 * rise2 a) ≤ 320 * lossUnit a X := by
    rw [lossUnit,mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · have := mul_le_mul_of_nonneg_left (min_rise1 ha ha fun _ => le_rfl) hX0
      linarith
    · have hsX := Real.sqrt_nonneg X
      have h₄ : Real.sqrt X ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
      have h₅ : Real.sqrt a * (min a 1 * rise2 a) ≤ 1 := by
        rcases le_total a 1 with h | h
        · rw [min_eq_left h]
          have b₁ : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr h
          have b₂ := (rise2_half ha).2
          nlinarith [Real.sqrt_nonneg a,mul_nonneg ha hr2]
        · rw [min_eq_right h,one_mul]
          have b₁ := rise2_root ha
          have b₂ := mul_nonneg (Real.sqrt_nonneg a) hr2
          nlinarith
      have h₆ : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0).symm
      have h₇ : 0 ≤ min a 1 * rise2 a := mul_nonneg hm0 hr2
      calc X * (min a 1 * rise2 a) = (Real.sqrt X * Real.sqrt X) * (min a 1 * rise2 a) := by rw [← h₆]
        _ = Real.sqrt X * (Real.sqrt X * (min a 1 * rise2 a)) := by ring
        _ ≤ Real.sqrt X * (Real.sqrt a * (min a 1 * rise2 a)) := by gcongr
        _ ≤ Real.sqrt X * 1 := by gcongr
        _ ≤ _ := by linarith
  have hL := loss_nn ha hX0
  calc _ ≤ 2^23 * ε * (X * (min a 1 * rise2 a)) := h₂
    _ ≤ 2^23 * ε * (320 * lossUnit a X) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hε hL]

/-- The fluctuations of the energy of the slow particle. -/
theorem slow_part (ha : 0 ≤ a) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hs₁ : s ≤ ε * min a 1) (hε₁ : ε ≤ 1/64) (hx : 0 ≤ x) (hX0 : 0 ≤ X)
    (hxX : x ≤ X) (hX : X ≤ 2*x) (hxa : x ≤ a) (hr : h^2 ≤ 4*X*s) (hn₁ : 0 ≤ s+x+h) (hn₂ : 0 ≤ s+x-h) :
    |rise (s+x+h) + rise (s+x-h) - 2*rise (s+x)| ≤ 2^40 * ε * lossUnit a X := by
  have hm0 : 0 ≤ min a 1 := le_min ha zero_le_one
  have hL := loss_nn ha hX0
  have hsX := Real.sqrt_nonneg X
  have h₆ : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0).symm
  have hr' : h^2 ≤ 8*x*s := hr.trans (by nlinarith)
  rcases le_total (64*s) x with hc | hc
  · have hw : |h| ≤ x/2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    have hN (z : ℝ) (hz : z ∈ Icc (x/2) (2*x)) : rise2 z ≤ 2^10 * rise2 x := rise2_compare (by norm_num) hx hz.1 hz.2
    have hw' := abs_le.mp hw
    have h₁ := pair_taylor (b := s+x) (h := h) (by positivity : 0 ≤ x/2) hN ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩
    refine h₁.trans ?_
    have hr2 := rise2_nn hx
    have h₂ : 2*(2^10 * rise2 x) * h^2 ≤ 2^13 * ε * (X * (min a 1 * rise2 x)) := by
      calc 2*(2^10 * rise2 x) * h^2 ≤ 2*(2^10 * rise2 x) * (4*X*(ε * min a 1)) := by gcongr; exact hr.trans (by gcongr)
        _ = _ := by ring
    have h₃ : X * (min a 1 * rise2 x) ≤ 320 * lossUnit a X := by
      rw [lossUnit,mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ ?_
      · have := mul_le_mul_of_nonneg_left (min_rise1 ha hx fun _ => hxa) hX0
        linarith
      · have b₁ := (rise2_half hx).1
        have b₂ : Real.sqrt x ≤ Real.sqrt X := Real.sqrt_le_sqrt hxX
        have b₃ : min a 1 * rise2 x ≤ rise2 x := mul_le_of_le_one_left hr2 (min_le_right _ _)
        calc X * (min a 1 * rise2 x) ≤ 2*x * rise2 x := by gcongr
          _ ≤ 320 * Real.sqrt X := by linarith
    calc _ ≤ 2^13 * ε * (X * (min a 1 * rise2 x)) := h₂
      _ ≤ 2^13 * ε * (320 * lossUnit a X) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hε hL]
  · have hw : |h| ≤ 23*s := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    have hN (z : ℝ) (hz : z ∈ Icc 0 (128*s)) : rise2 z ≤ (128*s)^4 := (rise2_pow hz.1).trans (pow_le_pow_left₀ hz.1 hz.2 4)
    have hw' := abs_le.mp hw
    have h₁ := pair_taylor (b := s+x) (h := h) le_rfl hN ⟨by linarith,by linarith⟩ ⟨hn₁,by linarith⟩ ⟨hn₂,by linarith⟩
    refine h₁.trans ?_
    have h₂ : 2*(128*s)^4 * h^2 ≤ 2^31 * (X * s^5) := by
      calc 2*(128*s)^4 * h^2 ≤ 2*(128*s)^4 * (4*X*s) := by gcongr
        _ = _ := by ring
    have hm5 : (min a 1)^5 ≤ 1 := pow_le_one₀ hm0 (min_le_right _ _)
    have hε5 : ε^5 ≤ ε := by
      have : ε^4 ≤ 1 := pow_le_one₀ hε (by linarith)
      calc ε^5 = ε^4*ε := by ring
        _ ≤ 1*ε := by gcongr
        _ = ε := one_mul ε
    have h5 : s^5 ≤ ε * (min a 1)^5 := by
      calc s^5 ≤ (ε * min a 1)^5 := pow_le_pow_left₀ hs hs₁ 5
        _ = ε^5 * (min a 1)^5 := by ring
        _ ≤ _ := by gcongr
    have h₃ : X * s^5 ≤ ε * (320 * lossUnit a X) := by
      rw [lossUnit,mul_min_of_nonneg _ _ (by norm_num),mul_min_of_nonneg _ _ hε]
      refine le_min ?_ ?_
      · have b₁ := rise1_low ha
        calc X * s^5 ≤ X * (ε * (min a 1)^5) := by gcongr
          _ ≤ X * (ε * (320 * rise1 a)) := by gcongr; linarith
          _ = _ := by ring
      · have b₁ : s ≤ 1 := hs₁.trans ((mul_le_mul hε₁ (min_le_right a 1) hm0 (by norm_num)).trans (by norm_num))
        have b₂ : Real.sqrt X ≤ 12 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
        have b₃ : s^5 ≤ ε := h5.trans (by nlinarith)
        calc X * s^5 ≤ X * ε := by gcongr
          _ = Real.sqrt X * Real.sqrt X * ε := by rw [← h₆]
          _ ≤ 12 * Real.sqrt X * ε := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hε hsX]
    calc _ ≤ 2^31 * (X * s^5) := h₂
      _ ≤ 2^31 * (ε * (320 * lossUnit a X)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hε hL]

/-- Slow partners take energy, in the mean over two opposite directions. -/
theorem slow_pair (ha : 0 ≤ a) (hs : 0 ≤ s) (hs₁ : s ≤ 1/2^66 * min a 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hr : h^2 ≤ 4*(t*a)*s) (hn₁ : 0 ≤ s + (t*(a-s)+h)) (hn₂ : 0 ≤ s + (t*(a-s)-h)) :
    shiftBy a s (t*(a-s)+h) + shiftBy a s (t*(a-s)-h) ≤ -(lossUnit a (t*a)/2^23) := by
  have hm0 : 0 ≤ min a 1 := le_min ha zero_le_one
  have hsa : s ≤ a/8 := hs₁.trans ((mul_le_mul_of_nonneg_left (min_le_left a 1) (by norm_num)).trans (by linarith))
  have hs1 : s ≤ 1/8 := hs₁.trans ((mul_le_mul_of_nonneg_left (min_le_right a 1) (by norm_num)).trans (by norm_num))
  let x := t*(a-s)
  let X := t*a
  have hx : 0 ≤ x := mul_nonneg ht (by linarith)
  have hX0 : 0 ≤ X := mul_nonneg ht ha
  have hxX : x ≤ X := by simp only [x,X]; nlinarith
  have hX : X ≤ 2*x := by simp only [x,X]; nlinarith
  have hXa : X ≤ a/2 := by simp only [X]; nlinarith
  have hxa : 2*x ≤ a-s := by simp only [x]; nlinarith
  have h₁ := (abs_le.mp (fast_part (h := h) ha hs (by norm_num) hs₁ (by norm_num) hx hX0 hxX hXa hr)).2
  have h₂ := (abs_le.mp (slow_part (h := h) ha hs (by norm_num) hs₁ (by norm_num) hx hX0 hxX hX (by linarith) hr
    (by simp only [x]; linarith) (by simp only [x]; linarith))).2
  have h₃ := base_lower ha hs hsa hs1 hx hX hX0 hxa
  have hL := loss_nn ha hX0
  have e : shiftBy a s (x+h) + shiftBy a s (x-h) = (rise (a-x+h) + rise (a-x-h)) + (rise (s+x+h) + rise (s+x-h)) - 2*rise a - 2*rise s := by
    unfold shiftBy
    rw [show a-(x+h) = a-x-h by ring,show a-(x-h) = a-x+h by ring,show s+(x+h) = s+x+h by ring,show s+(x-h) = s+x-h by ring]
    ring
  change shiftBy a s (x+h) + shiftBy a s (x-h) ≤ -(lossUnit a X/2^23)
  rw [e]
  norm_num at h₁ h₂ h₃ ⊢
  linarith

end Kinetic.Printed
end
