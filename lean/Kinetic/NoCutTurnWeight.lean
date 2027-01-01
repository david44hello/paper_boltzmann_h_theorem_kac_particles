module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnSpec
public import Kinetic.MeanUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Turn

/-! Weights that grow like a power, and the Gaussians that absorb them. -/

theorem bump {p s : ℝ} (hp : 0 ≤ p) (hu : p ≤ 8) (hs : 0 < s) :
    s ^ p * Real.exp (s + -(3:ℝ)/16 * s^2) ≤ Real.exp 110 := by
  have h₁ : s ^ p ≤ Real.exp (8*s) := by
    rcases le_total s 1 with h | h
    · exact (Real.rpow_le_one hs.le h hp).trans (Real.one_le_exp (by positivity))
    · refine (Real.rpow_le_rpow_of_exponent_le h hu).trans ?_
      have h₂ : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
      calc s ^ (8:ℝ) ≤ (Real.exp s) ^ (8:ℝ) := Real.rpow_le_rpow hs.le h₂ (by norm_num)
        _ = Real.exp (8*s) := by rw [← Real.exp_mul]; ring_nf
  calc _ ≤ Real.exp (8*s) * Real.exp (s + -(3:ℝ)/16 * s^2) := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = Real.exp (8*s + (s + -(3:ℝ)/16 * s^2)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s-24)])

variable {γ B δ : ℝ} {w : Vel → ℝ}

theorem weight_low (hw : PowerWeight (-γ) B w) {k : Vel} (hk : 0 < ‖k‖) : ‖k‖ ^ γ ≤ B * w k := by
  have := hw.lower k hk
  rwa [neg_neg] at this

theorem weight_high (hw : PowerWeight (-γ) B w) {k : Vel} (hk : 0 < ‖k‖) : w k ≤ B * ‖k‖ ^ γ := by
  have := hw.upper k hk
  rwa [neg_neg] at this

theorem norm_split (hd : 0 < δ) (k : Vel) : ‖k‖ ^ γ = δ ^ γ * (‖k‖/δ) ^ γ := by
  rw [← Real.mul_rpow hd.le (by positivity),mul_div_cancel₀ _ hd.ne']

/-- The growth of a small flux, in units of the width. -/
theorem gain_square (hd : 0 < δ) (k : Vel) :
    gRel δ k * gain δ k ^ 2 * δ^4 = 8 * gRel (2*δ) k * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2)) := by
  have h₁ : Real.exp (‖k‖/(2*δ)) ^ 2 = Real.exp (‖k‖/δ) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have h₂ : (‖k‖^2/δ^4)^2 * δ^4 = (‖k‖/δ)^4 := by field_simp
  unfold gain
  rw [relative_doubling hd k,mul_pow,h₁,Real.exp_add,← h₂]
  ring

theorem near_weight (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {k h : Vel} (hk : 0 < ‖k‖)
    (hh : 0 < ‖h‖) (hi : ‖h‖ ≤ δ) :
    w k * gRel δ k * gain δ k ^ 2 * ‖h‖^4 ≤ gRel (2*δ) k * ((8 * B^2 * Real.exp 110) * w h) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hg := (rel_bound hd k).1.le
  have hg' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  have hs : 0 < ‖k‖/δ := by positivity
  have h₁ : ‖h‖^4 ≤ δ^4 * (‖h‖/δ) ^ γ := by
    have h₂ : (‖h‖/δ)^(4:ℕ) ≤ (‖h‖/δ) ^ γ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).mpr hi) (by push_cast; linarith)
    calc ‖h‖^4 = δ^4 * (‖h‖/δ)^4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₃ : w k ≤ B * (δ ^ γ * (‖k‖/δ) ^ γ) := by rw [← norm_split hd]; exact weight_high hw hk
  have h₄ : (‖k‖/δ) ^ γ * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2)) ≤ Real.exp 110 := by
    rw [← mul_assoc,← Real.rpow_natCast (‖k‖/δ) 4,← Real.rpow_add hs]
    exact bump (by push_cast; linarith) (by push_cast; linarith) hs
  have h₅ : δ ^ γ * (‖h‖/δ) ^ γ ≤ B * w h := by rw [← norm_split hd]; exact weight_low hw hh
  have h₆ : 0 ≤ (‖h‖/δ) ^ γ := by positivity
  calc w k * gRel δ k * gain δ k ^ 2 * ‖h‖^4
      ≤ w k * gRel δ k * gain δ k ^ 2 * (δ^4 * (‖h‖/δ) ^ γ) :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg (hw.pos hk).le hg) (sq_nonneg _))
    _ = w k * (gRel δ k * gain δ k ^ 2 * δ^4) * (‖h‖/δ) ^ γ := by ring
    _ ≤ (B * (δ ^ γ * (‖k‖/δ) ^ γ)) * (gRel δ k * gain δ k ^ 2 * δ^4) * (‖h‖/δ) ^ γ := by gcongr
    _ = 8 * gRel (2*δ) k * B * ((‖k‖/δ) ^ γ * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2))) *
        (δ ^ γ * (‖h‖/δ) ^ γ) := by rw [gain_square hd]; ring
    _ ≤ 8 * gRel (2*δ) k * B * Real.exp 110 * (B * w h) := by gcongr
    _ = _ := by ring

theorem near_weight_action (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {k : Vel} (hk : 0 < ‖k‖) :
    gRel δ k * gain δ k ^ 2 * (δ^4 * δ ^ γ) ≤ gRel (2*δ) k * (8 * B * Real.exp 110) * w k := by
  have hg' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  have hs : 0 < ‖k‖/δ := by positivity
  have h₄ : (‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2) ≤ (‖k‖/δ) ^ γ * Real.exp 110 := by
    have : (‖k‖/δ)^(4:ℕ) = (‖k‖/δ) ^ γ * (‖k‖/δ) ^ (4-γ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hs]; congr 1; push_cast; ring
    rw [this,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bump (by linarith) (by linarith) hs) (by positivity)
  calc _ = (gRel δ k * gain δ k ^ 2 * δ^4) * δ ^ γ := by ring
    _ = 8 * gRel (2*δ) k * ((‖k‖/δ)^4 * Real.exp (‖k‖/δ + -(3:ℝ)/16 * (‖k‖/δ)^2)) * δ ^ γ := by rw [gain_square hd]
    _ ≤ 8 * gRel (2*δ) k * ((‖k‖/δ) ^ γ * Real.exp 110) * δ ^ γ := by gcongr
    _ = 8 * gRel (2*δ) k * Real.exp 110 * (δ ^ γ * (‖k‖/δ) ^ γ) := by ring
    _ ≤ 8 * gRel (2*δ) k * Real.exp 110 * (B * w k) := by rw [← norm_split hd]; gcongr; exact weight_low hw hk
    _ = _ := by ring

theorem far_weight (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) {k h : Vel} (hk : 0 < ‖k‖)
    (hh : δ ≤ ‖h‖) : w k * gRel δ (k-h) ≤ gRel (2*δ) (k-h) * ((8 * B^2 * Real.exp 110) * w h) := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hh0 := hd.trans_le hh
  have hg' := (rel_bound (δ := 2*δ) (by positivity) (k-h)).1.le
  let s := ‖k-h‖/δ
  have hs : 0 ≤ s := by positivity
  have h₁ : ‖k‖ ^ γ ≤ ‖h‖ ^ γ * Real.exp s := by
    have h₂ : ‖k‖ ≤ ‖h‖ * Real.exp s := by
      have h₃ : ‖k‖ ≤ ‖h‖ + ‖k-h‖ := by simpa using norm_add_le h (k-h)
      have h₄ : ‖k-h‖ ≤ ‖h‖ * s := by
        calc ‖k-h‖ = δ * s := by simp only [s]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hh hs
      have h₅ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hh0.le
      linarith
    calc ‖k‖ ^ γ ≤ (‖h‖ * Real.exp s) ^ γ := Real.rpow_le_rpow (norm_nonneg _) h₂ h0
      _ = ‖h‖ ^ γ * (Real.exp s) ^ γ := Real.mul_rpow hh0.le (Real.exp_pos _).le
      _ ≤ ‖h‖ ^ γ * (Real.exp s) ^ (1:ℝ) := by
        gcongr
        exact Real.one_le_exp hs
      _ = _ := by rw [Real.rpow_one]
  have h₆ : Real.exp s * Real.exp (-(3:ℝ)/16 * s^2) ≤ Real.exp 110 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s-3)])
  rw [relative_doubling hd (k-h)]
  change w k * (8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h)) ≤ _
  calc _ ≤ (B * (‖h‖ ^ γ * Real.exp s)) * (8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h)) := by
        gcongr
        exact (weight_high hw hk).trans (mul_le_mul_of_nonneg_left h₁ hB)
    _ = 8 * gRel (2*δ) (k-h) * B * (Real.exp s * Real.exp (-(3:ℝ)/16 * s^2)) * ‖h‖ ^ γ := by ring
    _ ≤ 8 * gRel (2*δ) (k-h) * B * Real.exp 110 * (B * w h) := by gcongr; exact weight_low hw hh0
    _ = _ := by ring

/-! ### The production of a sum -/

theorem log_sum {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') :
    (x+x') * Real.log ((x+x')/(y+y')) ≤ x * Real.log (x/y) + x' * Real.log (x'/y') := by
  let X := x+x'
  let Y := y+y'
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a * Real.log (X/Y) + a - b*(X/Y) ≤ a * Real.log (a/b) := by
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < (X/Y)/(a/b) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ ha.le
    have h₃ : a * ((X/Y)/(a/b) - 1) = b*(X/Y) - a := by field_simp
    rw [h₃] at h₂
    linarith
  have h₁ := key hx hy
  have h₂ := key hx' hy'
  have h₃ : y*(X/Y) + y'*(X/Y) = X := by rw [← add_mul]; exact mul_div_cancel₀ _ hY.ne'
  have h₄ : X = x+x' := rfl
  change (x+x') * Real.log (X/Y) ≤ _
  linarith

theorem diss_add {b x y x' y' : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y') :
    diss b (x+x') (y+y') ≤ diss b x y + diss b x' y' := by
  by_cases h₁ : diss b x y < ⊤
  swap
  · rw [not_lt_top_iff.mp h₁,top_add]; exact le_top
  by_cases h₂ : diss b x' y' < ⊤
  swap
  · rw [not_lt_top_iff.mp h₂,add_top]; exact le_top
  rcases admissible_pair hx hy (finite_unit_diss hb h₁) with h | h
  swap
  · rw [h.1,h.2,zero_add,zero_add]; exact le_add_self
  rcases admissible_pair hx' hy' (finite_unit_diss hb h₂) with h' | h'
  swap
  · rw [h'.1,h'.2,add_zero,add_zero]; exact le_self_add
  rw [positive_diss_eq (add_pos h.1 h'.1) (add_pos h.2 h'.2),positive_diss_eq h.1 h.2,positive_diss_eq h'.1 h'.2,
    ← ENNReal.ofReal_add (mul_nonneg hb.le (j_nonneg hx hy)) (mul_nonneg hb.le (j_nonneg hx' hy')),← mul_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hb.le)
  have a₁ := log_sum h.1 h.2 h'.1 h'.2
  have a₂ := log_sum h.2 h.1 h'.2 h'.1
  have inv {a c : ℝ} : Real.log (c/a) = -Real.log (a/c) := by rw [← Real.log_inv,inv_div]
  rw [inv (a := x+x'),inv (a := x),inv (a := x')] at a₂
  linarith

end Kinetic.NoCut.Turn
end
