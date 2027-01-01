module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma exp_sub_le_tangent (a b : ℝ) :
    Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
  have ht := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (b - a) = b by ring] at ht
  linear_combination ht

private lemma cosh_sub_bound {a b s ψ : ℝ}
    (ha : |a| ≤ s) (hab : |a - b| ≤ ψ * s) :
    Real.cosh a - Real.cosh b ≤ ψ * s ^ 2 * Real.exp s := by
  have hs : 0 ≤ s := (abs_nonneg a).trans ha
  have haux : ∀ t : ℝ, t ≤ s →
      Real.exp t - Real.exp (-t) ≤ Real.exp s * (2 * s) := by
    intro t ht
    calc
      Real.exp t - Real.exp (-t)
          ≤ Real.exp t * (t - -t) := exp_sub_le_tangent t (-t)
      _ ≤ Real.exp t * (2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht]) (Real.exp_pos t).le
      _ ≤ Real.exp s * (2 * s) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (by positivity)
  have hpos := haux a (abs_le.mp ha).2
  have hneg := haux (-a) (by linarith only [(abs_le.mp ha).1])
  rw [neg_neg] at hneg
  have he : |Real.exp a - Real.exp (-a)| ≤ Real.exp s * (2 * s) := by
    exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩
  have hm : (Real.exp a - Real.exp (-a)) * (a - b) ≤
      Real.exp s * (2 * s) * (ψ * s) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul he hab (abs_nonneg _) (by positivity)
  have hc : 2 * (Real.cosh a - Real.cosh b) ≤
      2 * (ψ * s ^ 2 * Real.exp s) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    linear_combination (exp_sub_le_tangent a b) +
      (exp_sub_le_tangent (-a) (-b)) + hm
  linarith only [hc]

private lemma crossArg_abs_bound (δ : ℝ) (u v : Vel) :
    |crossArg δ u v| ≤ ‖u‖ * ‖v‖ / (2 * δ ^ 2) := by
  unfold crossArg
  rw [abs_div, abs_of_nonneg (show 0 ≤ 2 * δ ^ 2 by positivity)]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm u v) (by positivity)

theorem rot_cosh_gain {δ ψ : ℝ} (hδ : 0 < δ) (hψ : 0 ≤ ψ)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (k h : Vel) (hk : ‖k‖ ≤ δ) (hR : ‖k - R k‖ ≤ ψ * ‖k‖) :
    |Real.cosh (crossArg δ k h) - Real.cosh (crossArg δ (R k) h)| ≤
      ψ * (‖k‖/δ)^2 * (‖h‖/δ)^2 * Real.exp (‖h‖/(2*δ)) / 4 := by
  let s := ‖k‖ * ‖h‖ / (2 * δ ^ 2)
  have hx : |crossArg δ k h| ≤ s := crossArg_abs_bound δ k h
  have hy : |crossArg δ (R k) h| ≤ s := by
    simpa only [R.norm_map, s] using crossArg_abs_bound δ (R k) h
  have hd : |crossArg δ k h - crossArg δ (R k) h| ≤ ψ * s := by
    have heq : crossArg δ k h - crossArg δ (R k) h =
        crossArg δ (k - R k) h := by
      unfold crossArg
      rw [inner_sub_left, sub_div]
    rw [heq]
    calc
      |crossArg δ (k - R k) h|
          ≤ ‖k - R k‖ * ‖h‖ / (2 * δ ^ 2) :=
        crossArg_abs_bound δ (k - R k) h
      _ ≤ (ψ * ‖k‖) * ‖h‖ / (2 * δ ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR (norm_nonneg h)) (by positivity)
      _ = ψ * s := by
        dsimp [s]
        ring
  have hs : s ≤ ‖h‖ / (2 * δ) := by
    calc
      s ≤ δ * ‖h‖ / (2 * δ ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk (norm_nonneg h)) (by positivity)
      _ = ‖h‖ / (2 * δ) := by
        field_simp <;> ring
  calc
    |Real.cosh (crossArg δ k h) - Real.cosh (crossArg δ (R k) h)|
        ≤ ψ * s ^ 2 * Real.exp s := by
      refine abs_le.mpr ⟨?_, cosh_sub_bound hx hd⟩
      have hd' : |crossArg δ (R k) h - crossArg δ k h| ≤ ψ * s := by
        rw [abs_sub_comm]
        exact hd
      have hrev := cosh_sub_bound hy hd'
      linarith only [hrev]
    _ ≤ ψ * s ^ 2 * Real.exp (‖h‖ / (2 * δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
    _ = ψ * (‖k‖/δ)^2 * (‖h‖/δ)^2 * Real.exp (‖h‖/(2*δ)) / 4 := by
      dsimp [s]
      field_simp <;> ring

end Kinetic
end
