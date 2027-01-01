module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- In the stated open interval of repulsive force exponents, energy suffices in Xu's criterion. -/
theorem xu_energy {s : ℝ} (hs : 2 * Real.sqrt 5 - 1 < s) (hu : s < 5) :
    let γ := (s-5)/(s-1)
    let ν := 2/(s-1)
    (-1 : ℝ) < γ ∧ γ < 0 ∧ 0 < ν ∧ ν < 1 ∧ 0 < γ + ν ∧ γ^2 / (γ + ν) < 2 := by
  dsimp only
  have hsq : (Real.sqrt 5) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hroot : 2 < Real.sqrt 5 := by
    by_contra! h
    have hp : 0 ≤ (2 - Real.sqrt 5) * (2 + Real.sqrt 5) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith only [hsq, hp]
  have hs3 : 3 < s := by
    linarith only [hs, hroot]
  have hd : 0 < s - 1 := by
    linarith only [hs3]
  have hbig : 20 < (s + 1) ^ 2 := by
    have ha : 0 < s + 1 - 2 * Real.sqrt 5 := by
      linarith only [hs]
    have hb : 0 < s + 1 + 2 * Real.sqrt 5 := by
      linarith only [hs3, hroot]
    nlinarith only [hsq, mul_pos ha hb]
  have hsum : 0 < (s - 5) / (s - 1) + 2 / (s - 1) := by
    rw [← add_div]
    exact div_pos (by linarith only [hs3]) hd
  refine ⟨?_, ?_, ?_, ?_, hsum, ?_⟩
  · rw [lt_div_iff₀ hd]
    linarith only [hs3]
  · exact div_neg_of_neg_of_pos (by linarith only [hu]) hd
  · exact div_pos (by norm_num) hd
  · rw [div_lt_iff₀ hd]
    linarith only [hs3]
  · rw [div_lt_iff₀ hsum, ← add_div, div_pow, ← mul_div_assoc,
      div_lt_iff₀ (pow_pos hd 2), pow_two (s - 1), ← mul_assoc,
      div_mul_cancel₀ _ hd.ne']
    nlinarith only [hbig]

end Kinetic
end
