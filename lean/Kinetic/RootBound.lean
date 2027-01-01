module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma sqrt_mul_self (x : ℝ≥0∞) :
    (x * x) ^ (1/2 : ℝ) = x := by
  rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_one]

private lemma sqrt_le_one_add (x : ℝ≥0∞) :
    x ^ (1/2 : ℝ) ≤ 1 + x := by
  have hx : x ≤ (1 + x) * (1 + x) := by
    calc
      x = 1 * x := (one_mul x).symm
      _ ≤ (1 + x) * (1 + x) :=
        mul_le_mul (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  calc
    x ^ (1/2 : ℝ) ≤ ((1 + x) * (1 + x)) ^ (1/2 : ℝ) :=
      ENNReal.rpow_le_rpow hx (by norm_num)
    _ = 1 + x := sqrt_mul_self (1 + x)

theorem sqrt_budget {T : ℝ} {d : ℝ → ℝ≥0∞} (h : total d 0 T < ⊤) :
    total (fun t => d t ^ (1/2 : ℝ)) 0 T < ⊤ ∧
    total (fun t => (d t * d t) ^ (1/2 : ℝ)) 0 T < ⊤ := by
  unfold total at h ⊢
  constructor
  · calc
      (∫⁻ t in Ioc (0 : ℝ) T, d t ^ (1/2 : ℝ)) ≤
          ∫⁻ t in Ioc (0 : ℝ) T, (1 + d t) := by
            apply lintegral_mono
            intro t
            exact sqrt_le_one_add (d t)
      _ < ⊤ := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, h⟩
  · simpa only [sqrt_mul_self] using h

end Kinetic
end
