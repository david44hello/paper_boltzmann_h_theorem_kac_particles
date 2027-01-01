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
  rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1/2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

theorem sqrt_time_product {T : ℝ} {a d : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hd : Measurable d)
    (h₁ : total a 0 T < ⊤) (h₂ : total d 0 T < ⊤) :
    total (fun t => (a t * d t) ^ (1/2 : ℝ)) 0 T < ⊤ := by
  calc
    total (fun t => (a t * d t) ^ (1/2 : ℝ)) 0 T
        ≤ total (fun t => a t + d t) 0 T := by
          unfold total
          apply lintegral_mono
          intro t
          calc
            (a t * d t) ^ (1/2 : ℝ)
                ≤ ((a t + d t) * (a t + d t)) ^ (1/2 : ℝ) := by
                  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
                  exact mul_le_mul
                    (le_add_of_nonneg_right (by positivity))
                    (le_add_of_nonneg_left (by positivity))
                    (by positivity) (by positivity)
            _ = a t + d t := sqrt_mul_self _
    _ = total a 0 T + total d 0 T := by
          unfold total
          rw [lintegral_add_left ha]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩

end Kinetic
end
