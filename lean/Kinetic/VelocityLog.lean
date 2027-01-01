module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorDensity
public import Kinetic.TimeEntropy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def velocityLog (x : Vel) := 1 + Real.log (1+‖x‖^2)
theorem velocityLog_measurable : Measurable velocityLog := by unfold velocityLog; fun_prop

theorem velocityLog_one (x : Vel) : 1 ≤ velocityLog x :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

theorem smooth_floor_pos {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    0 < smooth δ heavyTail v := by
  obtain ⟨c,hc,hl⟩ := smooth_heavyTail_lower hd
  exact (mul_pos hc (show 0 < heavyTail v by unfold heavyTail; positivity)).trans_le (hl v)

theorem log_between {c C x : ℝ} (hc : 0 < c) {v : Vel}
    (hl : c * heavyTail v ≤ x) (hu : x ≤ C) :
    |Real.log x| ≤ (|Real.log c| + |C| + 5) * velocityLog v := by
  have hv : 0 < heavyTail v := by unfold heavyTail; positivity
  have hx := (mul_pos hc hv).trans_le hl
  have h := Real.log_le_log (mul_pos hc hv) hl
  rw [Real.log_mul hc.ne' hv.ne', heavyTail, Real.log_pow, Real.log_inv] at h
  have h' := Real.log_le_sub_one_of_pos hx
  have h₀ := le_mul_of_one_le_right
    (add_nonneg (abs_nonneg (Real.log c)) (abs_nonneg C)) (velocityLog_one v)
  rw [add_mul, abs_le]
  unfold velocityLog at *
  norm_num at h
  constructor <;> linarith [neg_le_abs (Real.log c), Real.log_nonneg
    (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg ‖v‖)), abs_nonneg C,
      le_abs_self C, abs_nonneg (Real.log c)]

theorem uniform_log_bound {f : Path} {T δ η : ℝ} (hf : EnergyBound f T) (hd : 0 < δ)
    (h₁ : δ ≤ 1) (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ v,
      |Real.log (perturbedDensity (f t) heavyTail δ η v)| ≤ C * velocityLog v := by
  obtain ⟨M,hM⟩ := hf.2.2.2
  obtain ⟨c,hc,hl⟩ := smooth_heavyTail_lower hd
  let A := (2*Real.pi*δ^2)^(-3/2:ℝ)
  let L := A * M + η * (A * mass heavyTail)
  refine ⟨|Real.log (η*c)| + |L| + 5, by positivity, ?_⟩
  intro t ht v
  have h := hf.2.2.1 t ht
  have hp := (smooth_admissible h hd h₁).2.1 v
  have ha : 0 ≤ A := by unfold A; positivity
  have hm : mass (f t) ≤ M := (le_add_of_nonneg_right
    (integral_nonneg (fun v => mul_nonneg (sq_nonneg ‖v‖) (h.2.1 v)))).trans (hM t ht)
  apply log_between (mul_pos he hc)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hl v) he.le).trans (le_add_of_nonneg_left hp)
  · exact add_le_add ((smooth_upper h hd v).trans (mul_le_mul_of_nonneg_left hm ha))
      (mul_le_mul_of_nonneg_left (smooth_upper heavyTail_admissible hd v) he.le)

end Kinetic
end
