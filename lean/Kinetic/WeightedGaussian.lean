module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Particles

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma gaussian_weighted_bound (u v : Vel) {θ : ℝ} (ht : 0 < θ) :
    (1 + ‖v‖^2) * Real.exp (-‖v-u‖^2 / (2*θ)) ≤
      (1 + 8*θ) * Real.exp (‖u‖^2 / (2*θ)) *
        Real.exp (-(1 / (8*θ)) * ‖v‖^2) := by
  have hv : ‖v‖^2 ≤ 2 * ‖v-u‖^2 + 2 * ‖u‖^2 := by
    have h : ‖v‖ ≤ ‖v-u‖ + ‖u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v-u) u
    have hs := pow_le_pow_left₀ (norm_nonneg v) h 2
    nlinarith only [hs, sq_nonneg (‖v-u‖ - ‖u‖)]
  let b : ℝ := 1 / (8*θ)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hw : 1 + ‖v‖^2 ≤ (1 + 8*θ) * Real.exp (b * ‖v‖^2) := by
    have hx := Real.add_one_le_exp (b * ‖v‖^2)
    have h0 : 0 ≤ b * ‖v‖^2 := by positivity
    rw [add_mul, one_mul]
    refine add_le_add (by linarith only [hx, h0]) ?_
    calc
      ‖v‖^2 = 8*θ * (b * ‖v‖^2) := by
        dsimp [b]
        field_simp <;> ring
      _ ≤ 8*θ * Real.exp (b * ‖v‖^2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
  have he : b * ‖v‖^2 + -‖v-u‖^2 / (2*θ) ≤
      ‖u‖^2 / (2*θ) + -b * ‖v‖^2 := by
    dsimp [b]
    field_simp <;> linarith only [hv]
  calc
    (1 + ‖v‖^2) * Real.exp (-‖v-u‖^2 / (2*θ))
        ≤ ((1 + 8*θ) * Real.exp (b * ‖v‖^2)) *
            Real.exp (-‖v-u‖^2 / (2*θ)) :=
      mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ = (1 + 8*θ) *
          Real.exp (b * ‖v‖^2 + -‖v-u‖^2 / (2*θ)) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ (1 + 8*θ) *
          Real.exp (‖u‖^2 / (2*θ) + -b * ‖v‖^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = (1 + 8*θ) * Real.exp (‖u‖^2 / (2*θ)) *
          Real.exp (-(1 / (8*θ)) * ‖v‖^2) := by
      rw [Real.exp_add, mul_assoc]

theorem gaussian_weighted (gauss : ∀ b : ℝ, 0 < b → Integrable (fun v : Vel => Real.exp (-b * ‖v‖^2)))
    (m : ℝ) (u : Vel) {θ : ℝ} (hm : 0 < m) (ht : 0 < θ) :
    Admissible (maxwellian m u θ) := by
  let c : ℝ := m * (2 * Real.pi * θ) ^ (-3/2 : ℝ)
  let b : ℝ := 1 / (8*θ)
  let C : ℝ := (1 + 8*θ) * Real.exp (‖u‖^2 / (2*θ))
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hmeas : Measurable (maxwellian m u θ) := by
    unfold maxwellian
    fun_prop
  have hpos (v : Vel) : 0 ≤ maxwellian m u θ v := by
    unfold maxwellian
    positivity
  have hmajor : Integrable (fun v : Vel => c * (C * Real.exp (-b * ‖v‖^2))) :=
    ((gauss b hb).const_mul C).const_mul c
  have hbound (v : Vel) :
      maxwellian m u θ v + ‖v‖^2 * maxwellian m u θ v ≤
        c * (C * Real.exp (-b * ‖v‖^2)) := by
    calc
      maxwellian m u θ v + ‖v‖^2 * maxwellian m u θ v
          = c * ((1 + ‖v‖^2) * Real.exp (-‖v-u‖^2 / (2*θ))) := by
        dsimp [maxwellian, c]
        ring
      _ ≤ c * (C * Real.exp (-b * ‖v‖^2)) :=
        mul_le_mul_of_nonneg_left (gaussian_weighted_bound u v ht) hc
  refine ⟨hmeas, hpos, ?_, ?_⟩
  · refine hmajor.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos v)]
    exact (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg ‖v‖) (hpos v))).trans (hbound v)
  · have hwmeas : Measurable (fun v : Vel => ‖v‖^2 * maxwellian m u θ v) := by
      unfold maxwellian
      fun_prop
    refine hmajor.mono' hwmeas.aestronglyMeasurable ?_
    filter_upwards with v
    have hwpos : 0 ≤ ‖v‖^2 * maxwellian m u θ v :=
      mul_nonneg (sq_nonneg ‖v‖) (hpos v)
    rw [Real.norm_eq_abs, abs_of_nonneg hwpos]
    exact (le_add_of_nonneg_left (hpos v)).trans (hbound v)

end Kinetic
end
