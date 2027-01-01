module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauAxis

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem quadratic_axis {x : ℝ} (hx : 0 ≤ x) (e : Vel) (he : ‖e‖ = 1) (g : Fin 3 → ℝ) :
    quadratic (∑ i, e i * g i) x ≤ ∑ i, quadratic (g i) x := by
  let v : Vel := WithLp.toLp 2 g
  change quadratic (∑ i, e i * v i) x ≤ ∑ i, quadratic (v i) x
  rw [← inner_sum, ← quadratic_sum hx v]
  have hu := abs_real_inner_le_norm e v
  rw [he, one_mul] at hu
  rcases hx.eq_or_lt with h|h
  · subst x
    by_cases hv : v = 0
    · simp [hv]
    · simp [quadratic, hv]
  rw [quadratic_pos_formula h,quadratic_pos_formula h]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2) hx)

theorem angularSmooth_measurable {F : Pair → ℝ} (hm : Measurable F) (δ : ℝ) (i : Fin 3) :
    Measurable (angularSmooth δ i F) := by
  exact family_slice (U := fun _ : ℝ => angularSmooth δ i F)
    (measurable_angularSmooth (F := fun _ : ℝ => F) (hm.comp measurable_snd) δ i) 0

/-- The second estimate of Proposition 4.2, with one constant for all unit axes. -/
theorem axis_motion {δ a : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (e : Vel) (h₁ : ‖e‖ = 1) :
    scalarAction (-a) (pairSmoothed δ F) (smoothAxis δ e F) ≤
      3 * (ENNReal.ofReal (factorL a δ) * pairMoment F) := by
  let d i := scalarEnergy a (pairSmoothed δ F) (angularSmooth δ i F)
  have hd₀ (i) : Measurable (d i) :=
    scalar_energy_measurable a (smoothPair_meas hm δ) (angularSmooth_measurable hm δ i)
  have hh (i) : (∫⁻ z, d i z) ≤ ENNReal.ofReal (factorL a δ) * pairMoment F := by
    have h := landau_motion ha hu hd hd' hf hm hp he i
    rw [scalarAction_formula] at h
    exact h
  rw [scalarAction_formula]
  calc
    _ ≤ ∫⁻ z, ∑ i, d i z := by
      apply lintegral_mono
      intro z
      simp only [d,scalarEnergy,← Finset.mul_sum]
      exact mul_le_mul_right (quadratic_axis (smoothPair_nonneg hp hd z) e h₁
        (fun i => angularSmooth δ i F z)) _
    _ = ∑ i, ∫⁻ z, d i z := lintegral_finsetSum _ fun i _ => hd₀ i
    _ ≤ ∑ _i : Fin 3, ENNReal.ofReal (factorL a δ) * pairMoment F :=
      Finset.sum_le_sum fun i _ => hh i
    _ = _ := by simp

end Kinetic
end
