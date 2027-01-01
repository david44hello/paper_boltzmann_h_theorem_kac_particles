module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationLimit
public import Kinetic.MixedWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem no_work_of_zero {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    {F U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} (hf : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (hu : Measurable U) (hz : rotA R w F U = 0) :
    rotationWork R F U = 0 := by
  have he : ∀ᵐ z, actionDensity R w F U z = 0 :=
    (lintegral_eq_zero_iff (measurable_actionDensity hf hu hw.measurable R)).mp hz
  apply integral_eq_zero_of_ae
  filter_upwards [he, pair_norm_pos] with z h k
  have hq := quadratic_finite_sq (u := U z)
    (mul_nonneg (hw.pos k).le (mean_nonneg (hp z) (hp (turn R z)))) (h.trans_lt (by simp))
  change U z ^ 2 = _ * (actionDensity R w F U z).toReal at hq
  rw [h, ENNReal.toReal_zero, mul_zero] at hq
  simp [rotationPairing, sq_eq_zero_iff.mp hq]

theorem abs_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    |∫ x, f x ∂μ|^2 ≤ (∫ x, |f x| ∂μ)^2 :=
  pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2

theorem width_work_result {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hb : a ≤ 4) {R : Vel ≃ₗᵢ[ℝ] Vel}
    {F U : Pair → ℝ} (hi : Integrable F) (hf : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hu : Measurable U)
    (hA : rotA R w F U < ⊤) (hD : rotA R w F U = 0 ∨ rotD R w F < ⊤)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    (∀ n, |smoothWork (d n) R F U|^2 ≤
      (actionConstant B * preservationConstant B) * (rotA R w F U).toReal *
        (rotD R w F).toReal) ∧
    Tendsto (fun n => smoothWork (d n) R F U) atTop (𝓝 (rotationWork R F U)) := by
  rcases hD with hz | hD
  · have h0 (n) : smoothWork (d n) R F U = 0 := by
      have hn := rotation_action hw ha hb (hd n) hi hf hp he hu hA
      rw [hz, mul_zero] at hn
      exact no_work_of_zero hw (smoothPair_meas hf _) (smoothPair_nonneg hp (hd n))
        (smoothFlux_meas hu _) (nonpos_iff_eq_zero.mp hn)
    constructor
    · intro n
      simp [h0 n, hz]
    · simp_rw [h0, no_work_of_zero hw hf hp hu hz]
      exact tendsto_const_nhds
  refine ⟨?_, rotation_work_limit hw ha hb hi hf hp he hu hA hD hd ht⟩
  intro n
  have h := (smoothed_work_uniform hw ha hb (hd n) hi hf hp he hu hA hD).2
  exact (abs_integral_sq _).trans (h.trans_eq (by ring))

end Kinetic
end
