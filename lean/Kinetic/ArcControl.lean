module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ArcWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem arc_cost_bound {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) {f : Density} (hp : ∀ v, 0 ≤ f v)
    (R : Vel ≃ₗᵢ[ℝ] Vel) {U : Pair → ℝ} {z : Pair} (hz : 0 < ‖z.2‖)
    (h : actionDensity R w (binaryDensity f) U z < ⊤) :
    (U z * arcWeight z)^2 ≤ (actionDensity R w (binaryDensity f) U z).toReal *
      (B * arcFactor a * (energyEnvelope f z + energyEnvelope f (turn R z))) := by
  have hx := binary_nonneg hp z
  have hy := binary_nonneg hp (turn R z)
  have hm := mean_nonneg hx hy
  have hm' : localMean R (binaryDensity f) z ≤ binaryDensity f z + binaryDensity f (turn R z) :=
    (mean_upper hx hy).trans (by linarith)
  have he := quadratic_finite_sq (u := U z) (mul_nonneg (hw.pos hz).le hm) h
  have he' : arcScale (turn R z) = arcScale z := by simp [arcScale, turn]
  rw [mul_pow,he]
  unfold actionDensity localMean energyEnvelope
  rw [he', ← mul_add, ← mul_assoc (B * arcFactor a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (arcWeight_control hw ha hu hz) hm' hm
      (mul_nonneg (mul_nonneg (zero_le_one.trans hw.one_le) (sq_nonneg _))
        (zero_le_one.trans (arcScale_one _)))) ENNReal.toReal_nonneg)
  unfold localMean
  exact le_of_eq (by ring)

theorem arc_cs {a B M : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) {f : Density} (hf : Admissible f)
    (hM : mass f + energy f ≤ M) {R : Vel ≃ₗᵢ[ℝ] Vel} {U : Pair → ℝ}
    (hU : Measurable U) (hfin : rotA R w (binaryDensity f) U < ⊤) :
    Integrable (fun z => U z * arcWeight z) ∧
    (∫ z, |U z * arcWeight z|)^2 ≤
      (rotA R w (binaryDensity f) U).toReal * (B * arcFactor a * (10*M^2)) := by
  obtain ⟨ht,hi⟩ := real_action (binary_measurable hf.1) hU hw.measurable hfin
  obtain ⟨he,heq⟩ := energy_envelope_integrable hf
  have hr : Integrable (fun z => energyEnvelope f (turn R z)) :=
    (turn_preserves R).integrable_comp_of_integrable he
  have hb : 0 ≤ B * arcFactor a := mul_nonneg (zero_le_one.trans hw.one_le) (sq_nonneg _)
  have hn (z) : 0 ≤ energyEnvelope f z :=
    mul_nonneg (zero_le_one.trans (arcScale_one z)) (binary_nonneg hf.2.1 z)
  have hj : Integrable (fun z => B * arcFactor a *
      (energyEnvelope f z + energyEnvelope f (turn R z))) := (he.add hr).const_mul _
  obtain ⟨h₁,h₂⟩ := weak_change_integrable hi hj (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (ae_of_all _ fun z => mul_nonneg hb (add_nonneg (hn _) (hn _)))
    (hU.mul arcWeight_meas).aestronglyMeasurable (by
      filter_upwards [ht,pair_norm_pos] with z h hz
      exact arc_cost_bound hw ha hu hf.2.1 R hz h)
  refine ⟨h₁, h₂.trans ?_⟩
  have he' : (∫ z, (actionDensity R w (binaryDensity f) U z).toReal) =
      (rotA R w (binaryDensity f) U).toReal :=
    integral_toReal (measurable_actionDensity (binary_measurable hf.1) hU hw.measurable R).aemeasurable ht
  rw [he', integral_const_mul, integral_add he hr, rotate_integral, heq]
  have hx : 0 ≤ mass f := integral_nonneg hf.2.1
  have hy : 0 ≤ energy f := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf.2.1 v)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb) ENNReal.toReal_nonneg
  have hm : mass f ≤ M := by linarith
  have hem : energy f ≤ M := by linarith
  nlinarith only [pow_le_pow_left₀ hx hm 2,mul_le_mul hm hem hy (hx.trans hm)]

end Kinetic
end
