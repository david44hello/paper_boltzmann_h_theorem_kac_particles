module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.DissEnvelope
public import Kinetic.DissReal
public import Kinetic.TurnKernel
public import Kinetic.MassPositive
public import Kinetic.PairOffZero
public import Kinetic.WorkMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The unweighted integrand on the finite part of the input dissipation. -/
def localJ (F : Pair → ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) : ℝ :=
  (F z - F (turn R z)) * Real.log (F z / F (turn R z))

theorem localJ_nonneg {F : Pair → ℝ} (hp : ∀ z, 0 ≤ F z) (R : Vel ≃ₗᵢ[ℝ] Vel)
    (z : Pair) : 0 ≤ localJ F R z := j_nonneg (hp _) (hp _)

theorem localJ_measurable {F : Pair → ℝ} (hm : Measurable F) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    Measurable (localJ F R) := by
  have hg := hm.comp (turn_preserves R).measurable
  exact (hm.sub hg).mul (hm.div hg).log

theorem finite_input {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    {F : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} (hm : Measurable F) (hd : rotD R w F < ⊤) :
    ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤ := by
  filter_upwards [pair_norm_pos, rotD_finite_ae hw.measurable hm hd] with z hz ht
  exact finite_unit_diss (hw.pos hz) ht

theorem positive_smoothing {F : Pair → ℝ} (hf : Integrable F)
    (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    {δ : ℝ} (hd : 0 < δ) (c k : Vel) : 0 < smoothPair δ F c k :=
  lt_of_lt_of_le (mul_pos (rel_bound hd k).1 (localMass_pos hf hp hn hd c))
    (smoothPair_lower hf he hp hd c k)

theorem positive_diss_eq {b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    diss b x y = ENNReal.ofReal (b * ((x-y)*Real.log (x/y))) := by
  apply diss_real_eq
  by_cases he : x = y
  · simp [diss, he]
  · simp [diss, he, hx.ne', hy.ne']

theorem lift_weight_bound {u p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 ≤ C) {w x y : ℝ}
    (h : u ≤ p * q * (C * (w * ((x-y) * Real.log (x/y))))) :
    ENNReal.ofReal u ≤ ENNReal.ofReal p * ENNReal.ofReal q *
      (ENNReal.ofReal C * diss w x y) := by
  refine le_trans (ENNReal.ofReal_le_ofReal h) ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hp hq), ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (mul_le_mul_right (diss_dominates _ _ _) _) _

end Kinetic
end
