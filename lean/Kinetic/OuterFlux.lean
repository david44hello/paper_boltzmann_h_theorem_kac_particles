module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ActionBase
public import Kinetic.ActionTail
public import Kinetic.OuterRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def outerFlux (δ : ℝ) (U : Pair → ℝ) (z : Pair) : ℝ :=
  if δ ≤ ‖z.2‖ then U z else 0

def outerDensity (δ : ℝ) (w : Vel → ℝ) (A : Pair → ℝ≥0∞) (z : Pair) : ℝ :=
  if δ ≤ ‖z.2‖ then w z.2 * (A z).toReal else 0

theorem integrable_outer_density {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hd : 0 < δ) {A : Pair → ℝ≥0∞}
    (hi : Integrable (fun z => (A z).toReal)) :
    Integrable (outerDensity δ w A) := by
  let g : Pair → ℝ := fun z => if δ ≤ ‖z.2‖ then w z.2 else 0
  have hm : Measurable g := Measurable.ite (measurableSet_le measurable_const
    measurable_snd.norm) (hw.measurable.comp measurable_snd) measurable_const
  have hb : 0 ≤ B := zero_le_one.trans hw.one_le
  have hg : ∀ z, ‖g z‖ ≤ B * δ ^ (-a) := by
    intro z
    by_cases hz : δ ≤ ‖z.2‖
    · rw [show g z = w z.2 from if_pos hz, Real.norm_of_nonneg (hw.pos (hd.trans_le hz)).le]
      exact outer_rate hw ha hd hz
    · simp only [g, if_neg hz, norm_zero]
      positivity
  refine (hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hg)).congr ?_
  filter_upwards with z
  simp [g, outerDensity, ite_mul]

theorem nonneg_outer_density {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (hd : 0 < δ) (A : Pair → ℝ≥0∞) (z : Pair) :
    0 ≤ outerDensity δ w A z := by
  unfold outerDensity
  split
  next hz => exact mul_nonneg (hw.pos (hd.trans_le hz)).le ENNReal.toReal_nonneg
  exact le_rfl

theorem outer_action_column {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (A : Pair → ℝ≥0∞)
    (c k : Vel) (hk : 0 < ‖k‖) (z : Pair) :
    ENNReal.ofReal ((w k)⁻¹ * (smoothWeight δ c k z * outerDensity δ w A z)) ≤
      gaussianKernel δ (2*δ) Prod.snd (c,k) z *
        (ENNReal.ofReal (8 * B^2 * Real.exp 24) * A z) := by
  by_cases hz : δ ≤ ‖z.2‖
  · have hc := (center_bound hd (c-z.1)).1.le
    have hq := (rel_bound (δ := 2*δ) (by positivity) (k-z.2)).1.le
    have hb : 0 ≤ 8 * B^2 * Real.exp 24 := by positivity
    refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_toReal_le (a := A z)) _) _)
    simp only [gaussianKernel, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_mul (mul_nonneg hc hq)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (hw.pos hk)]
    simp only [smoothWeight, outerDensity, if_pos hz]
    have h := mul_le_mul_of_nonneg_left (action_tail hw ha hu hd hk hz)
      (mul_nonneg hc (ENNReal.toReal_nonneg (a := A z)))
    convert h using 1 <;> ring
  · simp [outerDensity, hz]

end Kinetic
end
