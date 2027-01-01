module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem centered_energy (g : Density) (h : Admissible g) (a : Vel) :
    Integrable (fun v => ‖v-a‖^2 * g v) ∧
    (∫ v, ‖v-a‖^2 * g v) = energy g - 2 * inner ℝ (momentum g) a + ‖a‖^2 * mass g := by
  obtain ⟨hm, hn, hg, he⟩ := h
  have hmv : Measurable (fun v : Vel => g v • v) :=
    hm.smul measurable_id
  have hv : Integrable (fun v : Vel => g v • v) := by
    refine (hg.add he).mono' hmv.aestronglyMeasurable ?_
    filter_upwards with v
    change ‖g v • v‖ ≤ g v + ‖v‖^2 * g v
    rw [norm_smul, Real.norm_of_nonneg (hn v)]
    have hb : ‖v‖ ≤ 1 + ‖v‖^2 := by
      nlinarith [sq_nonneg (‖v‖ - 1)]
    calc
      g v * ‖v‖ ≤ g v * (1 + ‖v‖^2) :=
        mul_le_mul_of_nonneg_left hb (hn v)
      _ = g v + ‖v‖^2 * g v := by ring
  let L : Vel →L[ℝ] ℝ := innerSL ℝ a
  have hL : Integrable (fun v : Vel => L (g v • v)) := by
    refine (hv.norm.const_mul ‖L‖).mono' ?_ ?_
    · exact (L.continuous.measurable.comp hmv).aestronglyMeasurable
    · filter_upwards with v
      exact L.le_opNorm (g v • v)
  have hcross : (∫ v, L (g v • v)) = inner ℝ (momentum g) a := by
    calc
      (∫ v, L (g v • v)) = L (∫ v, g v • v) :=
        L.integral_comp_comm hv
      _ = inner ℝ (momentum g) a := by
        change inner ℝ a (momentum g) = inner ℝ (momentum g) a
        exact real_inner_comm _ _
  have hpoint : (fun v : Vel => ‖v-a‖^2 * g v) =
      (fun v : Vel => ‖v‖^2 * g v - 2 * L (g v • v) + ‖a‖^2 * g v) := by
    funext v
    have hLv : L (g v • v) = g v * inner ℝ v a := by
      rw [map_smul, smul_eq_mul]
      change g v * inner ℝ a v = g v * inner ℝ v a
      rw [real_inner_comm a v]
    rw [norm_sub_sq_real, hLv]
    ring
  have htwo : Integrable (fun v : Vel => 2 * L (g v • v)) :=
    hL.const_mul 2
  have ha : Integrable (fun v : Vel => ‖a‖^2 * g v) :=
    hg.const_mul (‖a‖^2)
  have hsub : Integrable (fun v : Vel => ‖v‖^2 * g v - 2 * L (g v • v)) :=
    he.sub htwo
  rw [hpoint]
  constructor
  · exact hsub.add ha
  · unfold energy mass
    rw [integral_add hsub ha, integral_sub he htwo,
      integral_const_mul, integral_const_mul, hcross]

end Kinetic
end
