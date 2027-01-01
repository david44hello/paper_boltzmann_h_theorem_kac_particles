module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauLinear

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def baseRestrict (n : ℕ) (B F U : Pair → ℝ) :=
  {z | F z ≤ (n:ℝ) * B z}.indicator U

theorem baseRestrict_measurable {B F U : Pair → ℝ} (hb : Measurable B)
    (hf : Measurable F) (hu : Measurable U) (n : ℕ) :
    Measurable (baseRestrict n B F U) :=
  hu.indicator (measurableSet_le hf (hb.const_mul _))

theorem baseRestrict_eq {B : Pair → ℝ} (hp : ∀ z, 0 < B z)
    (F U : Pair → ℝ) (z : Pair) :
    ∀ᶠ n in atTop, baseRestrict n B F U z = U z := by
  obtain ⟨m,hm⟩ := exists_nat_gt (F z / B z)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h : F z ≤ (n:ℝ) * B z :=
    (div_le_iff₀ (hp z)).mp (hm.le.trans (by exact_mod_cast hn))
  exact indicator_of_mem h U

theorem baseRestrict_action_le (a : ℝ) (B F U : Pair → ℝ) (n : ℕ) :
    scalarAction a F (baseRestrict n B F U) ≤ scalarAction a F U ∧
    scalarAction a F (U - baseRestrict n B F U) ≤ scalarAction a F U := by
  simp only [scalarAction_formula]
  constructor <;> apply lintegral_mono <;> intro z <;>
    by_cases h : F z ≤ (n:ℝ) * B z <;> simp [baseRestrict,indicator,h,quadratic]

theorem baseRestrict_action_finite {a : ℝ} {B F U : Pair → ℝ}
    (hb : ∀ z, 0 < B z) (hf : ∀ z, 0 ≤ F z)
    (ha : scalarAction a F U < ⊤) (n : ℕ) :
    scalarAction a B (baseRestrict n B F U) < ⊤ := by
  let C := (n:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) ha)
  rw [scalarAction_formula,scalarAction_formula,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal C)]
  apply mul_le_mul_right
  by_cases h : F z ≤ (n:ℝ) * B z
  · rw [baseRestrict,indicator_of_mem h]
    rcases (hf z).eq_or_lt with he|he
    · by_cases hz : U z = 0
      · simp [hz,quadratic]
      simp [← he,quadratic,hz,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    rw [quadratic_pos_formula (hb z),quadratic_pos_formula he,← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    have hle : F z ≤ C * B z := h.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hb z).le)
    rw [← mul_div_assoc,div_le_div_iff₀ (hb z) he]
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq (by ring)
  · simp [baseRestrict,indicator,h,quadratic]

theorem baseRestrict_action_limit {a : ℝ} {B F U : Pair → ℝ}
    (hb : ∀ z, 0 < B z) (hm : Measurable B) (hf : Measurable F) (hu : Measurable U)
    (ha : scalarAction a F U < ⊤) :
    Tendsto (fun n => scalarAction a F (U - baseRestrict n B F U)) atTop (𝓝 0) := by
  let w (z : Pair) := ENNReal.ofReal (‖z.2‖^a)
  have hw : Measurable w := by unfold w; fun_prop
  simp only [scalarAction_formula] at ha ⊢
  have h := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure Pair))
    (f := fun _ => 0) (fun z => w z * quadratic (U z) (F z))
    (fun n => hw.mul (measurable_action_density
      (hu.sub (baseRestrict_measurable hm hf hu n)) hf))
  rw [lintegral_zero] at h
  apply h _ ha.ne
  · filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [baseRestrict_eq hb F U z] with n hn
    simp [hn,quadratic]
  · intro n
    filter_upwards with z
    by_cases h : F z ≤ (n:ℝ) * B z <;> simp [baseRestrict,indicator,h,quadratic]

end Kinetic
end
