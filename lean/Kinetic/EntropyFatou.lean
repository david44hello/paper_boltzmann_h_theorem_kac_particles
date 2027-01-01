module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SmoothEnergy
public import Kinetic.EntropyNeg

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def gaussianFloor (v : Vel) : ℝ := Real.exp (-‖v‖^2)
def shiftedEntropy (f : Density) (v : Vel) : ℝ :=
  f v * Real.log (f v) + ‖v‖^2 * f v + gaussianFloor v

theorem floor_integrable : Integrable gaussianFloor := by
  unfold gaussianFloor
  simpa only [neg_one_mul] using gaussian_space (b := 1) zero_lt_one

theorem shiftedEntropy_nonneg {f : Density} (hf : ∀ v, 0 ≤ f v) (v : Vel) :
    0 ≤ shiftedEntropy f v := by
  unfold shiftedEntropy gaussianFloor
  linarith only [negative_entropy_bound (f v) (‖v‖^2) (hf v),
    show f v * ‖v‖^2 = ‖v‖^2 * f v by ring]

theorem shiftedEntropy_measurable {f : Density} (hf : Measurable f) :
    Measurable (shiftedEntropy f) := by
  unfold shiftedEntropy gaussianFloor
  exact ((hf.mul hf.log).add ((measurable_id.norm.pow_const (2 : ℕ)).mul hf)).add
    (by fun_prop)

theorem entropy_shift_integrable {f : Density} (hf : Admissible f) :
    Integrable (shiftedEntropy f) ↔ EntropyFinite f := by
  constructor
  · intro hi
    refine ((hi.sub floor_integrable).sub hf.2.2.2).congr ?_
    filter_upwards with v
    simp [shiftedEntropy]
  · intro hi
    exact (Integrable.add (Integrable.add hi hf.2.2.2) floor_integrable)

theorem entropy_shift_value {f : Density} (hf : Admissible f) (hi : EntropyFinite f) :
    (∫⁻ v, ENNReal.ofReal (shiftedEntropy f v)) =
      ENNReal.ofReal (entropy f + energy f + ∫ v, gaussianFloor v) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((entropy_shift_integrable hf).mpr hi)
    (ae_of_all _ (shiftedEntropy_nonneg hf.2.1))]
  unfold shiftedEntropy
  have ht : Integrable (fun v => f v * Real.log (f v) + ‖v‖^2 * f v) :=
    Integrable.add hi hf.2.2.2
  rw [integral_add ht floor_integrable, integral_add hi hf.2.2.2]
  rfl

theorem entropy_ae_lower {f : Density} (hf : Admissible f)
    {g : ℕ → Density} (hg : ∀ n, Admissible (g n)) (hi : ∀ n, EntropyFinite (g n))
    (ht : ∀ᵐ v, Tendsto (fun n => g n v) atTop (𝓝 (f v)))
    (he : Tendsto (fun n => energy (g n)) atTop (𝓝 (energy f)))
    {C : ℝ} (hb : ∀ n, entropy (g n) ≤ C) :
    EntropyFinite f ∧ entropy f ≤ C := by
  let H := fun n v => ENNReal.ofReal (shiftedEntropy (g n) v)
  have hm : ∀ n, Measurable (H n) :=
    fun n => (shiftedEntropy_measurable (hg n).1).ennreal_ofReal
  have hs : ∀ᵐ v, liminf (fun n => H n v) atTop = ENNReal.ofReal (shiftedEntropy f v) := by
    filter_upwards [ht] with v hz
    have hl := ((Real.continuous_mul_log.continuousAt.tendsto.comp hz).add
      (hz.const_mul (‖v‖^2))).add_const (gaussianFloor v)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).liminf_eq
  let m := ∫ v, gaussianFloor v
  have ha : Tendsto (fun n => C + energy (g n) + m) atTop (𝓝 (C + energy f + m)) :=
    (he.const_add C).add_const m
  have hb' (n) : (∫⁻ v, H n v) ≤ ENNReal.ofReal (C + energy (g n) + m) := by
    unfold H
    rw [entropy_shift_value (hg n) (hi n)]
    exact ENNReal.ofReal_le_ofReal (add_le_add_left (add_le_add_left (hb n) _) _)
  have h₀ (n) : 0 ≤ C + energy (g n) + m := by
    have heq : (∫ v, shiftedEntropy (g n) v) = entropy (g n) + energy (g n) + m := by
      unfold shiftedEntropy
      have hh : Integrable (fun v => g n v * Real.log (g n v) + ‖v‖^2 * g n v) :=
        Integrable.add (hi n) (hg n).2.2.2
      rw [integral_add hh floor_integrable, integral_add (hi n) (hg n).2.2.2]
      rfl
    exact ((integral_nonneg (shiftedEntropy_nonneg (hg n).2.1)).trans_eq heq).trans
      (add_le_add_left (add_le_add_left (hb n) _) _)
  have hC : 0 ≤ C + energy f + m := ge_of_tendsto' ha h₀
  have hlim := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha).liminf_eq
  have hu : (∫⁻ v, ENNReal.ofReal (shiftedEntropy f v)) ≤
      ENNReal.ofReal (C + energy f + m) := by
    rw [← lintegral_congr_ae hs]
    exact (lintegral_liminf_le hm).trans ((liminf_le_liminf (Eventually.of_forall hb')).trans_eq hlim)
  have hfi : Integrable (shiftedEntropy f) := by
    refine ⟨(shiftedEntropy_measurable hf.1).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ (hu.trans_lt ENNReal.ofReal_lt_top)
    apply lintegral_mono
    intro v
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (shiftedEntropy_nonneg hf.2.1 v)]
  have hfin := (entropy_shift_integrable hf).mp hfi
  refine ⟨hfin, ?_⟩
  rw [entropy_shift_value hf hfin] at hu
  have hle := (ENNReal.ofReal_le_ofReal_iff hC).mp hu
  exact le_of_add_le_add_right (le_of_add_le_add_right hle)

end Kinetic
end
