module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauGaussian
public import Kinetic.WeightedCS

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def scalarEnergy (a : ℝ) (F G : Pair → ℝ) (z : Pair) :=
  ENNReal.ofReal (radialPower a z.2) * quadratic (G z) (F z)

theorem scalar_energy_measurable (a : ℝ) {F G : Pair → ℝ} (hm : Measurable F)
    (hg : Measurable G) : Measurable (scalarEnergy a F G) :=
  ((radialPower_weight a).1.comp measurable_snd).ennreal_ofReal.mul
    (measurable_action_density hg hm)

theorem scalar_energy_real {a : ℝ} {F G : Pair → ℝ}
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hg : Measurable G)
    (hf : scalarAction (-a) F G < ⊤) :
    Integrable (fun z => (scalarEnergy a F G z).toReal) ∧
    ∀ᵐ z : Pair, radialPower a z.2 * G z ^ 2 = F z * (scalarEnergy a F G z).toReal := by
  rw [scalarAction_formula] at hf
  have hq := scalar_energy_measurable a hm hg
  refine ⟨integrable_toReal_of_lintegral_ne_top hq.aemeasurable hf.ne, ?_⟩
  filter_upwards [pair_norm_pos,ae_lt_top hq (μ := volume) hf.ne] with z hz h
  have hw := (radialPower_weight a).pos hz
  have hfin : quadratic (G z) (F z) < ⊤ := by
    by_contra! hh
    rw [scalarEnergy,top_unique hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw).ne'] at h
    exact lt_irrefl _ h
  rw [scalarEnergy,ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, quadratic_finite_sq (hp z) hfin]
  ring

theorem energy_kernel_transfer {a w H C : ℝ} {F G m P L : Pair → ℝ}
    (hw : 0 < w) (hH : 0 < H) (hC : 0 ≤ C)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hg : Measurable G)
    (hf : scalarAction (-a) F G < ⊤)
    (hP : Measurable P) (hP₀ : ∀ z, 0 ≤ P z) {B : ℝ} (hPb : ∀ z, P z ≤ B)
    (hL : Measurable L) (hm₀ : ∀ z, 0 ≤ m z) (hmi : Integrable (fun z => m z * F z))
    (hmH : (∫ z, m z * F z) ≤ H)
    (hb : ∀ z : Pair, 0 < ‖z.2‖ → w * (L z)^2 ≤ m z * (P z * (C * radialPower a z.2))) :
    Integrable (fun z => L z * G z) ∧
    ENNReal.ofReal w * quadratic (∫ z, L z * G z) H ≤
      ∫⁻ z, ENNReal.ofReal (P z) * (ENNReal.ofReal C * scalarEnergy a F G z) := by
  let Q := scalarEnergy a F G
  obtain ⟨hi,he⟩ := scalar_energy_real hm hp hg hf
  let d (z) := P z * (C * (Q z).toReal)
  have hd : Integrable d := (hi.const_mul C).bdd_mul hP.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (hP₀ z)).trans_le (hPb z))
  have hdn z : 0 ≤ d z := mul_nonneg (hP₀ z) (mul_nonneg hC ENNReal.toReal_nonneg)
  have hh : ∀ᵐ z, (L z * G z)^2 ≤ m z * F z * (d z / w) := by
    filter_upwards [pair_norm_pos,he] with z hz he'
    rw [← mul_div_assoc,le_div_iff₀ hw]
    calc
      _ = (w * (L z)^2) * (G z)^2 := by ring
      _ ≤ (m z * (P z * (C * radialPower a z.2))) * (G z)^2 :=
        mul_le_mul_of_nonneg_right (hb z hz) (sq_nonneg _)
      _ = m z * P z * C * (radialPower a z.2 * G z^2) := by ring
      _ = _ := by rw [he']; unfold d Q; ring
  obtain ⟨hj,hcs⟩ := weighted_cs hmi (hd.div_const w)
    (ae_of_all _ fun z => mul_nonneg (hm₀ z) (hp z))
    (ae_of_all _ fun z => div_nonneg (hdn z) hw.le) (hL.mul hg).aestronglyMeasurable hh hmH
  refine ⟨hj,?_⟩
  rw [integral_div, ← mul_div_assoc, le_div_iff₀ hw] at hcs
  rw [quadratic_pos_formula hH,← ENNReal.ofReal_mul hw.le]
  have hr : w * ((∫ z, L z * G z)^2 / H) ≤ ∫ z, d z := by
    rw [← mul_div_assoc,div_le_iff₀ hH,mul_comm w, mul_comm _ H]
    exact hcs
  refine (ENNReal.ofReal_le_ofReal hr).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ hdn)]
  apply lintegral_mono
  intro z
  dsimp only [d]
  rw [ENNReal.ofReal_mul (hP₀ z), ENNReal.ofReal_mul hC]
  exact mul_le_mul_right (mul_le_mul_right ENNReal.ofReal_toReal_le _) _

end Kinetic
end
