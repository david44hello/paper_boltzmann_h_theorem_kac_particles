module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauPositive
public import Kinetic.EtaWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def landauEta (δ η : ℝ) (i : Fin 3) (f m : Density) (U : Pair → ℝ) :=
  scalarIntegral (perturbedPair δ η f m) (angularSmooth δ i (binaryDensity (perturb η f m)))
    (Function.uncurry (smoothFlux δ U))

def landauFixed (δ : ℝ) (i : Fin 3) (f : Density) (U : Pair → ℝ) :=
  scalarIntegral (binaryDensity (smooth δ f)) (angularSmooth δ i (binaryDensity f))
    (Function.uncurry (smoothFlux δ U))

theorem binary_landau_motion {δ a M : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hd' : δ ≤ 1) {f : Density} (hf : Admissible f)
    (hM : mass f + energy f ≤ M) (i : Fin 3) :
    scalarAction (-a) (binaryDensity (smooth δ f)) (angularSmooth δ i (binaryDensity f)) ≤
      ENNReal.ofReal (motionFactor a 1 δ M) := by
  rw [binary_smoothing hd]
  have he := landau_motion ha hu hd hd' (binary_integrable hf.2.2.1) (binary_measurable hf.1)
    (binary_nonneg hf.2.1) (binary_even f) i
  refine he.trans ((mul_le_mul_right (binary_moment_bound hf hM) _).trans_eq ?_)
  have hc : 0 ≤ factorL a δ := by unfold factorL; positivity
  rw [← ENNReal.ofReal_mul hc]
  simp only [factorL,motionFactor,one_mul]

theorem landau_eta_result {δ a M : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    {f m : Density} (hf : Admissible f) (hm : Admissible m)
    (hM : mass f + energy f ≤ M) (hp : ∀ v, 0 < smooth δ m v)
    {U : Pair → ℝ} (hU : Measurable U) (hA : scalarAction a (binaryDensity f) U < ⊤)
    (i : Fin 3) {η : ℕ → ℝ} (he : ∀ n, 0 < η n) (he' : ∀ n, η n ≤ 1)
    (ht : Tendsto η atTop (𝓝 0)) :
    (∀ n, |landauEta δ (η n) i f m U|^2 ≤
      (actionConstant 1 * motionFactor a 1 δ (M+(mass m + energy m))) *
        (scalarAction a (binaryDensity f) U).toReal) ∧
    Tendsto (fun n => landauEta δ (η n) i f m U) atTop (𝓝 (landauFixed δ i f U)) := by
  let F := binaryDensity (smooth δ f)
  let V := Function.uncurry (smoothFlux δ U)
  let H := fun n => perturbedPair δ (η n) f m
  let K := fun n => angularSmooth δ i (binaryDensity (perturb (η n) f m))
  let L := motionFactor a 1 δ (M+(mass m + energy m))
  have hL : 0 ≤ L := motionFactor_nonneg le_rfl hd
  have hF : Measurable F := binary_measurable (smooth_measurable hf.1 δ)
  have hV : Measurable V := smoothFlux_meas hU δ
  have hF₀ : ∀ z, 0 ≤ F z := binary_nonneg (smooth_admissible hf hd hd').2.1
  have hH (n) := perturbed_pair_props hf hm hd hd' (he n) hp
  have hK (n) : Measurable (K n) := angularSmooth_measurable
    (binary_measurable (perturb_admissible hf hm (he n).le).1) δ i
  have hc : scalarAction a F V ≤ ENNReal.ofReal (actionConstant 1) *
      scalarAction a (binaryDensity f) U :=
    binary_action_bound (radialPower_weight a) ha hu hd hf hU hA
  have hv := hc.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)
  have hbase := (binary_landau_motion ha hu hd hd' hf hM i).trans_lt ENNReal.ofReal_lt_top
  have hh (n) : scalarAction (-a) (H n) (K n) ≤ ENNReal.ofReal L := by
    have h := binary_landau_motion ha hu hd hd' (perturb_admissible hf hm (he n).le)
      (perturb_energy_bound hf hm (he' n) hM) i
    rw [smooth_perturb hf hm _ hd] at h
    exact h
  have hi (n) := (hh n).trans_lt ENNReal.ofReal_lt_top
  have hb (n) : (scalarAction (-a) (H n) (K n)).toReal ≤ L := by
    simpa only [ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh n)
  constructor
  · intro n
    have h := (scalar_work_cs hF hF₀ hV (hH n).1 (hK n) (hH n).2.2 hv (hi n)).2
    have ha' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA).ne hc
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (actionConstant_nonneg _)] at ha'
    refine (abs_integral_sq _).trans (h.trans ((mul_le_mul ha' (hb n)
      ENNReal.toReal_nonneg (mul_nonneg (actionConstant_nonneg _) ENNReal.toReal_nonneg)).trans_eq ?_))
    unfold L
    ring
  · exact scalar_perturb_limit hF hF₀ hV (angularSmooth_measurable (binary_measurable hf.1) δ i)
      (fun n => (hH n).1) hK (fun n => (hH n).2.2) hv hbase hi hb
      (perturbed_pair_tendsto ht) (fun x => angularSmooth_eta hd hf hm i x ht)

end Kinetic
end
