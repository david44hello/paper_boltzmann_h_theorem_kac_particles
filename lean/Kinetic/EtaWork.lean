module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PerturbationMotion
public import Kinetic.PerturbationLimit
public import Kinetic.WidthWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def etaWork (δ η : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (f m : Density) (U : Pair → ℝ) : ℝ :=
  rotationWork R (perturbedPair δ η f m) (Function.uncurry (smoothFlux δ U))

theorem motionFactor_nonneg {a B δ M : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) :
    0 ≤ motionFactor a B δ M := by
  have hb := zero_le_one.trans hB
  unfold motionFactor
  positivity

theorem actionConstant_nonneg (B : ℝ) : 0 ≤ actionConstant B := by
  unfold actionConstant nearConstant
  positivity

theorem eta_work_result {δ a B ψ M : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ)
    {f m : Density} (hf : Admissible f) (hm : Admissible m)
    (hM : mass f + energy f ≤ M) (hp : ∀ v, 0 < smooth δ m v)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k-R k‖ ≤ ψ*‖k‖)
    {U : Pair → ℝ} (hU : Measurable U) (hA : rotA R w (binaryDensity f) U < ⊤)
    {η : ℕ → ℝ} (he : ∀ n, 0 < η n) (he' : ∀ n, η n ≤ 1) (ht : Tendsto η atTop (𝓝 0)) :
    (∀ n, |etaWork δ (η n) R f m U|^2 ≤
      (actionConstant B * motionFactor a B δ (M+(mass m + energy m))) *
        (rotA R w (binaryDensity f) U).toReal * (ENNReal.ofReal (ψ^2)).toReal) ∧
    Tendsto (fun n => etaWork δ (η n) R f m U) atTop
      (𝓝 (smoothWork δ R (binaryDensity f) U)) := by
  let F := binaryDensity (smooth δ f)
  let V := Function.uncurry (smoothFlux δ U)
  let G := fun n => perturbedPair δ (η n) f m
  let L := motionFactor a B δ (M+(mass m + energy m))
  have hL : 0 ≤ L := motionFactor_nonneg hw.one_le hd
  have hF : Measurable F := binary_measurable (smooth_measurable hf.1 δ)
  have hV : Measurable V := smoothFlux_meas hU δ
  have hF₀ : ∀ z, 0 ≤ F z := binary_nonneg (smooth_admissible hf hd hd').2.1
  have hG (n) := perturbed_pair_props hf hm hd hd' (he n) hp
  have hc := binary_action_bound hw ha hu hd hf hU hA
  have hv : rotA R w F V < ⊤ := hc.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)
  have hbase : rotD R w F < ⊤ := (binary_motion_bound hw ha hu hd hd' hψ hf hM hR).trans_lt
    ENNReal.ofReal_lt_top
  have hh (n) : rotD R w (G n) ≤ ENNReal.ofReal (L * ψ^2) := by
    have h := binary_motion_bound hw ha hu hd hd' hψ (perturb_admissible hf hm (he n).le)
      (perturb_energy_bound hf hm (he' n) hM) hR
    rw [smooth_perturb hf hm _ hd] at h
    exact h
  have hi (n) := (hh n).trans_lt ENNReal.ofReal_lt_top
  have hb (n) : (rotD R w (G n)).toReal ≤ L * ψ^2 := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hL (sq_nonneg ψ))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh n)
  constructor
  · intro n
    have h := (work_perturb_bound hw hF (hG n).1 hV hF₀ (hG n).2.1 (hG n).2.2 hv (hi n)).2.2
    have ha' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA).ne hc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (actionConstant_nonneg _)] at ha'
    rw [ENNReal.toReal_ofReal (sq_nonneg _)]
    refine (abs_integral_sq _).trans (h.trans ((mul_le_mul ha' (hb n)
      ENNReal.toReal_nonneg (mul_nonneg (actionConstant_nonneg _) ENNReal.toReal_nonneg)).trans_eq ?_))
    unfold L
    ring
  · have h := work_perturb_limit hw hF (fun n => (hG n).1) hV hF₀
      (fun n => (hG n).2.1) (fun n => (hG n).2.2) hv hbase hi hb
      (ae_of_all _ (perturbed_pair_tendsto ht))
    unfold F at h
    rw [binary_smoothing hd] at h
    exact h

end Kinetic
end
