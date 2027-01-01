module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauWeights

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def angularRepresentation (δ : ℝ) (G D : Pair → ℝ) :=
  (∀ c k, D (c,k) = ∫ z, smoothWeight δ c k z * G z) ∧
  (∀ c k, D (c,k) = ∫ z, residualWeight δ c k z * G z)

theorem preserve_from_representation {δ a : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    {F G D : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hn : ¬ F =ᵐ[volume] 0) (hg : Measurable G)
    (hfin : scalarAction (-a) F G < ⊤) (hD : angularRepresentation δ G D) :
    scalarAction (-a) (pairSmoothed δ F) D ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G := by
  let Q := scalarEnergy a F G
  have hq : Measurable Q := scalar_energy_measurable a hm hg
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  rw [scalarAction_formula,scalarAction_formula]
  unfold preservationConstant
  rw [ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  refine split_cost (cost_measurable hq (measurable_gaussianKernel hy))
    (gaussian_transfer hd hd hy hq _)
    (gaussian_transfer hd (s := 2*δ) (by positivity) measurable_snd hq _) ?_
  filter_upwards [pair_norm_pos] with x hx
  obtain ⟨c,k⟩ := x
  change 0 < ‖k‖ at hx
  have hH := positive_smoothing hf hp he hn hd c k
  rcases le_total ‖k‖ δ with hi | ho
  · left
    rw [hD.2]
    let m : Pair → ℝ := fun z => gRel δ k * damping δ c z
    have hm₀ z : 0 ≤ m z := mul_nonneg (rel_bound hd k).1.le
      (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le)
    have hmi : Integrable (fun z => m z * F z) := by
      simpa only [m,mul_assoc] using (damping_integrable hf hd c).const_mul (gRel δ k)
    have hmH : (∫ z, m z * F z) ≤ smoothPair δ F c k := by
      simp only [m,mul_assoc, integral_const_mul]
      exact smoothPair_lower hf he hp hd c k
    have hL : Measurable (residualWeight δ c k) := by
      unfold residualWeight reflectedWeight smoothWeight damping gCenter gRel radialFactor
      fun_prop
    exact (energy_kernel_gaussian (a := a) (k := k) (c := c) (C := 1^2 * Real.exp 81)
      hd hd hy hx (by positivity) hm hp hg hfin hL hm₀ hmi hH hmH (fun z hz => by
        rw [sub_zero]; exact residual_weight_control hd ha hu c k hx hi z hz)).2
  · right
    rw [hD.1]
    exact (energy_kernel_gaussian (a := a) (k := k) (c := c) (s := 2*δ)
      (C := 8 * 1^2 * Real.exp 24) hd (by positivity) measurable_snd hx (by positivity)
      hm hp hg hfin (measurable_smoothWeight δ c k)
      (fun z => (smoothWeight_pos hd c k z).le) (pair_integrable hf hd c k false) hH le_rfl
      (outer_weight_control hd ha hu c k ho)).2

end Kinetic
end
