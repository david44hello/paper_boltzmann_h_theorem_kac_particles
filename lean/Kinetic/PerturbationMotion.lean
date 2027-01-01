module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.BinaryWork
public import Kinetic.PerturbationBound
public import Kinetic.PerturbedEntropy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def motionFactor (a B δ M : ℝ) : ℝ := (B * Real.exp 81 + B) * δ ^ (-a-2) * (5*M^2)

theorem binary_moment_bound {f : Density} (hf : Admissible f) {M : ℝ}
    (h : mass f + energy f ≤ M) : pairMoment (binaryDensity f) ≤ ENNReal.ofReal (5*M^2) := by
  have hx : 0 ≤ mass f := integral_nonneg hf.2.1
  have hy : 0 ≤ energy f := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf.2.1 v)
  apply (binary_moment hf).2.trans
  apply ENNReal.ofReal_le_ofReal
  have hm : mass f ≤ M := by linarith
  have he : energy f ≤ M := by linarith
  nlinarith only [pow_le_pow_left₀ hx hm 2, mul_le_mul hm he hy (hx.trans hm)]

theorem binary_motion_bound {δ a B ψ M : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ)
    {f : Density} (hf : Admissible f) (hM : mass f + energy f ≤ M)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k-R k‖ ≤ ψ*‖k‖) :
    rotD R w (binaryDensity (smooth δ f)) ≤ ENNReal.ofReal (motionFactor a B δ M * ψ^2) := by
  rw [binary_smoothing hd]
  have hB := zero_le_one.trans hw.one_le
  have hx := rotation_motion hw ha hu hd hd' hψ (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf.2.1) (binary_even f) hR
  refine hx.trans ((mul_le_mul_right (binary_moment_bound hf hM) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold motionFactor
  congr 1
  ring

theorem binary_action_bound {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {R : Vel ≃ₗᵢ[ℝ] Vel}
    {f : Density} {U : Pair → ℝ} (hf : Admissible f) (hU : Measurable U)
    (hfin : rotA R w (binaryDensity f) U < ⊤) :
    rotA R w (binaryDensity (smooth δ f)) (Function.uncurry (smoothFlux δ U)) ≤
      ENNReal.ofReal (actionConstant B) * rotA R w (binaryDensity f) U := by
  rw [binary_smoothing hd]
  exact rotation_action hw ha hu hd (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf.2.1) (binary_even f) hU hfin

theorem perturb_energy_bound {f m : Density} (hf : Admissible f) (hm : Admissible m)
    {η M : ℝ} (hη : η ≤ 1) (hM : mass f + energy f ≤ M) :
    mass (perturb η f m) + energy (perturb η f m) ≤ M + (mass m + energy m) := by
  have hx : 0 ≤ mass m := integral_nonneg hm.2.1
  have hy : 0 ≤ energy m := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hm.2.1 v)
  obtain ⟨e₁,e₂⟩ := perturb_measures hf hm η
  rw [e₁, e₂]
  linarith only [hM, mul_le_of_le_one_left hx hη, mul_le_of_le_one_left hy hη]

def perturbedPair (δ η : ℝ) (f m : Density) : Pair → ℝ :=
  binaryDensity (perturb η (smooth δ f) (smooth δ m))

theorem perturbed_pair_props {f m : Density} (hf : Admissible f) (hm : Admissible m)
    {δ η : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hη : 0 < η)
    (hp : ∀ v, 0 < smooth δ m v) :
    Measurable (perturbedPair δ η f m) ∧
    (∀ z, 0 < perturbedPair δ η f m z) ∧
    (∀ z, binaryDensity (smooth δ f) z ≤ perturbedPair δ η f m z) := by
  have hs := smooth_admissible hf hd hu
  have hδ := smooth_admissible hm hd hu
  have hl (v) : smooth δ f v < perturb η (smooth δ f) (smooth δ m) v :=
    lt_add_of_pos_right _ (mul_pos hη (hp v))
  have hq (v) := (hs.2.1 v).trans_lt (hl v)
  exact ⟨binary_measurable (perturb_admissible hs hδ hη.le).1,
    fun z => mul_pos (hq _) (hq _),
    fun z => mul_le_mul (hl _).le (hl _).le (hs.2.1 _) (hq _).le⟩

theorem perturbed_pair_tendsto {f m : Density} {δ : ℝ} {η : ℕ → ℝ}
    (h : Tendsto η atTop (𝓝 0)) (z : Pair) :
    Tendsto (fun n => perturbedPair δ (η n) f m z) atTop (𝓝 (binaryDensity (smooth δ f) z)) := by
  have hl (v) : Tendsto (fun n => perturb (η n) (smooth δ f) (smooth δ m) v) atTop
      (𝓝 (smooth δ f v)) := by
    simpa only [perturb, zero_mul, add_zero] using
      (h.mul_const (smooth δ m v)).const_add (smooth δ f v)
  exact (hl _).mul (hl _)

end Kinetic
end
