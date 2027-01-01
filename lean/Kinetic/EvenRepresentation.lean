module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GaussianBounds
public import Kinetic.SymmetryKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem cosh_representation {F : Pair → ℝ} (hf : Integrable F) (he : evenPair F)
    {δ : ℝ} (hd : 0 < δ) (c k : Vel) :
    Integrable (fun z => damping δ c z * Real.cosh (crossArg δ k z.2) * F z) ∧
    smoothPair δ F c k = gRel δ k *
      ∫ z, damping δ c z * Real.cosh (crossArg δ k z.2) * F z := by
  let a := fun z : Pair => gCenter δ (c-z.1) * gRel δ (k-z.2) * F z
  let b := fun z : Pair => gCenter δ (c-z.1) * gRel δ (k+z.2) * F z
  let u := fun z : Pair => damping δ c z * Real.cosh (crossArg δ k z.2) * F z
  have ha : Integrable a := pair_integrable hf hd c k false
  have hb : Integrable b := pair_integrable hf hd c k true
  have hab : (∫ z, b z) = ∫ z, a z := by
    rw [← pair_reflection a]
    apply integral_congr_ae
    filter_upwards with z
    simp only [a, b, he z.1 z.2, sub_neg_eq_add, Prod.mk.eta]
  have eq (z : Pair) : (a z + b z) / 2 = gRel δ k * u z := by
    have h := gaussian_even hd k z.2
    dsimp only [a, b, u, damping]
    linear_combination gCenter δ (c-z.1) * F z * h
  have pos := (rel_bound hd k).1.ne'
  constructor
  · refine (((ha.add hb).div_const 2).const_mul (gRel δ k)⁻¹).congr ?_
    filter_upwards with z
    change (gRel δ k)⁻¹ * ((a z + b z) / 2) = u z
    rw [eq, inv_mul_cancel_left₀ pos]
  · change (∫ z, a z) = gRel δ k * ∫ z, u z
    rw [← integral_const_mul]
    simp_rw [← eq, integral_div, integral_add ha hb, hab]
    ring

theorem smoothPair_lower {F : Pair → ℝ} (hf : Integrable F)
    (he : evenPair F) (hp : ∀ z, 0 ≤ F z) {δ : ℝ} (hd : 0 < δ) (c k : Vel) :
    gRel δ k * localMass δ c F ≤ smoothPair δ F c k := by
  obtain ⟨hi, eq⟩ := cosh_representation hf he hd c k
  rw [eq]
  refine mul_le_mul_of_nonneg_left (integral_mono (damping_integrable hf hd c) hi ?_)
    (rel_bound hd k).1.le
  intro z
  have hpos : 0 ≤ damping δ c z :=
    mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hpos (Real.one_le_cosh _)) (hp z)

end Kinetic
end
