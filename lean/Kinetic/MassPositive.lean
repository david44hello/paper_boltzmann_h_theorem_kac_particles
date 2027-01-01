module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.CoshFactor
public import Kinetic.GaussianBounds
public import Kinetic.SymmetryKernel
public import Kinetic.EvenRepresentation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem localMass_pos {F : Pair → ℝ} (hf : Integrable F)
    (hp : ∀ z, 0 ≤ F z) (hn : ¬ (F =ᵐ[volume] 0)) {δ : ℝ} (hd : 0 < δ) (c : Vel) :
    0 < localMass δ c F := by
  have hpos (z : Pair) : 0 < damping δ c z := by
    unfold damping radialFactor
    exact mul_pos (center_bound hd (c - z.1)).1 (Real.exp_pos _)
  have hnonneg : 0 ≤ᵐ[volume] (fun z : Pair => damping δ c z * F z) :=
    ae_of_all volume fun z => mul_nonneg (hpos z).le (hp z)
  have hi := damping_integrable hf hd c
  unfold localMass
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp h.symm
  apply hn
  filter_upwards [hz] with z hz
  change damping δ c z * F z = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (hpos z).ne'

theorem smoothPair_zero {F : Pair → ℝ} (hf : F =ᵐ[volume] 0) (δ : ℝ) (c k : Vel) :
    smoothPair δ F c k = 0 := by
  unfold smoothPair
  calc
    _ = ∫ _z : Pair, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hf] with z hz
      change F z = 0 at hz
      rw [hz, mul_zero]
    _ = 0 := by simp

end Kinetic
end
