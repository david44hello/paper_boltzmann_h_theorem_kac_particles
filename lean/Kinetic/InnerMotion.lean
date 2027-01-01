module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationDissipation
public import Kinetic.CoshSquareB

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def motionCost (δ ψ : ℝ) (c k : Vel) (F : Pair → ℝ) (z : Pair) : ℝ :=
  gCenter δ (c-z.1) * ψ^2 * (‖k‖/δ)^4 * momentWeight (‖z.2‖/δ) * F z

theorem motionCost_nonneg {δ ψ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hp : ∀ z, 0 ≤ F z)
    (c k : Vel) (z : Pair) : 0 ≤ motionCost δ ψ c k F z := by
  refine mul_nonneg ?_ (hp z)
  have hc := (center_bound hd (c-z.1)).1
  unfold momentWeight
  positivity

theorem inner_motion {δ ψ : ℝ} (hd : 0 < δ) (hψ : 0 ≤ ψ)
    {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : ‖k‖ ≤ δ) (hR : ‖k-R k‖ ≤ ψ*‖k‖)
    {b : ℝ} (hb : 0 < b) :
    diss b (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z, ENNReal.ofReal ((b * gRel δ k) * motionCost δ ψ c k F z) := by
  have hx := positive_smoothing hf hp he hn hd c k
  have hy := positive_smoothing hf hp he hn hd c (R k)
  rw [positive_diss_eq hx hy]
  have hd0 := ae_of_all (volume : Measure Pair) (motionCost_nonneg (ψ := ψ) hd hp c k)
  refine bound_of_finite_cost (mul_pos hb (rel_bound hd k).1) ?_ hd0 ?_
  · unfold motionCost gCenter momentWeight
    fun_prop
  intro hi
  rw [mul_assoc b]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have hq : gRel δ (R k) = gRel δ k := by simp [gRel]
  obtain ⟨hi₁, he₁⟩ := cosh_representation hf he hd c k
  obtain ⟨hi₂, he₂⟩ := cosh_representation hf he hd c (R k)
  have hl := smoothPair_lower hf he hp hd c (R k)
  rw [hq] at he₂ hl
  have hu := hi₁.sub hi₂
  refine gaussian_cancel_integral (rel_bound hd k).1 (damping_integrable hf hd c) hi
    ?_ hd0 (localMass_pos hf hp hn hd c) hu.aestronglyMeasurable ?_ ?_
    (smoothPair_lower hf he hp hd c k) hl
  · filter_upwards with z
    exact mul_nonneg (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le) (hp z)
  · filter_upwards with z
    simp only [Pi.sub_apply, ← sub_mul, ← mul_sub]
    exact rot_gain_square hd hψ R k z.2 hk hR (gCenter δ (c-z.1)) (F z)
  · rw [he₁, he₂, ← mul_sub, ← integral_sub hi₁ hi₂]
    rfl

end Kinetic
end
