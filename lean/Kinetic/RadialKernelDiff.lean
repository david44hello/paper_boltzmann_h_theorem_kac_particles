module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.WideShift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gRel_lipschitz (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vel, |gRel δ x - gRel δ y| ≤ C * ‖x-y‖ := by
  let r := Real.sqrt (2*δ^2)
  have hr : 0 < r := by unfold r; positivity
  have he (v : Vel) : gRel δ v = gVel r v := by
    have he₁ : r^2 = 2*δ^2 := Real.sq_sqrt (by positivity)
    rw [gVel,gRel,he₁,show 2*Real.pi*(2*δ^2) = 4*Real.pi*δ^2 by ring,
      show 2*(2*δ^2) = 4*δ^2 by ring]
  obtain ⟨C,hC,h⟩ := gaussian_shift_wide hr
  let M := (2 * Real.pi * (2*r)^2)^(-3/2:ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hu (v : Vel) : gVel (2*r) v ≤ M := by
    exact mul_le_of_le_one_right hm (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  refine ⟨C*(M+M), by positivity, ?_⟩
  intro x y
  rw [he,he]
  exact (h x y).trans ((mul_le_mul_of_nonneg_left (add_le_add (hu x) (hu y))
    (by positivity : 0 ≤ C*‖x-y‖)).trans_eq (by ring))

theorem gRel_along {δ : ℝ} (hd : 0 < δ) {q : ℝ → Vel} {v : Vel} (h : HasDerivAt q v 0) :
    HasDerivAt (fun t => gRel δ (q t)) (-(inner ℝ (q 0) v) / (2*δ^2) * gRel δ (q 0)) 0 := by
  have h₀ := ((h.norm_sq.neg.div_const (4*δ^2)).exp).const_mul
    ((4 * Real.pi * δ^2)^(-3/2:ℝ))
  refine h₀.congr_deriv ?_
  dsimp only [gRel, Pi.neg_apply]
  field_simp
  ring

end Kinetic
end
