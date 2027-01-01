module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CoshFactor
public import Kinetic.RotatedDifference

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem spread_scalar (t : ℝ) :
    Real.exp (-t^2/4) * t^2 * Real.exp (t/2) ≤
      (16 * Real.exp 1) * Real.exp (-t^2/16) := by
  have hx : t^2 ≤ 16 * Real.exp (t^2/16) := by
    linarith only [Real.add_one_le_exp (t^2/16)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, mul_comm _ (16:ℝ), mul_assoc 16, mul_assoc 16, ← Real.exp_add,
    ← Real.exp_add, mul_assoc 16, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith only [sq_nonneg (t-2)])) (by norm_num)

private theorem spread_radial {d : ℝ} (x : Vel) :
    radialFactor d x * (‖x‖/d)^2 * Real.exp (‖x‖/(2*d)) ≤
      (16 * Real.exp 1) * radialFactor (2*d) x := by
  have h := spread_scalar (‖x‖/d)
  unfold radialFactor
  rw [show -‖x‖^2/(4*d^2) = -(‖x‖/d)^2/4 by ring,
    show ‖x‖/(2*d) = ‖x‖/d/2 by ring,
    show -‖x‖^2/(4*(2*d)^2) = -(‖x‖/d)^2/16 by ring]
  exact h

private theorem even_difference {d ψ : ℝ} (hd : 0 < d) (hp : 0 ≤ ψ)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (x k : Vel) (hk : ‖k‖ ≤ d) (hR : ‖k-R k‖ ≤ ψ*‖k‖) :
    |gRel d (x-R k) + gRel d (x+R k) - (gRel d (x-k) + gRel d (x+k))| ≤
      (4*Real.pi*d^2)^(-3/2:ℝ) * (8*Real.exp 1)/d^2 * ψ * ‖k‖^2 *
        radialFactor (2*d) x := by
  have he (u : Vel) : gRel d (x-u)+gRel d (x+u) =
      2*(gRel d u * radialFactor d x) * Real.cosh (crossArg d u x) := by
    have e := gaussian_even hd u x
    have eq : gRel d (u-x) = gRel d (x-u) := by unfold gRel; rw [norm_sub_rev]
    rw [eq,add_comm u x] at e
    linarith only [e]
  have hr : gRel d (R k) = gRel d k := by simp [gRel]
  have h0 : 0 ≤ gRel d k := by unfold gRel; positivity
  have h₁ : 0 ≤ radialFactor d x := (Real.exp_pos _).le
  have hg : gRel d k ≤ (4*Real.pi*d^2)^(-3/2:ℝ) := by
    unfold gRel
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  rw [he,he,hr,← mul_sub,abs_mul,abs_of_nonneg (by positivity), abs_sub_comm]
  have h := rot_cosh_gain hd hp R k x hk hR
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  let M := (4*Real.pi*d^2)^(-3/2:ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  calc
    _ = (ψ*‖k‖^2/(2*d^2)) * (gRel d k *
        (radialFactor d x * (‖x‖/d)^2 * Real.exp (‖x‖/(2*d)))) := by ring
    _ ≤ (ψ*‖k‖^2/(2*d^2)) * (M * (16*Real.exp 1*radialFactor (2*d) x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hg (spread_radial x) (by positivity) hM) (by positivity)
    _ = _ := by unfold M; ring

theorem gaussian_even_wide {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Vel ≃ₗᵢ[ℝ] Vel) (ψ : ℝ), 0 ≤ ψ →
    ∀ (x k : Vel), ‖k‖ ≤ δ → ‖k-R k‖ ≤ ψ*‖k‖ →
      |gVel δ (x - (1/2:ℝ) • R k) + gVel δ (x + (1/2:ℝ) • R k) -
        (gVel δ (x - (1/2:ℝ) • k) + gVel δ (x + (1/2:ℝ) • k))| ≤
        C * ψ * ‖k‖^2 * gVel (2*δ) x := by
  let d := Real.sqrt (δ^2/2)
  have hd' : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have he : d^2 = δ^2/2 := Real.sq_sqrt (by positivity)
  have hg : gVel δ = gRel d := by
    funext x
    unfold gVel gRel
    rw [he]
    ring_nf
  let c := (4*Real.pi*d^2)^(-3/2:ℝ) * (8*Real.exp 1)/d^2
  let b := (2*Real.pi*(2*δ)^2)^(-3/2:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : 0 < b := by unfold b; positivity
  have hg' (x) : gVel (2*δ) x = b * radialFactor (2*d) x := by
    unfold gVel b radialFactor
    rw [show 4*(2*d)^2 = 2*(2*δ)^2 by nlinarith only [he]]
  refine ⟨c/(4*b), by positivity, ?_⟩
  intro R ψ hp x k hk hR
  have hw (u : Vel) : ‖(1/2:ℝ) • u‖ = (1/2:ℝ)*‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hv : ‖(1/2:ℝ) • k‖ ≤ d := by
    rw [hw]
    apply le_of_sq_le_sq _ hd'.le
    nlinarith only [he, pow_le_pow_left₀ (norm_nonneg _) hk 2, sq_nonneg δ]
  have hm : ‖(1/2:ℝ) • k - R ((1/2:ℝ) • k)‖ ≤ ψ * ‖(1/2:ℝ) • k‖ := by
    rw [map_smul, ← smul_sub, hw, hw]
    linarith only [hR]
  have h := even_difference hd' hp R x _ hv hm
  rw [map_smul,hw] at h
  rw [hg, hg']
  apply h.trans
  unfold c
  exact le_of_eq (by field_simp; ring)

end Kinetic
end
