module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.TestRotLimit
public import Kinetic.TangentRotations
public import Kinetic.RadialKernelDiff

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff
theorem gaussian_kernel_test (δ : ℝ) (c k : Vel) :
    ContDiff ℝ ∞ (fun z : Pair => gCenter δ (c-z.1) * gRel δ (k-z.2)) := by
  have h₁ : ContDiff ℝ ∞ (fun z : Pair => ‖c-z.1‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_fst)
  have h₂ : ContDiff ℝ ∞ (fun z : Pair => ‖k-z.2‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd)
  exact (contDiff_const.mul ((h₁.neg.div_const _).exp)).mul
    (contDiff_const.mul ((h₂.neg.div_const _).exp))

theorem gaussian_adjoint_D (δ : ℝ) (hd : 0 < δ) (c k : Vel) (i : Fin 3) (z : Pair) :
    rotationD (fun x : Pair => gCenter δ (c-x.1) * gRel δ (k-x.2)) z i =
      -(gCenter δ (c-z.1) * (-(inner ℝ (k-z.2) (tangent i k)) / (2*δ^2) * gRel δ (k-z.2))) := by
  obtain ⟨R,hR,hr,_⟩ := tangent_rotations i
  have h := rotation_derivative ((gaussian_kernel_test δ c k).differentiable (by simp))
    i R hR hr z
  have hd₀ := ((gRel_along hd ((hr z.2 0).const_sub k)).const_mul (gCenter δ (c-z.1)))
  have he : inner ℝ (k-z.2) (tangent i z.2) = inner ℝ (k-z.2) (tangent i k) := by
    fin_cases i <;> simp [tangent, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply] <;> ring
  have hh := h.unique hd₀
  simp only [hR, inner_neg_right,he] at hh
  rw [hh]
  ring

end Kinetic
end
