module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def basicSpin (q : ℝ) (v : Vel) : Vel :=
  !₂[(1-2*q)*v 0 - 2*Real.sqrt (q*(1-q))*v 1,
     2*Real.sqrt (q*(1-q))*v 0 + (1-2*q)*v 1, v 2]

theorem vel_inner (x y : Vel) :
    inner ℝ x y = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three,Real.inner_apply]

theorem vel_sq (x : Vel) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq, vel_inner]
  ring

theorem basicSpin_norm {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (x : Vel) :
    ‖basicSpin q x‖ = ‖x‖ := by
  have he : ‖basicSpin q x‖^2 = ‖x‖^2 := by
    rw [vel_sq, vel_sq]
    change ((1-2*q)*x 0 - 2*Real.sqrt (q*(1-q))*x 1)^2 +
      (2*Real.sqrt (q*(1-q))*x 0 + (1-2*q)*x 1)^2 + x 2^2 = _
    linear_combination 4*(x 0^2 + x 1^2)*Real.sq_sqrt (mul_nonneg h.1 (sub_nonneg.mpr h.2))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem basicSpin_inner (q : ℝ) (x : Vel) :
    inner ℝ x (basicSpin q x) = ‖x‖^2 - 2*q*(‖x‖^2 - x 2^2) := by
  rw [vel_inner,vel_sq]
  change x 0 * ((1-2*q)*x 0 - 2*Real.sqrt (q*(1-q))*x 1) +
    x 1 * (2*Real.sqrt (q*(1-q))*x 0 + (1-2*q)*x 1) + x 2*x 2 = _
  ring

def turnPlane (q : ℝ) (h : q ∈ Icc (0:ℝ) 1) : Vel →ₗᵢ[ℝ] Vel where
  toFun := basicSpin q
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [basicSpin] <;> ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [basicSpin] <;> ring
  norm_map' := basicSpin_norm h

def spinPlane (q : ℝ) : Vel ≃ₗᵢ[ℝ] Vel :=
  if h : q ∈ Icc (0:ℝ) 1 then (turnPlane q h).toLinearIsometryEquiv rfl
  else LinearIsometryEquiv.refl ℝ Vel

theorem spinPlane_eq {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (x : Vel) :
    spinPlane q x = basicSpin q x := by rw [spinPlane,dite_eq_left h]; rfl

theorem spinPlane_meas : Measurable (fun p : ℝ × Vel => spinPlane p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × Vel => basicSpin p.1 p.2) := by
    unfold basicSpin
    apply Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have he : (fun p : ℝ × Vel => spinPlane p.1 p.2) =
      (fun p => if p.1 ∈ Icc (0:ℝ) 1 then basicSpin p.1 p.2 else p.2) := by
    funext p
    by_cases h : p.1 ∈ Icc (0:ℝ) 1
    · rw [spinPlane_eq h,ite_eq_left h]
    · rw [spinPlane,dite_eq_right h,ite_eq_right h]; rfl
  rw [he]
  exact Measurable.ite (measurable_fst measurableSet_Icc) hc.measurable measurable_snd

theorem spinPlane_bound {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (v : Vel) :
    ‖v - spinPlane q v‖ ≤ 2*Real.sqrt q * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, (spinPlane q).norm_map,spinPlane_eq h,basicSpin_inner,
    mul_pow, mul_pow, Real.sq_sqrt h.1]
  linarith only [mul_nonneg h.1 (sq_nonneg (v 2))]

theorem spinPlane_drop {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (v : Vel) (hv : ‖v‖ = 1) :
    (1-inner ℝ v (spinPlane q v))/2 = q*(1-(v 2)^2) := by
  rw [spinPlane_eq h,basicSpin_inner,hv]
  ring

end Kinetic
end
