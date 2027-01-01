module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Landau
public import Kinetic.PlanarSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

/-- Infinitesimal invariance of the log product. -/
def Parallel (G : Vel → Vel) : Prop :=
  ∀ x y : Vel, ∀ i : Fin 3, inner ℝ (G x - G y) (tangent i (x-y)) = 0

variable {G : Vel → Vel}

theorem Parallel.coord (h : Parallel G) (x y : Vel) (i j : Fin 3) :
    (G x i - G y i) * (x j - y j) = (G x j - G y j) * (x i - y i) := by
  have h0 := h x y 0
  have h1 := h x y 1
  have h2 := h x y 2
  simp [vel_inner,tangent] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp <;> linarith only [h0,h1,h2]

def axisPoint (j : Fin 3) : Vel := EuclideanSpace.single j (1:ℝ)

theorem Parallel.affine_coord (h : Parallel G) (x : Vel) {i j : Fin 3} (hij : i ≠ j) :
    G x i = G 0 i + (G (axisPoint j) j - G 0 j) * x i := by
  have h₁ := h.coord x 0 i j
  have h₂ := h.coord x (axisPoint j) i j
  have h₃ := h.coord (axisPoint j) 0 i j
  have hi : axisPoint j i = 0 := by simp [axisPoint,hij]
  have hj : axisPoint j j = 1 := by simp [axisPoint]
  simp only [hi,hj,PiLp.zero_apply,sub_zero,mul_one,mul_zero,sub_eq_zero] at h₁ h₂ h₃
  rw [h₃] at h₂
  linarith only [h₁,h₂]

theorem Parallel.affine (h : Parallel G) :
    ∃ a : ℝ, ∀ x : Vel, G x = G 0 + a • x := by
  refine ⟨G (axisPoint 0) 0 - G 0 0,?_⟩
  intro x
  ext i
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hi : i = 0
  · subst i
    have he := h.affine_coord (axisPoint 1) (by decide : (1:Fin 3) ≠ 0)
    have h1 : axisPoint 1 1 = 1 := by simp [axisPoint]
    rw [h1,mul_one] at he
    rw [h.affine_coord x (by decide : (0:Fin 3) ≠ 1),he,add_sub_cancel_left]
  · exact h.affine_coord x hi

end Rest

end Kinetic
end
