module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff
theorem rotation_derivative {F : Pair → ℝ} (h : Differentiable ℝ F) (i : Fin 3)
    (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hd : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t) (z : Pair) :
    HasDerivAt (fun t : ℝ => F (z.1,R t z.2)) (rotationD F z i) 0 := by
  have he : HasDerivAt (fun u => (z.1,R u z.2)) ((0 : Vel),tangent i (R 0 z.2)) 0 :=
    (hasDerivAt_const 0 z.1).prodMk (hd z.2 0)
  have hh := (h (z.1,R 0 z.2)).hasFDerivAt.comp_hasDerivAt 0 he
  rw [hR] at hh
  exact hh

theorem rotation_test_derivative {φ : Density} (h : ContDiff ℝ ∞ φ) (i : Fin 3)
    (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hd : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t) (z : Pair) :
    Tendsto (fun t : ℝ => (pairTest φ z.1 (R t z.2) - pairTest φ z.1 z.2) / t)
      (𝓝[>] 0) (𝓝 (testL φ z i)) := by
  have hp : ContDiff ℝ ∞ (fun z : Pair => z.1 + (1 / 2 : ℝ) • z.2) := by fun_prop
  have hm : ContDiff ℝ ∞ (fun z : Pair => z.1 - (1 / 2 : ℝ) • z.2) := by fun_prop
  have hpair : ContDiff ℝ ∞ (Function.uncurry (pairTest φ)) :=
    (h.comp hp).add (h.comp hm)
  have hh := (rotation_derivative (hpair.differentiable (by simp)) i R hR hd z).tendsto_slope_zero_right
  simpa only [zero_add, hR, Function.uncurry, testL, smul_eq_mul, ← div_eq_inv_mul] using hh

end Kinetic
end
