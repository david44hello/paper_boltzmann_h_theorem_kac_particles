module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauMotion
public import Kinetic.RadialKernelDiff

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem angular_derivative {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F) (i : Fin 3)
    (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hr : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t)
    (hm : ∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖) (x : Pair) :
    HasDerivAt (fun t => pairSmoothed δ F (turn (R t) x)) (angularSmooth δ i F x) 0 :=
  angular_derivative_of_bounds hd (gRel_lipschitz δ hd) (gRel_along hd) hf i R hR hr hm x

/-- Proposition 4.2(b), by a limit of the finite rotation estimate. -/
theorem landau_motion {δ a : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hd' : δ ≤ 1) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (i : Fin 3) :
    scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (factorL a δ) * pairMoment F := by
  obtain ⟨R,hR,hr,hmv⟩ := tangent_rotations i
  exact motion_of_rotation_derivative ha hu hd hd' hf hm hp he R hR hmv
    (angular_derivative hd hf i R hR hr hmv)

end Kinetic
end
