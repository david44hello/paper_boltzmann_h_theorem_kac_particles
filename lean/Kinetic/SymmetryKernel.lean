module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem rotate_integral (R : Vel ≃ₗᵢ[ℝ] Vel) (f : Pair → ℝ) :
    (∫ z : Pair, f (turn R z)) = ∫ z : Pair, f z := by
  let e : Pair ≃ᵐ Pair :=
    (MeasurableEquiv.refl Vel).prodCongr R.toHomeomorph.toMeasurableEquiv
  have hid : MeasurePreserving (id : Vel → Vel) volume volume :=
    ⟨measurable_id, by simp⟩
  have hR : MeasurePreserving R (volume : Measure Vel) (volume : Measure Vel) :=
    R.measurePreserving
  have he : MeasurePreserving e (volume : Measure Pair) (volume : Measure Pair) :=
    hid.prod hR
  exact he.integral_comp' f

theorem pair_reflection (f : Pair → ℝ) :
    (∫ z : Pair, f (z.1,-z.2)) = ∫ z : Pair, f z := by
  let R : Vel ≃ₗᵢ[ℝ] Vel :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := by
        intro x y
        change -(x + y) = -x + -y
        abel
      map_smul' := by
        intro r x
        change -(r • x) = r • (-x)
        exact (smul_neg r x).symm
      norm_map' := fun x => norm_neg x }
  exact rotate_integral R f

end Kinetic
end
