module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.VelocityCoordinates
public import Kinetic.GaussianFactor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem coordinate_volume :
    MeasurePreserving velocityEquiv (volume : Measure Pair) (volume : Measure Pair) := by
  let μ : Measure Vel := volume
  let g : Vel → Vel → Vel := fun k c => c + (1/2 : ℝ) • k
  let h : Vel → Vel → Vel := fun v k => v-k
  have hg : Measurable (Function.uncurry g) := by unfold Function.uncurry g; fun_prop
  have hh : Measurable (Function.uncurry h) := by unfold Function.uncurry h; fun_prop
  have hs : MeasurePreserving (Prod.swap : Pair → Pair) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hid : MeasurePreserving id μ μ := ⟨measurable_id, by simp⟩
  have h₁ := hid.skew_product (μc := μ) (μd := μ) hg
    (ae_of_all μ fun k => (measurePreserving_add_right μ ((1/2:ℝ) • k)).map_eq)
  have h₂ := hid.skew_product (μc := μ) (μd := μ) hh
    (ae_of_all μ fun v => (μ.measurePreserving_sub_left v).map_eq)
  have eq : (velocityEquiv : Pair → Pair) =
      (fun z : Pair => (id z.1, h z.1 z.2)) ∘ Prod.swap ∘
      (fun z : Pair => (id z.1, g z.1 z.2)) ∘ Prod.swap := by
    funext z
    change velocities z = (z.1 + (1/2:ℝ) • z.2, z.1 + (1/2:ℝ) • z.2 - z.2)
    apply Prod.ext <;> simp only [velocities] <;> module
  rw [eq]
  exact h₂.comp (hs.comp (h₁.comp hs))

theorem binary_convolution {δ : ℝ} (hd : 0 < δ) (f : Density) (c k : Vel) :
    pairValue (smooth δ f) c k = smoothPair δ (binaryDensity f) c k := by
  let p (x y : Vel) := gVel δ (x-y) * f y
  let v := c + (1/2:ℝ) • k
  let w := c - (1/2:ℝ) • k
  change (∫ y, p v y) * (∫ y, p w y) = _
  rw [← integral_prod_mul]
  have e := coordinate_volume.integral_comp' (fun z : Pair => p v z.1 * p w z.2)
  refine e.symm.trans (integral_congr_ae ?_)
  filter_upwards with z
  change p v (z.1 + (1/2:ℝ) • z.2) * p w (z.1 - (1/2:ℝ) • z.2) = _
  have h₁ : v - (z.1 + (1/2:ℝ) • z.2) = c-z.1 + (1/2:ℝ) • (k-z.2) := by
    unfold v
    module
  have h₂ : w - (z.1 - (1/2:ℝ) • z.2) = c-z.1 - (1/2:ℝ) • (k-z.2) := by
    unfold w
    module
  simp only [p, h₁, h₂, binaryDensity, pairValue]
  rw [mul_mul_mul_comm, gaussian_factor hd]

end Kinetic
end
