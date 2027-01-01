module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SpinSystem
public import Kinetic.AngularNull
public import Kinetic.Sharp
public import Kinetic.FoldHeat
public import Kinetic.FoldQuadratic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem slice_measurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : α → β → γ} (hg : Measurable (Function.uncurry g)) (x : α) :
    Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)

theorem incoming_meas {f : Density} (h : Measurable f) : Measurable (incoming f) := by
  unfold Density at f
  unfold incoming pairValue
  fun_prop

theorem outgoing_meas {f : Density} (h : Measurable f) : Measurable (outgoing f) := by
  unfold Density at f
  unfold outgoing pairValue
  fun_prop

namespace AngleFactor
variable {b : ℝ → ℝ} (A : AngleFactor b) {μ : Measure ℝ} [SFinite μ]
  (hm : AngularMixture A.base μ) (a : ℝ) {V : Flux} (hv : Measurable (Function.uncurry V))
  {f : Path} {τ : ℝ}

def liftedCost (f : Path) (V : Flux) (τ : ℝ) (z : Collision) :=
  quadratic (V τ z / A.density z)
    (A.adjusted a z * logMean (incoming (f τ) z) (outgoing (f τ) z))

def liftedHeat (f : Path) (τ : ℝ) (z : Collision) :=
  diss (A.adjusted a z) (incoming (f τ) z) (outgoing (f τ) z)

theorem lift_cost_le {z : Collision} (hz : goodAngle (impact z)) (f : Path) (V : Flux) (τ : ℝ) :
    ENNReal.ofReal (A.density z) * A.liftedCost a f V τ z ≤
      cost (power (-a) b) f V τ z := by
  rcases (A.density_nonneg z).eq_or_lt with he | he
  · rw [← he,ENNReal.ofReal_zero,zero_mul]
    exact bot_le
  · rw [liftedCost,quadratic_scaled he,← mul_assoc,A.product a hz.1]
    exact le_rfl

theorem lift_heat_eq {z : Collision} (hz : goodAngle (impact z)) (f : Path) (τ : ℝ) :
    ENNReal.ofReal (A.density z) * A.liftedHeat a f τ z = heat (power (-a) b) f τ z := by
  rw [liftedHeat,diss_scaled (A.density_nonneg z),A.product a hz.1]
  rfl

theorem action_le (hf : Measurable (f τ)) :
    (∫⁻ r, (A.system hm a hv).A f (τ,r) ∂spinLaw μ) ≤
      ∫⁻ z, cost (power (-a) b) f V τ z ∂collisionLaw := by
  let g := A.liftedCost a f V τ
  have hg : Measurable g :=
    measurable_action_density ((slice_measurable hv τ).div A.density_meas)
      (measurable_mobility (A.adjusted_meas a) (incoming_meas hf) (outgoing_meas hf))
  have he (r : Spin) : (A.system hm a hv).A f (τ,r) =
      ∫⁻ z : Pair, g (spinCollision (r,z)) := by
    apply lintegral_congr
    intro z
    unfold g liftedCost
    rw [spin_outgoing]
    rfl
  simp_rw [he]
  rw [← lintegral_prod (fun p => g (spinCollision p)) (hg.comp spinCollision_meas).aemeasurable,
    hm.integrate hg]
  exact lintegral_mono_ae (impact_regular.mono fun _ hz => A.lift_cost_le a hz f V τ)

theorem heat_eq (hf : Measurable (f τ)) :
    (∫⁻ r, (A.system hm a hv).D f (τ,r) ∂spinLaw μ) =
      ∫⁻ z, heat (power (-a) b) f τ z ∂collisionLaw := by
  let g := A.liftedHeat a f τ
  have hg : Measurable g :=
    measurable_diss (A.adjusted_meas a) (incoming_meas hf) (outgoing_meas hf)
  have he (r : Spin) : (A.system hm a hv).D f (τ,r) =
      ∫⁻ z : Pair, g (spinCollision (r,z)) := by
    apply lintegral_congr
    intro z
    unfold g liftedHeat
    rw [spin_outgoing]
    rfl
  simp_rw [he]
  rw [← lintegral_prod (fun p => g (spinCollision p)) (hg.comp spinCollision_meas).aemeasurable,
    hm.integrate hg]
  exact lintegral_congr_ae (impact_regular.mono fun _ hz => A.lift_heat_eq a hz f τ)

end AngleFactor

end Kinetic
end
