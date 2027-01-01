module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauEta
public import Kinetic.GradientTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def axisComponent (V : CurrentL) (i : Fin 3) (τ : ℝ) (z : Pair) := V τ z i

theorem measurable_axisComponent {V : CurrentL} (h : Measurable (Function.uncurry V)) (i : Fin 3) :
    Measurable (Function.uncurry (axisComponent V i)) := component_measurable h i

theorem time_perturb_measurable {f : Path} (hf : Measurable (Function.uncurry f))
    {m : Density} (hm : Measurable m) (η : ℝ) :
    Measurable (Function.uncurry (fun t => perturb η (f t) m)) :=
  hf.add ((hm.comp measurable_snd).const_mul η)

theorem time_scalar_measurable {F G U : ℝ → Pair → ℝ}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hu : Measurable (Function.uncurry U)) :
    Measurable (fun t => scalarIntegral (F t) (G t) (U t)) :=
  (hu.mul (hg.div hf)).stronglyMeasurable.integral_prod_right'.measurable

theorem time_eta_measurable {f : Path} (hf : Measurable (Function.uncurry f))
    {V : CurrentL} (hv : Measurable (Function.uncurry V)) {m : Density} (hm : Measurable m)
    (δ η : ℝ) (i : Fin 3) :
    Measurable (fun t => landauEta δ η i (f t) m (axisComponent V i t)) := by
  have h₁ := binary_family (time_perturb_measurable (f := fun t => smooth δ (f t))
    (smooth_joint hf δ) (smooth_measurable hm δ) η)
  have h₂ := measurable_angularSmooth (F := fun t => binaryDensity (perturb η (f t) m))
    (binary_family (time_perturb_measurable hf hm η)) δ i
  have h₃ := smooth_flux_family (measurable_axisComponent hv i) δ
  exact time_scalar_measurable (F := fun t => perturbedPair δ η (f t) m)
    (G := fun t => angularSmooth δ i (binaryDensity (perturb η (f t) m)))
    (U := fun t => Function.uncurry (smoothFlux δ (axisComponent V i t))) h₁ h₂ h₃

theorem time_fixed_measurable {f : Path} (hf : Measurable (Function.uncurry f))
    {V : CurrentL} (hv : Measurable (Function.uncurry V)) (δ : ℝ) (i : Fin 3) :
    Measurable (fun t => landauFixed δ i (f t) (axisComponent V i t)) :=
  time_scalar_measurable (F := fun t => binaryDensity (smooth δ (f t)))
    (G := fun t => angularSmooth δ i (binaryDensity (f t)))
    (U := fun t => Function.uncurry (smoothFlux δ (axisComponent V i t)))
    (binary_family (f := fun t => smooth δ (f t)) (smooth_joint hf δ))
    (measurable_angularSmooth (F := fun t => binaryDensity (f t)) (binary_family hf) δ i)
    (smooth_flux_family (measurable_axisComponent hv i) δ)

theorem scalar_time_limit {μ : Measure ℝ} {A D : ℝ → ℝ≥0∞}
    {J : ℕ → ℝ → ℝ} {j : ℝ → ℝ} {C : ℝ}
    (hA : Measurable A) (hD : Measurable D)
    (hc : (∫⁻ t, crossRoot (A t) (D t) ∂μ) < ⊤) (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (J n))
    (h : ∀ᵐ t ∂μ, (∀ n, |J n t|^2 ≤ C*(A t).toReal*(D t).toReal) ∧
      Tendsto (fun n => J n t) atTop (𝓝 (j t))) :
    Tendsto (fun n => ∫ t, J n t ∂μ) atTop (𝓝 (∫ t, j t ∂μ)) := by
  have hw : Measurable (fun t => crossRoot (A t) (D t)) := (hA.mul hD).pow_const _
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    ((integrable_toReal_of_lintegral_ne_top hw.aemeasurable hc.ne).const_mul (Real.sqrt C))
    ?_ (h.mono fun _ ht => ht.2)
  intro n
  exact h.mono fun _ ht => work_sqrt_control hC (ht.1 n)

end Kinetic
end
