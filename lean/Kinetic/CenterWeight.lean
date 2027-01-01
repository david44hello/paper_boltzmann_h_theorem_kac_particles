module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian
public import Kinetic.SphereNormalized

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem spherical_weight_bound {U p : Pair → ℝ} (hu : Measurable U)
    (hm : Measurable p) (hp : ∀ z, 0 ≤ p z)
    (hr : ∀ c k (σ : Direction), p (c, ‖k‖ • σ.val) = p (c,k))
    (avg : ∀ f : Vel → ℝ≥0∞, Measurable f →
      (∫⁻ v : Vel, ∫⁻ σ : Direction, f (‖v‖ • σ.val) ∂sphereLaw) = ∫⁻ v, f v) :
    (∫⁻ z, ENNReal.ofReal (p z * |radialMean U z|)) ≤
      ∫⁻ z, ENNReal.ofReal (p z * |U z|) := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let F : Pair → ℝ≥0∞ := fun z => ENNReal.ofReal (p z * |U z|)
  have hF : Measurable F := (hm.mul hu.abs).ennreal_ofReal
  let G : Pair → ℝ≥0∞ := fun z =>
    ∫⁻ σ : Direction, F (z.1, ‖z.2‖ • σ.val) ∂sphereLaw
  have hG : Measurable G := by
    have hc : Continuous (fun x : Pair × Direction =>
        (x.1.1, ‖x.1.2‖ • x.2.val)) := by
      fun_prop
    have h : Measurable (fun x : Pair × Direction =>
        F (x.1.1, ‖x.1.2‖ • x.2.val)) :=
      hF.comp hc.measurable
    unfold G
    first
    | exact h.lintegral_prod_right
    | apply Measurable.lintegral_prod_right
      exact h
  calc
    _ ≤ ∫⁻ z : Pair, G z := by
      apply lintegral_mono
      rintro ⟨c, k⟩
      let f : Direction → ℝ := fun σ => U (c, ‖k‖ • σ.val)
      have hf : Measurable f := by
        have hc : Continuous (fun σ : Direction => (c, ‖k‖ • σ.val)) := by
          fun_prop
        exact hu.comp hc.measurable
      have ha : Measurable (fun σ => ENNReal.ofReal |f σ|) :=
        hf.abs.ennreal_ofReal
      change ENNReal.ofReal (p (c,k) * |∫ σ, f σ ∂sphereLaw|) ≤
        ∫⁻ σ : Direction, F (c, ‖k‖ • σ.val) ∂sphereLaw
      rw [ENNReal.ofReal_mul (hp (c,k))]
      calc
        _ ≤ ENNReal.ofReal (p (c,k)) *
            (∫⁻ σ, ENNReal.ofReal |f σ| ∂sphereLaw) :=
          mul_le_mul_of_nonneg_left (sphere_integral_bound f) (by positivity)
        _ = _ := by
          rw [← lintegral_const_mul _ ha]
          apply lintegral_congr_ae
          filter_upwards with σ
          dsimp only [F, f]
          rw [hr c k σ, ENNReal.ofReal_mul (hp (c,k))]
    _ = ∫⁻ z : Pair, F z := by
      let μ : Measure Vel := volume
      change (∫⁻ z, G z ∂(μ.prod μ)) = ∫⁻ z, F z ∂(μ.prod μ)
      rw [lintegral_prod G hG.aemeasurable, lintegral_prod F hF.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards with c
      have hc : Continuous (fun v : Vel => (c, v)) := by
        fun_prop
      exact avg (fun v => F (c,v)) (hF.comp hc.measurable)

end Kinetic
end
