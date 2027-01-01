module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakClosed
public import Kinetic.PrePost
public import Kinetic.BinaryMoment
public import Kinetic.FoldCosts
public import Kinetic.SpinCosts
public import Kinetic.CoordinateVolume

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M : ℝ} {κ : ℕ → ℝ} {g : ℕ → Density} {h : Density}

/-- Products of weakly convergent controlled densities converge weakly. -/
theorem product_limit (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) {Φ : Pair → ℝ} (hm : Measurable Φ) {C : ℝ}
    (hb : ∀ z, |Φ z| ≤ C) :
    Tendsto (fun n => ∫ z : Pair, Φ z * (g n z.1 * g n z.2)) atTop
      (𝓝 (∫ z : Pair, Φ z * (h z.1 * h z.2))) := by
  let G (u : Density) (v : Vel) := ∫ w, Φ (v,w) * u w
  have hs (v : Vel) : Measurable (fun w => Φ (v,w)) := hm.comp measurable_prodMk_left
  have hGm {u : Density} (hu : Measurable u) : Measurable (G u) :=
    ((hm.mul (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hGb {u : Density} (hu : Tame M κ u) (v : Vel) : |G u v| ≤ C * M := by
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (bounded_int hu.adm.2.2.1 (hs v) fun w => hb _).abs
      (hu.adm.2.2.1.const_mul C) fun w => ?_).trans ?_
    · simp only [abs_mul,abs_of_nonneg (hu.adm.2.1 w)]
      exact mul_le_mul_of_nonneg_right (hb _) (hu.adm.2.1 w)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hu.mass_le hC
  have hf {u : Density} (hu : Tame M κ u) :
      (∫ z : Pair, Φ z * (u z.1 * u z.2)) = ∫ v, G u v * u v := by
    have hi : Integrable (fun z : Pair => Φ z * (u z.1 * u z.2)) :=
      (hu.adm.2.2.1.mul_prod hu.adm.2.2.1).bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ hb)
    rw [Measure.volume_eq_prod,integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [G]
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  simp_rw [hf (hg _),hf hh]
  have h₁ : Tendsto (fun n => ∫ v, (G (g n) v - G h v) * g n v) atTop (𝓝 0) := by
    refine tame_vanish hκ (C := C*M+C*M) (fun n => (hGm (hg n).adm.1).sub (hGm hh.adm.1))
      (fun n v => (abs_sub _ _).trans (add_le_add (hGb (hg n) v) (hGb hh v)))
      (ae_of_all _ fun v => ?_) hg
    have hl := (hw _ (hs v) ⟨C,fun w => hb _⟩).sub_const (G h v)
    rw [show (∫ w, Φ (v,w) * h w) - G h v = 0 from sub_self _] at hl
    exact hl
  have h₂ := hw _ (hGm hh.adm.1) ⟨C*M,hGb hh⟩
  have h₃ := h₁.add h₂
  rw [zero_add] at h₃
  refine h₃.congr fun n => ?_
  rw [← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    ring
  · exact bounded_int (hg n).adm.2.2.1 ((hGm (hg n).adm.1).sub (hGm hh.adm.1)) (C := C*M+C*M)
      fun v => (abs_sub _ _).trans (add_le_add (hGb (hg n) v) (hGb hh v))
  · exact bounded_int (hg n).adm.2.2.1 (hGm hh.adm.1) (hGb hh)

/-- The same in the variables of center and relative velocity. -/
theorem binary_limit (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) {Φ : Pair → ℝ} (hm : Measurable Φ) {C : ℝ}
    (hb : ∀ z, |Φ z| ≤ C) :
    Tendsto (fun n => ∫ z : Pair, Φ z * binaryDensity (g n) z) atTop
      (𝓝 (∫ z : Pair, Φ z * binaryDensity h z)) := by
  have he (u : Density) : (∫ z : Pair, Φ z * binaryDensity u z) =
      ∫ z : Pair, Φ (velocityEquiv.symm z) * (u z.1 * u z.2) := by
    rw [← coordinate_volume.integral_comp' (fun z : Pair => Φ (velocityEquiv.symm z) * (u z.1 * u z.2))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [MeasurableEquiv.symm_apply_apply]
    rfl
  simp_rw [he]
  exact product_limit hκ hg hh hw (hm.comp velocityEquiv.symm.measurable) (fun z => hb _)

theorem sphere_prob : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩

theorem incoming_int {u : Density} (hu : Admissible u) {Φ : Collision → ℝ} (hm : Measurable Φ)
    {C : ℝ} (hb : ∀ z, |Φ z| ≤ C) :
    Integrable (fun z => Φ z * incoming u z) collisionLaw := by
  let := sphere_prob
  exact ((binary_integrable hu.2.2.1).comp_fst sphereLaw).bdd_mul (c := C) hm.aestronglyMeasurable
    (ae_of_all _ hb)

theorem outgoing_eq (u : Density) (z : Collision) :
    outgoing u z = incoming u (reverseCollision z) := rfl

theorem outgoing_int {u : Density} (hu : Admissible u) {Φ : Collision → ℝ} (hm : Measurable Φ)
    {C : ℝ} (hb : ∀ z, |Φ z| ≤ C) :
    Integrable (fun z => Φ z * outgoing u z) collisionLaw := by
  let := sphere_prob
  have hi : Integrable (outgoing u) collisionLaw :=
    reverse_preserving.integrable_comp_of_integrable
      (g := incoming u) ((binary_integrable hu.2.2.1).comp_fst sphereLaw)
  exact hi.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ hb)

/-- Weak convergence of the products before a collision. -/
theorem incoming_limit (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) {Φ : Collision → ℝ} (hm : Measurable Φ) {C : ℝ}
    (hb : ∀ z, |Φ z| ≤ C) :
    Tendsto (fun n => ∫ z, Φ z * incoming (g n) z ∂collisionLaw) atTop
      (𝓝 (∫ z, Φ z * incoming h z ∂collisionLaw)) := by
  let := sphere_prob
  have he {u : Density} (hu : Admissible u) : (∫ z, Φ z * incoming u z ∂collisionLaw) =
      ∫ p : Pair, (∫ σ, Φ (p,σ) ∂sphereLaw) * binaryDensity u p := by
    rw [collisionLaw,integral_prod _ (incoming_int hu hm hb)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact integral_mul_const (binaryDensity u p) (fun σ => Φ (p,σ))
  simp_rw [he (hg _).adm,he hh.adm]
  refine binary_limit hκ hg hh hw (C := C)
    (hm.stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable fun p => ?_
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun σ => |Φ (p,σ)|) sphereLaw :=
    (integrable_const C).mono' (hm.comp measurable_prodMk_left).abs.aestronglyMeasurable
      (ae_of_all _ fun σ => by rw [Real.norm_eq_abs,abs_abs]; exact hb _)
  refine (integral_mono hi (integrable_const C) fun σ => hb _).trans (le_of_eq ?_)
  simp

/-- Weak convergence of the products after a collision. -/
theorem outgoing_limit (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) {Φ : Collision → ℝ} (hm : Measurable Φ) {C : ℝ}
    (hb : ∀ z, |Φ z| ≤ C) :
    Tendsto (fun n => ∫ z, Φ z * outgoing (g n) z ∂collisionLaw) atTop
      (𝓝 (∫ z, Φ z * outgoing h z ∂collisionLaw)) := by
  have hr (u : Density) (z : Collision) : outgoing u (reverseCollision z) = incoming u z := by
    simp only [outgoing,reverseCollision,norm_direction_scaled,restore_direction,incoming]
  have he {u : Density} (hu : Admissible u) : (∫ z, Φ z * outgoing u z ∂collisionLaw) =
      ∫ z, Φ (reverseCollision z) * incoming u z ∂collisionLaw := by
    have := integral_map (μ := collisionLaw) reverseCollision_measurable.aemeasurable
      (f := fun z => Φ z * outgoing u z)
      (hm.mul (outgoing_meas hu.1)).aestronglyMeasurable
    rw [reverse_preserving.map_eq] at this
    simpa only [hr] using this
  simp_rw [he (hg _).adm,he hh.adm]
  exact incoming_limit hκ hg hh hw (hm.comp reverseCollision_measurable) fun z => hb _

end Weak

end Kinetic
end
