module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauCutTest
public import Kinetic.KernelAdjointD

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem angularSmooth_even {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (he : evenPair F) (i : Fin 3) : evenPair (angularSmooth δ i F) := by
  have even : evenPair (pairSmoothed δ F) := by
    intro c k
    change smoothPair δ F c (-k) = smoothPair δ F c k
    rw [(cosh_representation hf he hd c (-k)).2,(cosh_representation hf he hd c k).2]
    simp only [gRel,norm_neg,crossArg,inner_neg_left,neg_div,Real.cosh_neg]
  obtain ⟨R,hR,hr,hm⟩ := tangent_rotations i
  intro c k
  have h := angular_derivative hd hf i R hR hr hm (c,-k)
  have e : (fun t => pairSmoothed δ F (turn (R t) (c,-k))) =
      (fun t => pairSmoothed δ F (turn (R t) (c,k))) := by
    funext t
    rw [turn,map_neg,even]
    rfl
  rw [e] at h
  exact h.unique (angular_derivative hd hf i R hR hr hm (c,k))

theorem angularSmooth_axis {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (i : Fin 3) (c : Vel) : angularSmooth δ i F (c,0) = 0 := by
  obtain ⟨R,hR,hr,hm⟩ := tangent_rotations i
  have h := angular_derivative hd hf i R hR hr hm (c,0)
  simp only [turn,map_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem angularSmooth_weak {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    {f : Density} {G : VectorField} (hf : Admissible f) (hg : Measurable G)
    (hw : AngularGradient f G) (i : Fin 3)
    (hfin : scalarAction (-a) (binaryDensity f) (fun z => G z i) < ⊤) (c k : Vel) :
    angularSmooth δ i (binaryDensity f) (c,k) = ∫ z, smoothWeight δ c k z * G z i := by
  have hi := gaussian_gradient_integrable hd ha hu (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf.2.1) (component_measurable hg i) hfin c k
  have hh (z) : rotationD (smoothWeight δ c k) z i = -kernelDerivative δ i (c,k) z :=
    gaussian_adjoint_D δ hd c k i z
  have hj : Integrable (fun z => rotationD (smoothWeight δ c k) z i * binaryDensity f z) := by
    simp only [hh,neg_mul]
    exact (derivative_kernel_integrable hd (binary_integrable hf.2.2.1) i (c,k)).neg
  have he := extended_angular_test hw (φ := smoothWeight δ c k) (gaussian_kernel_test δ c k) i hi hj
  simp only [hh,neg_mul,integral_neg,neg_neg] at he
  exact he.symm

theorem angular_representation_of_even {δ : ℝ} (hd : 0 < δ) {G D : Pair → ℝ}
    (hi : ∀ c k, Integrable (fun z => smoothWeight δ c k z * G z))
    (he : ∀ c k, D (c,k) = ∫ z, smoothWeight δ c k z * G z)
    (hev : evenPair D) (h₀ : ∀ c, D (c,0) = 0) :
    angularRepresentation δ G D := by
  refine ⟨he,?_⟩
  intro c k
  let r := gRel δ k / gRel δ 0
  have eq (z : Pair) : gRel δ k * damping δ c z = r * smoothWeight δ c 0 z := by
    have h₁ : gRel δ (0-z.2) = gRel δ 0 * radialFactor δ z.2 := by
      simp [gRel,radialFactor]
    rw [smoothWeight,h₁,damping]
    unfold r
    have h₀ := (rel_bound hd 0).1.ne'
    field_simp
  have hr (z : Pair) : residualWeight δ c k z * G z =
      (smoothWeight δ c k z * G z + smoothWeight δ c (-k) z * G z)/2 -
      r * (smoothWeight δ c 0 z * G z) := by
    rw [residualWeight,reflectedWeight,eq]
    ring
  simp_rw [hr]
  have hadd : Integrable (fun z => smoothWeight δ c k z * G z + smoothWeight δ c (-k) z * G z) :=
    (hi c k).add (hi c (-k))
  rw [integral_sub (hadd.div_const 2) ((hi c 0).const_mul r),
    integral_div,integral_add (hi c k) (hi c (-k)),integral_const_mul,
    ← he, ← he, ← he,hev c k,h₀ c]
  ring

theorem angular_representation {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    {f : Density} {G : VectorField} (hf : Admissible f) (hg : Measurable G)
    (hw : AngularGradient f G) (i : Fin 3)
    (hfin : scalarAction (-a) (binaryDensity f) (fun z => G z i) < ⊤) :
    angularRepresentation δ (fun z => G z i) (angularSmooth δ i (binaryDensity f)) := by
  have hi := gaussian_gradient_integrable hd ha hu (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf.2.1) (component_measurable hg i) hfin
  have he := angularSmooth_weak hd ha hu hf hg hw i hfin
  exact angular_representation_of_even hd hi he
    (angularSmooth_even hd (binary_integrable hf.2.2.1) (binary_even f) i)
    (angularSmooth_axis hd (binary_integrable hf.2.2.1) i)

/-- Proposition 4.2(a) for the weak angular derivative, in the finite case. -/
theorem landau_preservation {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    {f : Density} {G : VectorField} (hf : Admissible f) (hg : Measurable G)
    (hw : AngularGradient f G) (i : Fin 3)
    (hfin : scalarAction (-a) (binaryDensity f) (fun z => G z i) < ⊤) :
    scalarAction (-a) (pairSmoothed δ (binaryDensity f)) (angularSmooth δ i (binaryDensity f)) ≤
      ENNReal.ofReal (preservationConstant 1) *
      scalarAction (-a) (binaryDensity f) (fun z => G z i) := by
  by_cases hz : binaryDensity f =ᵐ[volume] 0
  · have h₀ (x) : angularSmooth δ i (binaryDensity f) x = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with z he
      simp [he]
    simp only [scalarAction_formula,h₀,quadratic,ite_true,mul_zero,lintegral_zero]
    exact zero_le
  exact preserve_from_representation ha hu hd (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf.2.1) (binary_even f) hz
    (component_measurable hg i) hfin (angular_representation hd ha hu hf hg hw i hfin)

end Kinetic
end
