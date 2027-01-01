module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauCommutation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

/-- Scalar distributional derivative along rotations about an arbitrary unit axis.
The finite sum is the contraction with the coordinate rotation vector fields. -/
def WeakAxis (F G : Pair → ℝ) (e : Vel) :=
  ∀ φ : Pair → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ offAxis →
    (∫ z, φ z * G z) = ∑ i : Fin 3, e i * ∫ z, (-rotationD φ z i) * F z

def smoothAxis (δ : ℝ) (e : Vel) (F : Pair → ℝ) (x : Pair) :=
  ∑ i : Fin 3, e i * angularSmooth δ i F x

theorem smooth_axis_weak {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    {F G : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hg : Measurable G) {e : Vel} (hw : WeakAxis F G e)
    (hfin : scalarAction (-a) F G < ⊤) (c k : Vel) :
    smoothAxis δ e F (c,k) = ∫ z, smoothWeight δ c k z * G z := by
  obtain ⟨χ,hχ,hc,hs,hb,hl,h₀⟩ := radial_test_cut
  let φ := smoothWeight δ c k
  have hφ : ContDiff ℝ ∞ φ := gaussian_kernel_test δ c k
  have hi := gaussian_gradient_integrable hd ha hu hf hm hp hg hfin c k
  have he (n : ℕ) : (∫ z, χ n z * (φ z * G z)) =
      ∑ i : Fin 3, e i * ∫ z, χ n z * (kernelDerivative δ i (c,k) z * F z) := by
    have hts : tsupport (fun z => χ n z * φ z) ⊆ offAxis :=
      (tsupport_mul_subset_left (f := χ n) (g := φ)).trans (hs n)
    have hh := hw (fun z => χ n z * φ z) ((hχ n).mul hφ) ((hc n).mul_right (f' := φ)) hts
    have heq (i : Fin 3) (z : Pair) : rotationD φ z i = -kernelDerivative δ i (c,k) z :=
      gaussian_adjoint_D δ hd c k i z
    simpa only [angular_cut_product hφ (hχ n) (h₀ n),heq,mul_neg,neg_neg,mul_assoc] using hh
  have ht : Tendsto (fun n => ∑ i : Fin 3, e i * ∫ z, χ n z *
      (kernelDerivative δ i (c,k) z * F z)) atTop (𝓝 (smoothAxis δ e F (c,k))) :=
    tendsto_finsetSum _ fun i _ => (integral_radial_limit
      (derivative_kernel_integrable hd hf i (c,k)) hχ hb hl).const_mul _
  exact tendsto_nhds_unique ht ((integral_radial_limit hi hχ hb hl).congr' (Eventually.of_forall he))

/-- The first estimate of Proposition 4.2 for general even pair densities. -/
theorem axis_preservation {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) (hu : a ≤ 4)
    {F G : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hg : Measurable G) {e : Vel} (hw : WeakAxis F G e) :
    scalarAction (-a) (pairSmoothed δ F) (smoothAxis δ e F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G := by
  by_cases hz : F =ᵐ[volume] 0
  · have h₀ (x) (i) : angularSmooth δ i F x = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with z het
      simp [het]
    have h₁ (x) : smoothAxis δ e F x = 0 := by simp [smoothAxis,h₀]
    rw [scalarAction_formula]
    simp only [h₁,quadratic,ite_true,mul_zero,lintegral_zero]
    exact zero_le
  by_cases ht : scalarAction (-a) F G = ⊤
  · have hC : 0 < preservationConstant 1 := by unfold preservationConstant; positivity
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  have hfin := lt_top_iff_ne_top.mpr ht
  refine preserve_from_representation ha hu hd hf hm hp he hz hg hfin
    (angular_representation_of_even hd (gaussian_gradient_integrable hd ha hu hf hm hp hg hfin)
      (smooth_axis_weak hd ha hu hf hm hp hg hw hfin) ?_ ?_)
  · intro c k
    simp only [smoothAxis,fun i => angularSmooth_even hd hf he i c k]
  · intro c
    simp [smoothAxis,angularSmooth_axis hd hf]

end Kinetic
end
