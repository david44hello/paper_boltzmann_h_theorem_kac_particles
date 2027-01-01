module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauTail
public import Kinetic.RadialTestCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

theorem integral_radial_limit {g : Pair → ℝ} (hi : Integrable g) {χ : ℕ → Pair → ℝ}
    (hm : ∀ n, ContDiff ℝ ∞ (χ n)) (hb : ∀ n z, χ n z ∈ Icc (0:ℝ) 1)
    (hl : ∀ z ∈ offAxis, Tendsto (fun n => χ n z) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ z, χ n z * g z) atTop (𝓝 (∫ z, g z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => (hm n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi.norm ?_ ?_
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (hb n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n z).2
  · filter_upwards [offAxis_full] with z hz
    simpa only [one_mul] using (hl z hz).mul_const (g z)

theorem angular_cut_product {φ χ : Pair → ℝ} (hp : ContDiff ℝ ∞ φ) (hc : ContDiff ℝ ∞ χ)
    (h : ∀ z i, rotationD χ z i = 0) (z : Pair) (i : Fin 3) :
    rotationD (fun p => χ p * φ p) z i = χ z * rotationD φ z i := by
  obtain ⟨R,hR,hr,_⟩ := tangent_rotations i
  have h₁ := rotation_derivative ((hc.mul hp).differentiable (by simp)) i R hR hr z
  have h₂ := (rotation_derivative (hc.differentiable (by simp)) i R hR hr z).mul
    (rotation_derivative (hp.differentiable (by simp)) i R hR hr z)
  simpa only [hR,h,zero_mul,zero_add,Prod.mk.eta] using h₁.unique h₂

theorem extended_angular_test {f : Density} {G : VectorField} (hg : AngularGradient f G)
    {φ : Pair → ℝ} (hp : ContDiff ℝ ∞ φ) (i : Fin 3)
    (hi : Integrable (fun z => φ z * G z i))
    (hj : Integrable (fun z => rotationD φ z i * binaryDensity f z)) :
    (∫ z, φ z * G z i) = -(∫ z, rotationD φ z i * binaryDensity f z) := by
  obtain ⟨χ,hχ,hc,hs,hb,hl,h₀⟩ := radial_test_cut
  refine tendsto_nhds_unique ((integral_radial_limit hi hχ hb hl).congr' ?_)
    (integral_radial_limit hj hχ hb hl).neg
  filter_upwards with n
  have hts : tsupport (fun z => χ n z * φ z) ⊆ offAxis :=
    (tsupport_mul_subset_left (f := χ n) (g := φ)).trans (hs n)
  have he := hg.2.2 (fun z => χ n z * φ z) ((hχ n).mul hp)
    ((hc n).mul_right (f' := φ)) hts i
  simp only [angular_cut_product hp (hχ n) (h₀ n)] at he
  simpa only [binaryDensity,mul_assoc,mul_comm,mul_left_comm] using he

end Kinetic
end
