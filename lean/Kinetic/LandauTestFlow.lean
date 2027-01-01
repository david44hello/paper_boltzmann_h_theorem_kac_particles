module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauApprox
public import Kinetic.LandauAE
public import Kinetic.GaussianTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def flowL (V : CurrentL) (φ : Density) (p : ℝ × Pair) :=
  inner ℝ (V p.1 p.2) (testL φ p.2)

theorem inner_sum (x y : Vel) : inner ℝ x y = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply, mul_comm]

theorem flowL_bound {φ : Density} (h : IsTest φ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ M)
    (hl : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M*‖x-y‖)
    (V : CurrentL) (p : ℝ × Pair) :
    ‖flowL V φ p‖ ≤ 3*M*arcCurrent V p := by
  rw [flowL,inner_sum]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : Fin 3) : ‖V p.1 p.2 i * testL φ p.2 i‖ ≤ M * arcCurrent V p := by
    rw [norm_mul,Real.norm_eq_abs (testL φ p.2 i)]
    refine (mul_le_mul (PiLp.norm_apply_le (V p.1 p.2) i)
      (testL_component_bound h.1 hM hd hl p.2 i) (abs_nonneg _) (norm_nonneg _)).trans ?_
    have h₁ := le_mul_of_one_le_right (show 0 ≤ ‖p.2.2‖ * min ‖p.2.2‖ 1 by positivity)
      (arcLog_one p.2)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) hM
  exact (Finset.sum_le_sum (fun i _ => hb i)).trans (by simp; linarith)

theorem landau_test_closure {a T s t : ℝ} {f : Path} {V : CurrentL}
    (ha : 0 < a) (hu : a ≤ 4) (h : CurveL (-a) f V T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {g : Density} (hg : SmoothApproxTests g) :
    Integrable (flowL V g) ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ v, g v * (f t v - f s v)) =
      2 * ∫ p, flowL V g p ∂(volume.restrict (Ioc s t)).prod volume := by
  obtain ⟨hgd,φ,hφ,hgerm,M,hM,hv,h₁,h₂⟩ := hg
  have hF : Integrable (fun v => f t v - f s v) :=
    (h.1.2.2.1 t ⟨hs.trans hst.le,ht⟩).2.2.1.sub (h.1.2.2.1 s ⟨hs,hst.le.trans ht⟩).2.2.1
  have hφm (n) := (hφ n).1.continuous.measurable
  have hleft : Tendsto (fun n => ∫ v, φ n v * (f t v - f s v)) atTop
      (𝓝 (∫ v, g v * (f t v - f s v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => M * ‖f t v - f s v‖)
      (fun n => ((hφm n).aestronglyMeasurable.mul hF.aestronglyMeasurable))
      (hF.norm.const_mul _) ?_ (ae_of_all _ fun v => (germ_point_limit hgerm v).mul_const _)
    intro n
    filter_upwards with v
    rw [norm_mul, Real.norm_eq_abs (φ n v)]
    exact mul_le_mul_of_nonneg_right (hv n v) (norm_nonneg _)
  have hi (n) := (h.2.2.2 s t hs hst ht _ (hφ n)).1
  have hb (n) := flowL_bound (hφ n) hM (h₁ n) (h₂ n) V
  have hp (p : ℝ × Pair) : Tendsto (fun n => flowL V (φ n) p) atTop (𝓝 (flowL V g p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [angular_test_limit hgd hφ hgerm p.2] with n hn
    rw [flowL,flowL,hn]
  have hw := (landau_curve_arc ha hu h hs ht).const_mul (3*M)
  have hright := tendsto_integral_of_dominated_convergence (F := fun n => flowL V (φ n))
    (fun p => 3*M*arcCurrent V p) (fun n => (hi n).aestronglyMeasurable) hw
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)
  have hm : AEStronglyMeasurable (flowL V g) ((volume.restrict (Ioc s t)).prod volume) :=
    aestronglyMeasurable_of_tendsto_ae (f := fun n => flowL V (φ n)) atTop
      (fun n => (hi n).aestronglyMeasurable) (ae_of_all _ hp)
  refine ⟨hw.mono' hm (ae_of_all _ fun p => le_of_tendsto' (hp p).norm (fun n => hb n p)), ?_⟩
  refine tendsto_nhds_unique (hleft.congr' ?_) (hright.const_mul 2)
  filter_upwards with n
  rw [(h.2.2.2 s t hs hst ht _ (hφ n)).2]
  exact congrArg (fun x : ℝ => 2*x) (integral_prod _ (hi n)).symm

theorem landau_mass_fixed {a T s t : ℝ} {f : Path} {V : CurrentL}
    (ha : 0 < a) (hu : a ≤ 4) (h : CurveL (-a) f V T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    mass (f t) = mass (f s) := by
  have hh := (landau_test_closure ha hu h hs hst ht constant_approx).2
  have h0 (p : ℝ × Pair) : flowL V (fun _ => 1) p = 0 := by
    have he : testL (fun _ => 1) p.2 = 0 := by
      ext i
      rw [testL_component constant_approx.1]
      simp
    rw [flowL,he,inner_zero_right]
  have ht' := (h.1.2.2.1 t ⟨hs.trans hst.le,ht⟩).2.2.1
  have hs' := (h.1.2.2.1 s ⟨hs,hst.le.trans ht⟩).2.2.1
  simp only [h0,integral_zero,mul_zero,one_mul,integral_sub ht' hs',sub_eq_zero] at hh
  exact hh

def gaussianL (δ : ℝ) (V : CurrentL) (τ : ℝ) (v : Vel) :=
  2 * ∫ z : Pair, flowL V (gaussianTest δ v) (τ,z)

theorem gaussianL_increment {a T s t δ : ℝ} {f : Path} {V : CurrentL}
    (ha : 0 < a) (hu : a ≤ 4) (h : CurveL (-a) f V T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hd : 0 < δ) (v : Vel) :
    IntegrableOn (fun τ => gaussianL δ V τ v) (Ioc s t) ∧
    smooth δ (f t) v - smooth δ (f s) v = ∫ τ in Ioc s t, gaussianL δ V τ v := by
  obtain ⟨hi,he⟩ := landau_test_closure ha hu h hs hst ht (gaussian_approx hd v)
  refine ⟨hi.integral_prod_left.const_mul 2, ?_⟩
  rw [integral_prod _ hi] at he
  have ht' := (h.1.2.2.1 t ⟨hs.trans hst.le,ht⟩).2.2.1
  have hs' := (h.1.2.2.1 s ⟨hs,hst.le.trans ht⟩).2.2.1
  unfold gaussianL smooth
  rw [← integral_sub (smooth_point_integrable ht' hd v) (smooth_point_integrable hs' hd v),
    integral_const_mul]
  simp only [mul_sub] at he
  exact he

end Kinetic
end
