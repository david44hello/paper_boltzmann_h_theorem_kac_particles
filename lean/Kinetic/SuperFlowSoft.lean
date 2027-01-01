module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal Convolution
namespace Kinetic.Super.Flow

variable {m : ℕ}

/-- The mean of a function over small shifts. -/
def soften (G : Measure (Fin m → ℝ)) (φ : (Fin m → ℝ) → ℝ) (a : Fin m → ℝ) : ℝ := ∫ z, φ (a+z) ∂G

/-- Small random shifts that make every bounded function smooth, with bounds that do not depend on the function. -/
structure Shifts (ε A M : ℝ) (G : Measure (Fin m → ℝ)) : Prop where
  prob : IsProbabilityMeasure G
  small : ∀ᵐ z ∂G, ‖z‖ ≤ ε
  a0 : 0 ≤ A
  m0 : 0 ≤ M
  smooth : ∀ φ : (Fin m → ℝ) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) → ContDiff ℝ 1 (soften G φ) ∧
    (∀ a, |soften G φ a| ≤ 1) ∧ (∀ a, ‖fderiv ℝ (soften G φ) a‖ ≤ A) ∧
    ∀ a w, |soften G φ (a+w) - soften G φ a - fderiv ℝ (soften G φ) a w| ≤ min (2*A*‖w‖) (M*‖w‖^2)

theorem taylor_rest {f : (Fin m → ℝ) → ℝ} {A M : ℝ} (hf : ContDiff ℝ 1 f) (hA : ∀ a, ‖fderiv ℝ f a‖ ≤ A)
    (hM : ∀ a b, ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ M * ‖a-b‖) (hM0 : 0 ≤ M) (a w : Fin m → ℝ) :
    |f (a+w) - f a - fderiv ℝ f a w| ≤ min (2*A*‖w‖) (M*‖w‖^2) := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have key (C : ℝ) (hC : ∀ b ∈ Metric.closedBall a ‖w‖, ‖fderiv ℝ f b - fderiv ℝ f a‖ ≤ C) :
      |f (a+w) - f a - fderiv ℝ f a w| ≤ C * ‖w‖ := by
    have h := (convex_closedBall a ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun b => f b - fderiv ℝ f a b) (f' := fun b => fderiv ℝ f b - fderiv ℝ f a) (C := C)
      (fun b _ => ((hd b).hasFDerivAt.sub (fderiv ℝ f a).hasFDerivAt).hasFDerivWithinAt) hC
      (Metric.mem_closedBall_self (norm_nonneg w)) (y := a+w) (by simp)
    rw [Real.norm_eq_abs] at h
    have e : f (a+w) - fderiv ℝ f a (a+w) - (f a - fderiv ℝ f a a) = f (a+w) - f a - fderiv ℝ f a w := by rw [map_add]; ring
    rw [e] at h
    simpa using h
  refine le_min ?_ ?_
  · refine key (2*A) fun b _ => ?_
    have := norm_sub_le (fderiv ℝ f b) (fderiv ℝ f a)
    linarith [hA a,hA b]
  · have := key (M*‖w‖) fun b hb => (hM b a).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hM0)
    calc _ ≤ M*‖w‖*‖w‖ := this
      _ = _ := by ring

section kernel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The mean of a bounded function with a kernel. -/
def blend (φ : (Fin m → ℝ) → ℝ) (g : (Fin m → ℝ) → F) (a : Fin m → ℝ) : F := ∫ y, φ y • g (a-y)

theorem blend_eq (φ : (Fin m → ℝ) → ℝ) (g : (Fin m → ℝ) → F) : φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g = blend φ g := rfl

theorem blend_bound {φ : (Fin m → ℝ) → ℝ} (hb : ∀ y, |φ y| ≤ 1) {g : (Fin m → ℝ) → F} (hg : Continuous g) (hc : HasCompactSupport g)
    (a : Fin m → ℝ) : ‖blend φ g a‖ ≤ ∫ y, ‖g y‖ := by
  rw [← integral_sub_left_eq_self (fun y => ‖g y‖) volume a]
  refine norm_integral_le_of_norm_le ((hg.norm.integrable_of_hasCompactSupport hc.norm).comp_sub_left a) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb y)

theorem blend_deriv {φ : (Fin m → ℝ) → ℝ} (hl : LocallyIntegrable φ volume) {g : (Fin m → ℝ) → F} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (a : Fin m → ℝ) : HasFDerivAt (blend φ g) (blend φ (fderiv ℝ g) a) a := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hl hg a
  rw [blend_eq] at h
  have e : (φ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR (Fin m → ℝ),volume] fderiv ℝ g) a = blend φ (fderiv ℝ g) a := by
    rw [convolution_def]
    unfold blend
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ext w
    rfl
  rwa [e] at h

theorem blend_smooth {φ : (Fin m → ℝ) → ℝ} (hl : LocallyIntegrable φ volume) {g : (Fin m → ℝ) → F} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : ContDiff ℝ 1 (blend φ g) := by
  rw [← blend_eq]; exact hc.contDiff_convolution_right _ hl hg

omit [CompleteSpace F] in
theorem mean_slope {h : (Fin m → ℝ) → F} {h' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] F} {M : ℝ} (hd : ∀ x, HasFDerivAt h (h' x) x)
    (hM : ∀ x, ‖h' x‖ ≤ M) (a b : Fin m → ℝ) : ‖h a - h b‖ ≤ M * ‖a-b‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun x _ => (hd x).hasFDerivWithinAt) (fun x _ => hM x)
    (mem_univ b) (mem_univ a)

/-- The second derivative, applied to one direction at a time. -/
theorem slope_bound {φ : (Fin m → ℝ) → ℝ} (hl : LocallyIntegrable φ volume) (hb : ∀ y, |φ y| ≤ 1) {g : (Fin m → ℝ) → F}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (a b : Fin m → ℝ) :
    ‖blend φ g a - blend φ g b‖ ≤ (∫ y, ‖fderiv ℝ g y‖) * ‖a-b‖ :=
  mean_slope (blend_deriv hl hg hc) (blend_bound hb (hg.continuous_fderiv one_ne_zero) (hc.fderiv ℝ)) a b

end kernel

theorem bump_exists (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧
    (∫ y, g y) = 1 ∧ (∀ y, g (-y) = g y) ∧ ∀ y, g y ≠ 0 → ‖y‖ ≤ ε := by
  let β : ContDiffBump (0 : Fin m → ℝ) := ⟨ε/2,ε,by positivity,by linarith⟩
  refine ⟨β.normed volume,β.contDiff_normed,β.hasCompactSupport_normed,β.nonneg_normed,β.integral_normed,β.normed_neg,fun z hz => ?_⟩
  have h₂ : z ∈ Function.support (β.normed volume) := hz
  rw [β.support_normed_eq] at h₂
  exact (mem_ball_zero_iff.mp h₂).le

theorem shifts_exist (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ A M : ℝ, ∃ G : Measure (Fin m → ℝ), Shifts ε A M G := by
  obtain ⟨g,hg2,hgc,hg0,hg1,hgs,hgz⟩ := bump_exists m hε
  have hgc1 : ContDiff ℝ 1 g := hg2.of_le (by norm_num)
  have hgi : Integrable g := hg2.continuous.integrable_of_hasCompactSupport hgc
  let G : Measure (Fin m → ℝ) := volume.withDensity fun y => ENNReal.ofReal (g y)
  have hGp : IsProbabilityMeasure G := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),hg1,
      ENNReal.ofReal_one]⟩
  have hgm : Measurable g := hg2.continuous.measurable
  let g' := fderiv ℝ g
  have hg'1 : ContDiff ℝ 1 g' := hg2.fderiv_right (by norm_num)
  have hg'c : HasCompactSupport g' := hgc.fderiv ℝ
  let g'' := fderiv ℝ g'
  have hg''0 : Continuous g'' := hg'1.continuous_fderiv one_ne_zero
  have hg''c : HasCompactSupport g'' := hg'c.fderiv ℝ
  let A := ∫ y, ‖g' y‖
  let M := ∫ y, ‖g'' y‖
  have hA0 : 0 ≤ A := integral_nonneg (f := fun y => ‖g' y‖) fun y => norm_nonneg (g' y)
  have hM0 : 0 ≤ M := integral_nonneg (f := fun y => ‖g'' y‖) fun y => norm_nonneg (g'' y)
  refine ⟨A,M,G,hGp,?_,hA0,hM0,fun φ hφ hb => ?_⟩
  · rw [ae_withDensity_iff (hgm.ennreal_ofReal)]
    refine ae_of_all _ fun z hz => ?_
    exact hgz z fun h => hz (by rw [h,ENNReal.ofReal_zero])
  have hl : LocallyIntegrable φ volume := (locallyIntegrable_const (1:ℝ)).mono hφ.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs,norm_one]; exact hb y)
  have he : soften G φ = blend φ g := by
    funext a
    unfold soften blend
    have h₁ : (∫ z, φ (a+z) ∂G) = ∫ z, g z * φ (a+z) := by
      rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [ENNReal.toReal_ofReal (hg0 z),smul_eq_mul]
    rw [h₁,← integral_sub_right_eq_self (fun z => g z * φ (a+z)) a]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e₁ : a + (y-a) = y := by abel
    have e₂ : g (y-a) = g (a-y) := by rw [← hgs,neg_sub]
    simp only [smul_eq_mul,e₁,e₂]
    ring
  have hf : fderiv ℝ (soften G φ) = blend φ g' := by
    rw [he]; exact funext fun a => (blend_deriv hl hgc1 hgc a).fderiv
  have hc : ContDiff ℝ 1 (soften G φ) := by rw [he]; exact blend_smooth hl hgc1 hgc
  have hA (a) : ‖fderiv ℝ (soften G φ) a‖ ≤ A := by rw [hf]; exact blend_bound hb hg'1.continuous hg'c a
  refine ⟨hc,fun a => ?_,hA,fun a w => taylor_rest hc hA (fun a b => ?_) hM0 a w⟩
  · have := norm_integral_le_of_norm_le_const (μ := G) (f := fun z => φ (a+z)) (C := 1) (ae_of_all _ fun z => hb (a+z))
    rwa [probReal_univ,mul_one] at this
  · rw [hf]
    exact slope_bound (F := (Fin m → ℝ) →L[ℝ] ℝ) hl hb hg'1 hg'c a b

end Kinetic.Super.Flow
end
