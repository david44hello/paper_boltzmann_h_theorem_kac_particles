module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeSecond
public import Kinetic.WeakLandauDual
public import Kinetic.AxialCancellation
public import Kinetic.MetricWeights

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Graze

variable {β : ℕ → ℝ → ℝ} {k : Vel} {φ : Density}

/-- The grazing limit of the mean of a function with an expansion of second order. -/
theorem Grazing.second_order (h : Grazing β) (hk : k ≠ 0) {f : Vel → ℝ} (hm : Measurable f) {C : ℝ}
    (hC : ∀ l, ‖l‖ = ‖k‖ → |f l| ≤ C) (A : Vel →L[ℝ] ℝ) (Q : Vel →L[ℝ] Vel →L[ℝ] ℝ)
    (ho : (fun l => f l - (A (l-k) + Q (l-k) (l-k))) =o[𝓝 k] fun l => ‖l-k‖^2) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * f (‖k‖ • σ.val) ∂sphereLaw) atTop
      (𝓝 (-8 * A k + 8 * ∑ i, Q (tangent i k) (tangent i k))) := by
  have hk' := norm_pos_iff.mpr hk
  let F (σ : Direction) := f (‖k‖ • σ.val) - (A (step k σ) + Q (step k σ) (step k σ))
  have hAm : Measurable fun σ => A (step k σ) := A.continuous.measurable.comp (step_meas k)
  have hQm : Measurable fun σ => Q (step k σ) (step k σ) := by
    have : Continuous fun x : Vel => Q x x := by fun_prop
    exact this.measurable.comp (step_meas k)
  have hfm : Measurable fun σ : Direction => f (‖k‖ • σ.val) := hm.comp (by fun_prop)
  have hfb (σ : Direction) : |f (‖k‖ • σ.val)| ≤ C := hC _ (norm_direction_scaled k σ)
  have hAb (σ : Direction) : |A (step k σ)| ≤ ‖A‖ * (2 * ‖k‖) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (step_bound k σ) (norm_nonneg _))
  have hQb (σ : Direction) : |Q (step k σ) (step k σ)| ≤ ‖Q‖ * (2 * ‖k‖) * (2 * ‖k‖) := by
    refine (Q.le_opNorm₂ _ _).trans ?_
    have := step_bound k σ
    gcongr
  have hFb (σ : Direction) : |F σ| ≤ C + (‖A‖ * (2 * ‖k‖) + ‖Q‖ * (2 * ‖k‖) * (2 * ‖k‖)) :=
    (abs_sub _ _).trans (add_le_add (hfb σ) ((abs_add_le _ _).trans (add_le_add (hAb σ) (hQb σ))))
  have hv := h.vanish hk (F := F) (hfm.sub (hAm.add hQm)) hFb fun ε hε => by
    have hc : 0 < ε/‖k‖^2 := by positivity
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp ho hc)
    refine ⟨δ/(2*‖k‖),by positivity,fun σ hσ => ?_⟩
    have hs := step_norm k σ
    have h₁ : ‖step k σ‖ < δ := by
      refine hs.trans_lt ?_
      rw [le_div_iff₀ (by positivity)] at hσ
      linarith
    have h₂ := hb (y := ‖k‖ • σ.val) (by rw [dist_eq_norm]; exact h₁)
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)] at h₂
    refine h₂.trans ?_
    have h₃ : ‖step k σ‖^2 ≤ (angle k σ * ‖k‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    refine (mul_le_mul_of_nonneg_left h₃ hc.le).trans (le_of_eq ?_)
    field_simp
  have := hv.add ((h.first hk A).add (h.form hk Q))
  rw [zero_add] at this
  refine this.congr fun n => ?_
  have i₁ : Integrable (fun σ => β n (angle k σ) * F σ) sphereLaw :=
    h.fint hk n (hfm.sub (hAm.add hQm)) hFb
  have i₂ : Integrable (fun σ => β n (angle k σ) * A (step k σ) +
      β n (angle k σ) * Q (step k σ) (step k σ)) sphereLaw :=
    (h.fint hk n hAm hAb).add (h.fint hk n hQm hQb)
  rw [← integral_add (h.fint hk n hAm hAb) (h.fint hk n hQm hQb),← integral_add i₁ i₂]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [F]
  ring

/-- Taylor's formula of second order. -/
theorem taylor_two {f : Vel → ℝ} (hf : ContDiff ℝ ∞ f) (k : Vel) :
    (fun l => f l - f k - (fderiv ℝ f k (l-k) + ((1/2:ℝ) • fderiv ℝ (fderiv ℝ f) k) (l-k) (l-k)))
      =o[𝓝 k] fun l => ‖l-k‖^2 := by
  let B := fderiv ℝ (fderiv ℝ f) k
  have hsym (x y : Vel) : B x y = B y x := (hf.contDiffAt.isSymmSndFDerivAt (by simp)) x y
  have hd1 := hf.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  let g (l : Vel) := f l - f k - (fderiv ℝ f k (l-k) + ((1/2:ℝ) • B) (l-k) (l-k))
  have hg (x : Vel) : HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f k - B (x-k)) x := by
    have h₁ := (hd1 x).hasFDerivAt
    have h₂ : HasFDerivAt (fun l : Vel => l - k) (ContinuousLinearMap.id ℝ Vel) x :=
      (hasFDerivAt_id x).sub_const k
    have h₃ := (fderiv ℝ f k).hasFDerivAt.comp x h₂
    have h₄ := (((1/2:ℝ) • B).hasFDerivAt.comp x h₂).clm_apply h₂
    refine ((h₁.sub_const (f k)).sub (h₃.add h₄)).congr_fderiv ?_
    ext y
    have := hsym y (x-k)
    simp at this ⊢
    rw [this]
    ring
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp (hd2 k).hasFDerivAt.isLittleO hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun l hl => ?_⟩
  have hgk : g k = 0 := by simp [g]
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Metric.closedBall k ‖l-k‖)
    (f := g) (C := c*‖l-k‖) (x := k) (y := l) (fun x _ => (hg x).hasFDerivWithinAt) (fun x hx => by
      rw [Metric.mem_closedBall] at hx
      have h₁ : dist x k < δ := hx.trans_lt (by rwa [← dist_eq_norm])
      rw [dist_eq_norm] at hx
      exact (hb h₁).trans (mul_le_mul_of_nonneg_left hx hc.le))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall,dist_eq_norm])
  rw [hgk,sub_zero] at this
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact this.trans (le_of_eq (by ring))

theorem rotationD_slice {F : Pair → ℝ} (hF : Differentiable ℝ F) (c k : Vel) (i : Fin 3) :
    rotationD F (c,k) i = fderiv ℝ (fun l => F (c,l)) k (tangent i k) := by
  have h₁ : HasFDerivAt (fun l : Vel => (c,l)) (ContinuousLinearMap.inr ℝ Vel Vel) k :=
    hasFDerivAt_prodMk_right c k
  have h₂ := ((hF (c,k)).hasFDerivAt.comp k h₁).fderiv
  change fderiv ℝ F (c,k) (0,tangent i k) = _
  change fderiv ℝ (fun l => F (c,l)) k = _ at h₂
  rw [h₂]
  rfl

theorem tangent_twice (k : Vel) : ∑ i, tangent i (tangent i k) = (-2:ℝ) • k := by
  ext j
  fin_cases j <;> simp [tangent,Fin.sum_univ_three] <;> ring

/-- The angular Laplace operator. -/
theorem laplace {G : Vel → ℝ} (hG : ContDiff ℝ ∞ G) (k : Vel) :
    ∑ i, fderiv ℝ (fun l => fderiv ℝ G l (tangent i l)) k (tangent i k) =
      ∑ i, fderiv ℝ (fderiv ℝ G) k (tangent i k) (tangent i k) - 2 * fderiv ℝ G k k := by
  have hd2 : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (i : Fin 3) : fderiv ℝ (fun l => fderiv ℝ G l (tangent i l)) k (tangent i k) =
      fderiv ℝ G k (tangent i (tangent i k)) + fderiv ℝ (fderiv ℝ G) k (tangent i k) (tangent i k) := by
    have h₁ : HasFDerivAt (tangent i) (tangentMap i) k := (tangentMap i).hasFDerivAt
    have h₂ := ((hd2 k).hasFDerivAt.clm_apply h₁).fderiv
    rw [h₂]
    rfl
  simp only [h]
  rw [Finset.sum_add_distrib,← map_sum,tangent_twice,map_smul,smul_eq_mul]
  ring

theorem pairTest_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (Function.uncurry (pairTest φ)) := by
  have hp : ContDiff ℝ ∞ (fun z : Pair => z.1 + (1/2 : ℝ) • z.2) := by fun_prop
  have hm : ContDiff ℝ ∞ (fun z : Pair => z.1 - (1/2 : ℝ) • z.2) := by fun_prop
  exact (hφ.comp hp).add (hφ.comp hm)

/-- The mean of the jump in the grazing limit. -/
theorem Grazing.smooth_limit (h : Grazing β) (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) {z : Pair} (hz : z.2 ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle z.2 σ) * jump φ (z,σ) ∂sphereLaw) atTop
      (𝓝 (4 * Weak.divX (fun i z => testL φ z i) z)) := by
  let G := pairTest φ z.1
  have hG : ContDiff ℝ ∞ G := (pairTest_smooth hφ).comp (contDiff_const.prodMk contDiff_id)
  have hGb (l : Vel) : |G l| ≤ C + C := (abs_add_le _ _).trans (add_le_add (hC _) (hC _))
  have := h.second_order hz (f := fun l => G l - G z.2) (hG.continuous.measurable.sub_const _)
    (C := (C+C)+(C+C)) (fun l _ => (abs_sub _ _).trans (add_le_add (hGb _) (hGb _)))
    (fderiv ℝ G z.2) ((1/2:ℝ) • fderiv ℝ (fderiv ℝ G) z.2) (taylor_two hG z.2)
  refine this.trans (le_of_eq ?_)
  congr 1
  have e₁ (l : Vel) (i : Fin 3) : testL φ (z.1,l) i = fderiv ℝ G l (tangent i l) :=
    rotationD_slice ((pairTest_smooth hφ).differentiable (by simp)) z.1 l i
  have e₂ (i : Fin 3) : rotationD (fun z => testL φ z i) z i =
      fderiv ℝ (fun l => fderiv ℝ G l (tangent i l)) z.2 (tangent i z.2) := by
    have := rotationD_slice ((smooth_testL hφ i).differentiable (by simp)) z.1 z.2 i
    simp only [e₁] at this
    exact this
  simp only [Weak.divX,e₂]
  rw [laplace hG]
  have e₃ (x y : Vel) : ((1/2:ℝ) • fderiv ℝ (fderiv ℝ G) z.2) x y =
      1/2 * fderiv ℝ (fderiv ℝ G) z.2 x y := rfl
  simp only [e₃,← Finset.mul_sum]
  ring

theorem Grazing.jump_limit (h : Grazing β) (hφ : IsTest φ) {z : Pair} (hz : z.2 ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle z.2 σ) * jump φ (z,σ) ∂sphereLaw) atTop
      (𝓝 (4 * Weak.divX (fun i z => testL φ z i) z)) := by
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  exact h.smooth_limit hφ.1 hC hz

theorem Grazing.jump_bound (h : Grazing β) (hφ : IsTest φ) :
    ∃ C, 0 ≤ C ∧ ∀ n (z : Pair), |∫ σ, β n (angle z.2 σ) * jump φ (z,σ) ∂sphereLaw| ≤ C * ‖z.2‖^2 := by
  obtain ⟨M,hM,hd,hg⟩ := compact_test_bound hφ
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  refine ⟨51*M,by positivity,fun n z => ?_⟩
  by_cases hz : z.2 = 0
  · have : ∀ σ : Direction, jump φ (z,σ) = 0 := fun σ => by simp [jump,hz]
    simp only [this,mul_zero,integral_zero,abs_zero]
    positivity
  have hjm : Measurable (fun σ : Direction => jump φ (z,σ)) :=
    (Transport.jump_meas hφ).comp measurable_prodMk_left
  have hjb (σ : Direction) : |jump φ (z,σ)| ≤ (C+C)+(C+C) :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hC _) (hC _)))
      ((abs_add_le _ _).trans (add_le_add (hC _) (hC _))))
  have hR : axialTurn z.2 z.2 = z.2 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton z.2))
  have h₁ := turn_integral h n (axialTurn z.2) hR hjm
  have i₂ : Integrable (fun σ => β n (angle z.2 σ) * jump φ (z,dirMap (axialTurn z.2) σ)) sphereLaw :=
    h.fint hz n (hjm.comp (dirMap_continuous _).measurable) fun σ => hjb _
  have h₂ : (∫ σ, β n (angle z.2 σ) * jump φ (z,σ) ∂sphereLaw) =
      (∫ σ, β n (angle z.2 σ) * axialJump φ (z,σ) ∂sphereLaw) / 2 := by
    have : (∫ σ, β n (angle z.2 σ) * axialJump φ (z,σ) ∂sphereLaw) =
        (∫ σ, β n (angle z.2 σ) * jump φ (z,σ) ∂sphereLaw) +
        ∫ σ, β n (angle z.2 σ) * jump φ (z,dirMap (axialTurn z.2) σ) ∂sphereLaw := by
      rw [← integral_add (h.fint hz n hjm hjb) i₂]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [axialJump]
      ring
    rw [this,h₁]
    ring
  rw [h₂,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ := h.quad_bound hz n (F := fun σ => axialJump φ (z,σ)) (C := 3*M*‖z.2‖^2) (by positivity)
    fun σ => (axialJump_bound hφ hM hg (z,σ)).trans (le_of_eq (by simp only [impact]; ring))
  have h₄ : 0 ≤ M * ‖z.2‖^2 := by positivity
  linarith

end Graze

end Kinetic
end
