module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardQ

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard

/-- The determinant of the identity minus a map of rank one. -/
theorem det_rank_one (e u : Vel) :
    (ContinuousLinearMap.id ℝ Vel - (innerSL ℝ e).smulRight u).det = 1 - inner ℝ e u := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (if i = j then 1 else 0) - e j * u i
  have hM : ((ContinuousLinearMap.id ℝ Vel - (innerSL ℝ e).smulRight u : Vel →L[ℝ] Vel) : Vel →ₗ[ℝ] Vel) =
      Matrix.toLin B B M := by
    refine B.ext fun j => ?_
    rw [Matrix.toLin_self]
    ext i
    have h₁ : (B j) = EuclideanSpace.single j (1:ℝ) := by simp [B]
    have h₂ (l : Fin 3) : (B l) i = if i = l then 1 else 0 := by
      simp [B,PiLp.single_apply]
    have h₃ : inner ℝ e (EuclideanSpace.single j (1:ℝ)) = e j := by
      rw [real_inner_comm]
      simp [EuclideanSpace.inner_single_left]
    change (B j - inner ℝ e (B j) • u) i = _
    rw [h₁,h₃]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply]
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,h₂,M]
    simp [Finset.sum_ite_eq]
  have hdet : (ContinuousLinearMap.id ℝ Vel - (innerSL ℝ e).smulRight u).det = M.det := by
    change LinearMap.det ((ContinuousLinearMap.id ℝ Vel - (innerSL ℝ e).smulRight u : Vel →L[ℝ] Vel) : Vel →ₗ[ℝ] Vel) = _
    rw [hM,LinearMap.det_toLin]
  have hin : inner ℝ e u = e 0 * u 0 + e 1 * u 1 + e 2 * u 2 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three,mul_comm]
  rw [hdet,Matrix.det_fin_three,hin]
  simp only [M]
  norm_num
  ring

/-- The velocity of the first particle after a collision with a partner `w`. -/
def struck (v : Vel) (σ : Direction) (w : Vel) : Vel := (1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)

/-- The partners for which the collision is not grazing in the direction `σ`. -/
def frank (v : Vel) (σ : Direction) : Set Vel := {w | w ≠ v ∧ inner ℝ (v-w) σ.val ≤ (1/2) * ‖v-w‖}

theorem frank_meas (v : Vel) (σ : Direction) : MeasurableSet (frank v σ) := by
  have h₁ : Measurable fun w : Vel => inner ℝ (v-w) σ.val := by fun_prop
  have h₂ : Measurable fun w : Vel => (1/2:ℝ) * ‖v-w‖ := by fun_prop
  exact (measurableSet_singleton v).compl.inter (measurableSet_le h₁ h₂)

theorem struck_deriv {v w : Vel} (h : w ≠ v) (σ : Direction) : HasFDerivAt (struck v σ)
    ((1/2:ℝ) • (ContinuousLinearMap.id ℝ Vel - (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val)) w := by
  have hk : v - w ≠ 0 := sub_ne_zero.mpr h.symm
  have hn : 0 < ‖v-w‖ := norm_pos_iff.mpr hk
  have h₁ : HasFDerivAt (fun w : Vel => v - w) (-ContinuousLinearMap.id ℝ Vel) w := (hasFDerivAt_id w).const_sub v
  have h₂ := h₁.norm_sq
  have h₃ := h₂.sqrt (by positivity)
  have h₄ : HasFDerivAt (fun w : Vel => ‖v-w‖) (-(innerSL ℝ (‖v-w‖⁻¹ • (v-w)))) w := by
    have e : (fun w : Vel => ‖v-w‖) = fun w => Real.sqrt (‖v-w‖^2) := funext fun w => (Real.sqrt_sq (norm_nonneg _)).symm
    rw [e]
    refine h₃.congr_fderiv ?_
    ext x
    change (1 / (2 * Real.sqrt (‖v-w‖^2))) * ((2:ℕ) • inner ℝ (v-w) (-x)) = -inner ℝ (‖v-w‖⁻¹ • (v-w)) x
    rw [nsmul_eq_mul]
    push_cast
    rw [Real.sqrt_sq hn.le,inner_neg_right,real_inner_smul_left]
    field_simp
  have h₅ : HasFDerivAt (fun w : Vel => v + w) (ContinuousLinearMap.id ℝ Vel) w := (hasFDerivAt_id w).const_add v
  have h₆ := (h₅.const_smul (1/2:ℝ)).add ((h₄.smul_const σ.val).const_smul (1/2:ℝ))
  refine h₆.congr_fderiv ?_
  ext x i
  change ((1/2:ℝ) • x + (1/2:ℝ) • ((-inner ℝ (‖v-w‖⁻¹ • (v-w)) x) • σ.val)) i =
    ((1/2:ℝ) • (x - inner ℝ (‖v-w‖⁻¹ • (v-w)) x • σ.val)) i
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

theorem struck_inj (v : Vel) (σ : Direction) : InjOn (struck v σ) (frank v σ) := by
  have hσ : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
  have key (w : Vel) (hw : w ∈ frank v σ) : 0 < inner ℝ ((2:ℝ) • (struck v σ w - v)) σ.val ∧
      ‖v-w‖ = ‖(2:ℝ) • (struck v σ w - v)‖^2 / (2 * inner ℝ ((2:ℝ) • (struck v σ w - v)) σ.val) ∧
      v - w = ‖v-w‖ • σ.val - (2:ℝ) • (struck v σ w - v) := by
    have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.1.symm)
    have e : (2:ℝ) • (struck v σ w - v) = ‖v-w‖ • σ.val - (v-w) := by simp only [struck]; module
    have h₁ : inner ℝ ((2:ℝ) • (struck v σ w - v)) σ.val = ‖v-w‖ - inner ℝ (v-w) σ.val := by
      rw [e,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hσ]
      ring
    have h₂ : ‖(2:ℝ) • (struck v σ w - v)‖^2 = 2 * ‖v-w‖ * (‖v-w‖ - inner ℝ (v-w) σ.val) := by
      rw [e,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hk.le,hσ,real_inner_smul_left,real_inner_comm]
      ring
    have h₃ : 0 < ‖v-w‖ - inner ℝ (v-w) σ.val := by linarith [hw.2]
    refine ⟨h₁ ▸ h₃,?_,by rw [e]; module⟩
    rw [h₁,h₂]
    field_simp
  intro w hw w' hw' he
  obtain ⟨_,a₂,a₃⟩ := key w hw
  obtain ⟨_,b₂,b₃⟩ := key w' hw'
  rw [he] at a₂ a₃
  have hn : ‖v-w‖ = ‖v-w'‖ := a₂.trans b₂.symm
  rw [hn] at a₃
  have : v - w = v - w' := a₃.trans b₃.symm
  exact sub_right_injective this

/-- Few partners lead into a small set. -/
theorem struck_small (v : Vel) (σ : Direction) {S : Set Vel} (hS : MeasurableSet S) :
    volume (frank v σ ∩ struck v σ ⁻¹' S) ≤ 16 * volume S := by
  let L (w : Vel) : Vel →L[ℝ] Vel :=
    (1/2:ℝ) • (ContinuousLinearMap.id ℝ Vel - (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val)
  have hL (w : Vel) (hw : w ∈ frank v σ) : ENNReal.ofReal (1/16) ≤ ENNReal.ofReal |(L w).det| := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.1.symm)
    have h₁ : (L w).det = (1/8) * (1 - inner ℝ (‖v-w‖⁻¹ • (v-w)) σ.val) := by
      have h₂ := det_rank_one (‖v-w‖⁻¹ • (v-w)) σ.val
      change LinearMap.det ((1/2:ℝ) • ((ContinuousLinearMap.id ℝ Vel -
        (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val : Vel →L[ℝ] Vel) : Vel →ₗ[ℝ] Vel)) = _
      rw [LinearMap.det_smul]
      change (1/2:ℝ)^(Module.finrank ℝ Vel) * (ContinuousLinearMap.id ℝ Vel -
        (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val).det = _
      rw [h₂,show Module.finrank ℝ Vel = 3 by simp]
      norm_num
    have h₃ : inner ℝ (‖v-w‖⁻¹ • (v-w)) σ.val ≤ 1/2 := by
      rw [real_inner_smul_left,inv_mul_le_iff₀ hk]
      linarith [hw.2]
    rw [h₁,abs_of_nonneg (by linarith)]
    linarith
  have hm : Measurable (struck v σ) := by unfold struck; fun_prop
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (frank_meas v σ)
    (fun w hw => (struck_deriv hw.1 σ).hasFDerivWithinAt) (struck_inj v σ) (S.indicator fun _ => 1)
  have h₁ : (∫⁻ w in struck v σ '' frank v σ, S.indicator (fun _ => 1) w) ≤ volume S := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [lintegral_indicator hS]
    simp
  have h₂ : ENNReal.ofReal (1/16) * volume (frank v σ ∩ struck v σ ⁻¹' S) ≤
      ∫⁻ w in frank v σ, ENNReal.ofReal |(L w).det| * S.indicator (fun _ => 1) (struck v σ w) := by
    have h₃ : volume (frank v σ ∩ struck v σ ⁻¹' S) = ∫⁻ w in frank v σ, S.indicator (fun _ => 1) (struck v σ w) := by
      have e : (fun w => S.indicator (fun _ => (1:ℝ≥0∞)) (struck v σ w)) = (struck v σ ⁻¹' S).indicator fun _ => 1 := rfl
      rw [e,lintegral_indicator (hm hS),lintegral_one,Measure.restrict_apply_univ,
        Measure.restrict_apply (hm hS),inter_comm]
    rw [h₃,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (frank_meas v σ) fun w hw => mul_le_mul_of_nonneg_right (hL w hw) (by positivity)
  have h₄ := h₂.trans (h.symm.trans_le h₁)
  have h₅ : (16:ℝ≥0∞) * ENNReal.ofReal (1/16) = 1 := by
    rw [show (16:ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc _ = 16 * (ENNReal.ofReal (1/16) * volume (frank v σ ∩ struck v σ ⁻¹' S)) := by rw [← mul_assoc,h₅,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)

end Kinetic.Kac.Hard
end
