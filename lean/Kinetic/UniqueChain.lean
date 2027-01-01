module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueRate
public import Kinetic.ApproxKernel
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff Convolution
namespace Kinetic

namespace Unique

open Weak Graze Tail

instance pairHaar : (volume : Measure Pair).IsAddHaarMeasure := by
  change ((volume : Measure Vel).prod (volume : Measure Vel)).IsAddHaarMeasure
  infer_instance

instance pairNeg : (volume : Measure Pair).IsNegInvariant := by
  have h := (Measure.measurePreserving_neg (volume : Measure Vel)).prod (Measure.measurePreserving_neg (volume : Measure Vel))
  exact ⟨h.map_eq⟩

/-- A smooth function of the length with compact support. -/
def dome (x : Vel) : ℝ := Real.smoothTransition (1-‖x‖^2)

theorem dome_smooth : ContDiff ℝ ∞ dome :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
theorem dome_nn (x : Vel) : 0 ≤ dome x := Real.smoothTransition.nonneg _
theorem dome_zero {x : Vel} (h : 1 ≤ ‖x‖) : dome x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])
theorem dome_compact : HasCompactSupport dome :=
  HasCompactSupport.intro (isCompact_closedBall (0:Vel) 1) fun x hx => dome_zero (by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx; exact hx.le)

def domeTwo (y : Pair) : ℝ := dome y.1 * dome y.2

theorem domeTwo_smooth : ContDiff ℝ ∞ domeTwo := (dome_smooth.comp contDiff_fst).mul (dome_smooth.comp contDiff_snd)
theorem domeTwo_nn (y : Pair) : 0 ≤ domeTwo y := mul_nonneg (dome_nn _) (dome_nn _)
theorem domeTwo_zero {y : Pair} (h : 1 ≤ ‖y‖) : domeTwo y = 0 := by
  rw [Prod.norm_def,le_max_iff] at h
  unfold domeTwo
  rcases h with h|h
  · rw [dome_zero h,zero_mul]
  · rw [dome_zero h,mul_zero]
theorem domeTwo_compact : HasCompactSupport domeTwo :=
  HasCompactSupport.intro (isCompact_closedBall (0:Pair) 1) fun x hx => domeTwo_zero (by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx; exact hx.le)

def domeMass : ℝ := ∫ y, domeTwo y

theorem domeMass_pos : 0 < domeMass := by
  refine (domeTwo_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero domeTwo_compact
    domeTwo_nn (x := 0) ?_)
  simp [domeTwo,dome]

/-- The kernel of the mollification of functions of the pair. -/
def unitDome (y : Pair) : ℝ := domeTwo y / domeMass

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def pairKernel (n : ℕ) (y : Pair) : ℝ := (radius n ^ 6)⁻¹ * unitDome ((radius n)⁻¹ • y)

theorem pairKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (pairKernel n) :=
  contDiff_const.mul ((domeTwo_smooth.comp (contDiff_const_smul _)).div_const _)
theorem pairKernel_zero {n : ℕ} {y : Pair} (h : radius n ≤ ‖y‖) : pairKernel n y = 0 := by
  unfold pairKernel unitDome
  rw [domeTwo_zero,zero_div,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (radius_pos n)).le,inv_mul_eq_div,one_le_div (radius_pos n)]
  exact h
theorem pairKernel_compact (n : ℕ) : HasCompactSupport (pairKernel n) :=
  HasCompactSupport.intro (isCompact_closedBall (0:Pair) (radius n)) fun x hx => pairKernel_zero (by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx; exact hx.le)

def pairMol (n : ℕ) (F : Pair → ℝ) : Pair → ℝ := pairKernel n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

theorem pairMol_apply (n : ℕ) (F : Pair → ℝ) (x : Pair) : pairMol n F x = ∫ t, pairKernel n (x-t) * F t := by
  unfold pairMol
  rw [convolution_eq_swap]
  rfl

theorem pair_finrank : Module.finrank ℝ Pair = 6 := by
  rw [Module.finrank_prod,vel_finrank]

theorem pairMol_scale (n : ℕ) (F : Pair → ℝ) (x : Pair) :
    pairMol n F x = ∫ y, unitDome y * F (x - radius n • y) := by
  have hr := radius_pos n
  have h₁ : pairMol n F x = ∫ y, pairKernel n y * F (x-y) := rfl
  have h₂ := Measure.integral_comp_smul (volume : Measure Pair) (fun y => pairKernel n y * F (x-y)) (radius n)
  rw [pair_finrank,abs_of_pos (inv_pos.mpr (pow_pos hr 6)),smul_eq_mul] at h₂
  have h₃ : (∫ y, pairKernel n (radius n • y) * F (x - radius n • y)) =
      (radius n ^ 6)⁻¹ * ∫ y, unitDome y * F (x - radius n • y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [pairKernel]
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    ring
  rw [h₃] at h₂
  rw [h₁]
  exact (mul_left_cancel₀ (inv_pos.mpr (pow_pos hr 6)).ne' h₂).symm

theorem pairMol_L1 {F : Pair → ℝ} (hF : Integrable F) (hm : Measurable F) :
    Tendsto (fun n => ∫ x, |pairMol n F x - F x|) atTop (𝓝 0) := by
  have hi : Integrable unitDome := (domeTwo_smooth.continuous.integrable_of_hasCompactSupport domeTwo_compact).div_const _
  have := approximate_by_rescaling hF hm hi (domeTwo_smooth.continuous.measurable.div_const _)
    (fun x => div_nonneg (domeTwo_nn x) domeMass_pos.le)
    (by unfold unitDome; rw [integral_div]; exact div_self domeMass_pos.ne') (translation_L1 hF)
    (δ := radius) tendsto_one_div_add_atTop_nhds_zero_nat
  refine this.congr fun n => ?_
  simp only [pairMol_scale]

theorem pairMol_smooth (n : ℕ) {F : Pair → ℝ} (hF : LocallyIntegrable F) : ContDiff ℝ ∞ (pairMol n F) :=
  (pairKernel_compact n).contDiff_convolution_left _ (pairKernel_smooth n) hF

theorem pairMol_int (n : ℕ) {F : Pair → ℝ} (hF : Integrable F) : Integrable (pairMol n F) :=
  ((pairKernel_smooth n).continuous.integrable_of_hasCompactSupport (pairKernel_compact n)).integrable_convolution _ hF

theorem pairKernel_radial (n : ℕ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : pairKernel n (c,l) = pairKernel n (c,k) := by
  unfold pairKernel unitDome domeTwo dome
  simp only [Prod.smul_mk,norm_smul,h]

theorem radial_flat {F : Pair → ℝ} (hF : Differentiable ℝ F) (h : ∀ c k l : Vel, ‖l‖ = ‖k‖ → F (c,l) = F (c,k))
    (z : Pair) (i : Fin 3) : rotationD F z i = 0 := by
  obtain ⟨R,hR,hd,_⟩ := tangent_rotations i
  have h₁ := rotation_derivative hF i R hR hd z
  have he : (fun t => F (z.1,R t z.2)) = fun _ => F (z.1,z.2) := by
    funext t
    exact h _ _ _ ((R t).norm_map _)
  rw [he] at h₁
  exact h₁.unique (hasDerivAt_const _ _)

/-- The mollification commutes with the rotations of the relative velocity. -/
theorem pairMol_rotation {u : Density} {G : VectorField} (hu : Integrable (binaryDensity u))
    (hG : AngularGradient u G) (n : ℕ) (z : Pair) (hz : Metric.closedBall z (radius n) ⊆ offAxis) (i : Fin 3) :
    rotationD (pairMol n (binaryDensity u)) z i = ∫ x, pairKernel n (z-x) * G x i := by
  have hK := pairKernel_smooth n
  have hd := (pairKernel_compact n).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    (hK.of_le (by simp)) hu.locallyIntegrable z (μ := volume)
  have hf : fderiv ℝ (pairMol n (binaryDensity u)) z = _ := hd.fderiv
  have hdc : Continuous (fderiv ℝ (pairKernel n)) := hK.continuous_fderiv (by simp)
  have hds : HasCompactSupport (fderiv ℝ (pairKernel n)) := (pairKernel_compact n).fderiv ℝ
  change fderiv ℝ (pairMol n (binaryDensity u)) z (0,tangent i z.2) = _
  rw [hf,convolution_eq_swap]
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Pair)
      (fderiv ℝ (pairKernel n) (z-t)) (binaryDensity u t)) := by
    have := hds.convolutionExists_left (μ := volume)
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Pair) hdc hu.locallyIntegrable z
    exact this.integrable_swap
  rw [ContinuousLinearMap.integral_apply hint]
  let ψ (t : Pair) := pairKernel n (z-t)
  have hψ : ContDiff ℝ ∞ ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψs : tsupport ψ ⊆ Metric.closedBall z (radius n) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm']
    by_contra hn
    exact hx (pairKernel_zero (not_le.mp hn).le)
  have hψc : HasCompactSupport ψ := (isCompact_closedBall z (radius n)).of_isClosed_subset (isClosed_tsupport _) hψs
  have hψd (t : Pair) : rotationD ψ t i = -fderiv ℝ (pairKernel n) (z-t) (0,tangent i z.2) := by
    have h₁ : HasFDerivAt (fun t : Pair => z-t) (-ContinuousLinearMap.id ℝ Pair) t :=
      (hasFDerivAt_id t).const_sub z
    have h₂ := ((hK.differentiable (by simp)) (z-t)).hasFDerivAt.comp t h₁
    have h₃ : rotationD ψ t i = -fderiv ℝ (pairKernel n) (z-t) (0,tangent i t.2) := by
      change fderiv ℝ ψ t (0,tangent i t.2) = _
      rw [show fderiv ℝ ψ t = _ from h₂.fderiv]
      simp
    have h₄ := radial_flat (hK.differentiable (by simp)) (pairKernel_radial n) (z-t) i
    change fderiv ℝ (pairKernel n) (z-t) (0,tangent i (z-t).2) = 0 at h₄
    have h₅ : tangent i (z-t).2 = tangent i z.2 - tangent i t.2 := by
      change tangentMap i (z.2-t.2) = tangentMap i z.2 - tangentMap i t.2
      exact map_sub _ _ _
    have h₆ : ((0:Vel),tangent i (z-t).2) = (0,tangent i z.2) - (0,tangent i t.2) := by rw [h₅]; simp
    rw [h₆,map_sub,sub_eq_zero] at h₄
    rw [h₃,h₄]
  have hw := hG.2.2 ψ hψ hψc (hψs.trans hz) i
  have e₁ : (∫ x, pairKernel n (z-x) * G x i) = ∫ x, G x i * ψ x := integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  rw [e₁,hw,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hψd]
  change _ = -(binaryDensity u t * _)
  simp [ContinuousLinearMap.precompL_apply]
  ring

/-- The rotations preserve the volume, and so the integral of an angular derivative is zero. -/
theorem rotation_total {ψ : Pair → ℝ} (h : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (i : Fin 3) :
    (∫ z, rotationD ψ z i) = 0 := by
  have line (e : Vel) (j : Fin 3) (hej : e j = 0) : Integrable (fun z : Pair => z.2 j * fderiv ℝ ψ z (0,e)) ∧
      (∫ z : Pair, z.2 j * fderiv ℝ ψ z (0,e)) = 0 := by
    let L : Pair →L[ℝ] ℝ := (EuclideanSpace.proj j : Vel →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Vel Vel)
    have hLc : Continuous fun z : Pair => z.2 j := L.continuous
    have hdc : Continuous fun z => fderiv ℝ ψ z (0,e) := (h.continuous_fderiv (by simp)).clm_apply continuous_const
    have hds : HasCompactSupport fun z => fderiv ℝ ψ z (0,e) := (hs.fderiv ℝ).comp_left (g := fun L : Pair →L[ℝ] ℝ => L (0,e)) rfl
    have i₁ : Integrable (fun z : Pair => z.2 j * fderiv ℝ ψ z (0,e)) :=
      (hLc.mul hdc).integrable_of_hasCompactSupport hds.mul_left
    refine ⟨i₁,?_⟩
    have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure Pair))
      (f := fun z : Pair => z.2 j) (f' := fun _ => 0) (g := ψ) (g' := fun z => fderiv ℝ ψ z (0,e)) (v := (0,e))
      (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) i₁
      ((hLc.mul h.continuous).integrable_of_hasCompactSupport hs.mul_left) (fun z _ => by
        have h₁ := (L.hasFDerivAt (x := z)).hasLineDerivAt (0,e)
        have h₂ : L (0,e) = 0 := hej
        rw [h₂] at h₁
        exact h₁) (fun z _ => ((h.differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt (0,e))
    simpa using this
  have hsplit (a b : Fin 3) (ea eb : Vel) (ha : eb a = 0) (hb : ea b = 0)
      (ht : ∀ k : Vel, tangent i k = k a • eb - k b • ea) : (∫ z, rotationD ψ z i) = 0 := by
    obtain ⟨i₁,e₁⟩ := line eb a ha
    obtain ⟨i₂,e₂⟩ := line ea b hb
    have he (z : Pair) : rotationD ψ z i = z.2 a * fderiv ℝ ψ z (0,eb) - z.2 b * fderiv ℝ ψ z (0,ea) := by
      change fderiv ℝ ψ z (0,tangent i z.2) = _
      have : ((0:Vel),tangent i z.2) = z.2 a • ((0:Vel),eb) - z.2 b • ((0:Vel),ea) := by
        rw [ht]
        simp
      rw [this,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp_rw [he]
    rw [integral_sub i₁ i₂,e₁,e₂,sub_zero]
  fin_cases i
  · refine hsplit 1 2 !₂[0,1,0] !₂[0,0,1] (by simp) (by simp) fun k => ?_
    ext j
    fin_cases j <;> simp [tangent]
  · refine hsplit 2 0 !₂[0,0,1] !₂[1,0,0] (by simp) (by simp) fun k => ?_
    ext j
    fin_cases j <;> simp [tangent]
  · refine hsplit 0 1 !₂[1,0,0] !₂[0,1,0] (by simp) (by simp) fun k => ?_
    ext j
    fin_cases j <;> simp [tangent]

/-- Integration by parts on the spheres. -/
theorem rotation_parts {V : Pair → ℝ} (hV : ContDiff ℝ ∞ V) {J : Fin 3 → Pair → ℝ} (hJ : OffTest J) :
    (∫ z, ∑ i, rotationD V z i * J i z) = -∫ z, V z * divX J z := by
  have hprod (i : Fin 3) (z : Pair) : rotationD (fun p => V p * J i p) z i =
      rotationD V z i * J i z + V z * rotationD (J i) z i := by
    have h₁ := ((hV.differentiable (by simp)) z).hasFDerivAt.mul (((hJ.smooth i).differentiable (by simp)) z).hasFDerivAt
    change fderiv ℝ (V * J i) z (0,tangent i z.2) = fderiv ℝ V z (0,tangent i z.2) * J i z + V z * fderiv ℝ (J i) z (0,tangent i z.2)
    rw [h₁.fderiv]
    simp
    ring
  have h₀ (i : Fin 3) := rotation_total (hV.mul (hJ.smooth i)) (hJ.compact i).mul_left i
  have i₁ (i : Fin 3) : Integrable (fun z => rotationD V z i * J i z) :=
    ((rotationD_cont hV i).mul (hJ.smooth i).continuous).integrable_of_hasCompactSupport (hJ.compact i).mul_left
  have i₂ (i : Fin 3) : Integrable (fun z => V z * rotationD (J i) z i) :=
    (hV.continuous.mul (rotationD_cont (hJ.smooth i) i)).integrable_of_hasCompactSupport (rotationD_compact (hJ.compact i) i).mul_left
  have e (i : Fin 3) : (∫ z, rotationD V z i * J i z) = -∫ z, V z * rotationD (J i) z i := by
    have h₁ : (∫ z, rotationD (fun p => V p * J i p) z i) = 0 := h₀ i
    simp_rw [hprod] at h₁
    rw [integral_add (i₁ i) (i₂ i)] at h₁
    linarith
  rw [integral_finsetSum _ fun i _ => i₁ i,Finset.sum_congr rfl fun i _ => e i,Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => i₂ i]
  simp only [divX,Finset.mul_sum]

end Unique

end Kinetic
end
