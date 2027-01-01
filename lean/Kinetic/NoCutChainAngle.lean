module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SpinSystem
public import Kinetic.Mixture
public import Kinetic.FoldCosts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Link

attribute [local instance] frame_topological

/-- Folding keeps a finite moment of the angle. -/
theorem folded_moment {b : ℝ → ℝ} (hb : Angular b) {κ : ℝ} (h0 : 0 ≤ κ) (h : angularMoment b κ < ⊤) :
    angularMoment (folded b) κ < ⊤ := by
  let F (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (b θ * θ ^ κ * Real.sin θ / 2)
  have hFm : Measurable F :=
    (((hb.1.mul (measurable_id.pow_const κ)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  have hrefl : (∫⁻ θ in Ioo (0:ℝ) Real.pi, F (Real.pi-θ)) = ∫⁻ θ in Ioo (0:ℝ) Real.pi, F θ := by
    rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self ((Ioo (0:ℝ) Real.pi).indicator F) Real.pi]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Ioo (0:ℝ) Real.pi
    · have hr : Real.pi-θ ∈ Ioo (0:ℝ) Real.pi := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
      rw [indicator_of_mem hθ,indicator_of_mem hr]
    · have hr : Real.pi-θ ∉ Ioo (0:ℝ) Real.pi := fun hr => hθ ⟨by linarith [hr.2],by linarith [hr.1]⟩
      rw [indicator_of_notMem hθ,indicator_of_notMem hr]
  have hle : angularMoment (folded b) κ ≤ ∫⁻ θ in Ioo (0:ℝ) Real.pi, (F θ + F (Real.pi-θ)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
    have hr : Real.pi-θ ∈ Ioo (0:ℝ) Real.pi := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
    have b₁ := hb.2.1 θ hθ
    have b₂ := hb.2.1 _ hr
    have hs : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    have p₁ : 0 ≤ θ ^ κ := Real.rpow_nonneg hθ.1.le _
    have p₂ : 0 ≤ (Real.pi-θ) ^ κ := Real.rpow_nonneg hr.1.le _
    have hs' : Real.sin (Real.pi-θ) = Real.sin θ := Real.sin_pi_sub θ
    have n₁ : 0 ≤ b θ * θ ^ κ * Real.sin θ / 2 := by positivity
    have n₂ : 0 ≤ b (Real.pi-θ) * (Real.pi-θ) ^ κ * Real.sin (Real.pi-θ) / 2 := by rw [hs']; positivity
    simp only [F]
    rw [← ENNReal.ofReal_add n₁ n₂]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold folded
    by_cases hh : θ ≤ Real.pi/2
    · rw [if_pos hh,hs']
      have h₁ : θ ^ κ ≤ (Real.pi-θ) ^ κ := Real.rpow_le_rpow hθ.1.le (by linarith) h0
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ b₂) hs
      have e : (b θ + b (Real.pi-θ)) * θ ^ κ * Real.sin θ / 2 = b θ * θ ^ κ * Real.sin θ / 2 + b (Real.pi-θ) * θ ^ κ * Real.sin θ / 2 := by ring
      rw [e]
      linarith
    · rw [if_neg hh]
      simp only [zero_mul,zero_div]
      exact add_nonneg n₁ n₂
  refine hle.trans_lt ?_
  rw [lintegral_add_left hFm,hrefl]
  exact ENNReal.add_lt_top.mpr ⟨h,h⟩

/-- The mixture of rotations has the same finite moments as the angular function. -/
theorem spin_moment {c : ℝ → ℝ} (hc : Angular c) (A : AngleFactor c) {μ : Measure ℝ} (hm : AngularMixture A.base μ)
    {κ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (h : angularMoment c κ < ⊤) :
    (∫⁻ r, ENNReal.ofReal (spinAngle r ^ κ) ∂spinLaw μ) < ⊤ := by
  letI := hm.finite
  have hπ := Real.pi_pos
  have hκ : 0 ≤ κ/2 := by positivity
  have hg : Measurable fun p : ℝ => ENNReal.ofReal (p ^ (κ/2)) := (measurable_id.pow_const _).ennreal_ofReal
  -- one factor of the product
  have h₁ : (∫⁻ r, ENNReal.ofReal (spinAngle r ^ κ) ∂spinLaw μ) = ∫⁻ q, ENNReal.ofReal (deflectionAngle q ^ κ) ∂μ := by
    have hmm : Measurable (fun r : Spin => ENNReal.ofReal (spinAngle r ^ κ)) :=
      ((deflectionAngle_meas.comp measurable_fst).pow_const _).ennreal_ofReal
    unfold spinLaw
    rw [lintegral_prod _ hmm.aemeasurable]
    simp [spinAngle]
  -- the angle in terms of the mean deflection
  let C := Real.pi ^ κ * (3/2)
  have hC : 0 ≤ C := by have := Real.rpow_nonneg hπ.le κ; positivity
  have h₃ : (∫⁻ q, ENNReal.ofReal (deflectionAngle q ^ κ) ∂μ) ≤
      ENNReal.ofReal C * ∫⁻ q, deflectionIntegral (fun p => ENNReal.ofReal (p ^ (κ/2))) q ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hm.support.mono fun q hq => ?_)
    have ht := deflectionAngle_mem hq
    have hq0 : 0 ≤ q ^ (κ/2) := Real.rpow_nonneg hq.1.le _
    have a₁ : deflectionAngle q ^ κ ≤ Real.pi ^ κ * q ^ (κ/2) := by
      have e₁ : deflectionAngle q ^ κ = (deflectionAngle q ^ 2) ^ (κ/2) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul ht.1.le]
        congr 1
        push_cast
        ring
      have e₂ : Real.pi ^ κ * q ^ (κ/2) = (Real.pi^2*q) ^ (κ/2) := by
        rw [Real.mul_rpow (sq_nonneg _) hq.1.le,← Real.rpow_natCast,← Real.rpow_mul hπ.le]
        congr 2
        push_cast
        ring
      rw [e₁,e₂]
      exact Real.rpow_le_rpow (sq_nonneg _) (angle_upper_sq hq) hκ
    have a₂ : ENNReal.ofReal ((2/3:ℝ) * q ^ (κ/2)) ≤ deflectionIntegral (fun p => ENNReal.ofReal (p ^ (κ/2))) q := by
      rw [← mean_deflection hq0]
      unfold deflectionIntegral
      refine ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_Ioo fun u hu => ENNReal.ofReal_le_ofReal ?_) _
      have hu2 : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
      have hu3 : 1-u^2 ≤ 1 := by linarith [sq_nonneg u]
      rw [Real.mul_rpow hq.1.le hu2]
      refine mul_le_mul_of_nonneg_left ?_ hq0
      rcases hu2.eq_or_lt with hz | hz
      · rw [← hz]
        exact Real.rpow_nonneg le_rfl _
      · conv_lhs => rw [← Real.rpow_one (1-u^2)]
        exact Real.rpow_le_rpow_of_exponent_ge hz hu3 (by linarith)
    refine le_trans ?_ (mul_le_mul_right a₂ _)
    rw [← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal (a₁.trans (le_of_eq ?_))
    simp only [C]
    ring
  rw [h₁]
  refine h₃.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [← hm.projects _ hg]
  -- back to the angle
  let β (θ : ℝ) : ℝ := A.base θ * θ ^ κ / θ^2
  have hβm : Measurable β := (A.good.meas.mul (measurable_id.pow_const κ)).div (measurable_id.pow_const 2)
  have hβ0 (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : 0 ≤ β θ :=
    div_nonneg (mul_nonneg (A.good.nonneg θ) (Real.rpow_nonneg hθ.1.le _)) (sq_nonneg _)
  have h₄ : (∫⁻ p in Ioo (0:ℝ) 1, baseDeflection A.base p * ENNReal.ofReal (p ^ (κ/2))) ≤
      ∫⁻ p in Ioo (0:ℝ) 1, ENNReal.ofReal (β (Real.arccos (1-2*p)) * Real.arccos (1-2*p)^2) := by
    refine setLIntegral_mono' measurableSet_Ioo fun p hp => ?_
    have ht := deflectionAngle_mem hp
    change ENNReal.ofReal (A.base (deflectionAngle p)) * _ ≤ ENNReal.ofReal (β (deflectionAngle p) * deflectionAngle p^2)
    rw [← ENNReal.ofReal_mul (A.good.nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : β (deflectionAngle p) * deflectionAngle p^2 = A.base (deflectionAngle p) * deflectionAngle p ^ κ := by
      simp only [β]
      exact div_mul_cancel₀ _ (pow_pos ht.1 2).ne'
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (A.good.nonneg _)
    have e₁ : deflectionAngle p ^ κ = (deflectionAngle p ^ 2) ^ (κ/2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.1.le]
      congr 1
      push_cast
      ring
    rw [e₁]
    exact Real.rpow_le_rpow hp.1.le (by linarith [deflectionAngle_sq hp,hp.1]) hκ
  refine h₄.trans_lt ?_
  rw [angular_moment_change hβm hβ0]
  have hbd : ENNReal.ofReal A.bound < ⊤ := ENNReal.ofReal_lt_top
  have hb0 : 0 ≤ A.bound := zero_le_one.trans A.one_le
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hbd h)
  unfold angularMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
  rw [← ENNReal.ofReal_mul hb0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hp : 0 ≤ θ ^ κ := Real.rpow_nonneg hθ.1.le _
  have hbase : A.base θ ≤ A.bound * c θ := by
    have h₅ := A.eqn θ hθ
    rw [max_eq_right (hc.2.1 θ hθ)] at h₅
    rw [← h₅]
    have h₆ := mul_le_mul_of_nonneg_left (A.lower θ) (A.good.nonneg θ)
    linarith
  have hθ2 : θ^2 ≠ 0 := (pow_pos hθ.1 2).ne'
  have h₇ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbase hp) hs
  have e : β θ * θ ^ (2:ℝ) = A.base θ * θ ^ κ := by
    rw [Real.rpow_two]
    exact div_mul_cancel₀ _ hθ2
  rw [e]
  linarith

end Kinetic.NoCut.Link
end
