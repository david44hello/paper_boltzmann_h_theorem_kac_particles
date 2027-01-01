module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueLandauGain
public import Kinetic.UniqueGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

/-- Smooth functions whose first two derivatives grow at most like a power. -/
structure Rise (φ : Density) (B : ℝ) (κ : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nn : 0 ≤ B
  der : ∀ v, ‖fderiv ℝ φ v‖ ≤ B*(1+‖v‖)^κ
  two : ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ B*(1+‖v‖)^κ

/-- A smooth function of compact support that is one near the origin. -/
def plateau : ContDiffBump (0 : Vel) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The function near the origin, and its value at the origin far away. -/
def cutAt (r : ℝ) (φ : Density) (v : Vel) : ℝ := φ 0 + plateau (r⁻¹ • v) * (φ v - φ 0)

variable {φ : Density} {B r : ℝ} {κ : ℕ}

theorem cutAt_in (hr : 0 < r) {v : Vel} (h : ‖v‖ ≤ r) : cutAt r φ v = φ v := by
  have h₁ : plateau (r⁻¹ • v) = 1 := plateau.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_eq_div]
    exact (div_le_one hr).mpr h)
  rw [cutAt,h₁]
  ring

theorem cutAt_out (hr : 0 < r) {v : Vel} (h : 2*r ≤ ‖v‖) : cutAt r φ v = φ 0 := by
  have h₁ : plateau (r⁻¹ • v) = 0 := plateau.zero_of_le_dist (by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_eq_div]
    exact (le_div_iff₀ hr).mpr h)
  rw [cutAt,h₁]
  ring

/-- The values of the cut function lie between two values of the function. -/
theorem cutAt_mix (r : ℝ) (φ : Density) (v : Vel) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ cutAt r φ v = (1-s)*φ 0 + s*φ v :=
  ⟨plateau (r⁻¹ • v),plateau.nonneg,plateau.le_one,by unfold cutAt; ring⟩

theorem plateau_bounds : ∃ D, 1 ≤ D ∧ (∀ v, ‖fderiv ℝ plateau v‖ ≤ D) ∧ (∀ v, ‖fderiv ℝ (fderiv ℝ plateau) v‖ ≤ D) := by
  obtain ⟨D,hD⟩ := Mild.of_test (φ := plateau) ⟨plateau.contDiff,plateau.hasCompactSupport⟩
  refine ⟨max D 1,le_max_right _ _,fun v => (hD.der v).trans (le_max_left _ _),fun v => ?_⟩
  have h₁ : LipschitzWith ⟨D,hD.nn⟩ (fderiv ℝ plateau) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,dist_eq_norm]
    exact hD.lip x y
  exact (norm_fderiv_le_of_lipschitz ℝ h₁).trans (le_max_left _ _)

theorem Rise.diff (h : Rise φ B κ) (v : Vel) : |φ v - φ 0| ≤ B*(1+‖v‖)^κ*‖v‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (s := Metric.closedBall (0:Vel) ‖v‖)
    (C := B*(1+‖v‖)^κ) (fun x _ => (h.smooth.differentiable (by simp)) x) (fun x hx => by
      rw [Metric.mem_closedBall,dist_zero_right] at hx
      refine (h.der x).trans (mul_le_mul_of_nonneg_left ?_ h.nn)
      exact pow_le_pow_left₀ (by positivity) (by linarith) κ) (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg v)) (y := v) (by rw [Metric.mem_closedBall,dist_zero_right])
  rwa [sub_zero,Real.norm_eq_abs] at this

theorem mild_of_two {ψ : Density} {A : ℝ} (hs : ContDiff ℝ ∞ ψ) (h₁ : ∀ v, ‖fderiv ℝ ψ v‖ ≤ A)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ ψ) v‖ ≤ A) : Mild ψ A := by
  refine ⟨hs,(norm_nonneg _).trans (h₁ 0),h₁,fun x y => ?_⟩
  have h₃ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hs.fderiv_right (by simp)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun x _ => (h₃.differentiable (by simp)) x) (fun x _ => h₂ x) convex_univ (mem_univ _) (mem_univ _)

theorem cutAt_smooth (hs : ContDiff ℝ ∞ φ) (r : ℝ) : ContDiff ℝ ∞ (cutAt r φ) :=
  contDiff_const.add ((plateau.contDiff.comp (contDiff_const_smul r⁻¹)).mul (hs.sub contDiff_const))

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem zero_op {L : E →L[ℝ] F} (h : L = 0) : ‖L‖ = 0 := by rw [h,norm_zero]

theorem scaled_deriv {a : E → F} (c : ℝ) (v : E) (ha : DifferentiableAt ℝ a (c • v)) :
    ∃ L : E →L[ℝ] F, HasFDerivAt (fun v => c • a (c • v)) L v ∧ ‖L‖ ≤ |c| * |c| * ‖fderiv ℝ a (c • v)‖ := by
  have a₁ : HasFDerivAt (fun v : E => c • v) (c • ContinuousLinearMap.id ℝ E) v := (hasFDerivAt_id v).const_smul c
  refine ⟨_,(ha.hasFDerivAt.comp v a₁).const_smul c,?_⟩
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (abs_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

theorem product_deriv {η ψ : E → ℝ} {a b : E → F} {η' ψ' : E →L[ℝ] ℝ} {a' b' : E →L[ℝ] F} {v : E}
    (h₁ : HasFDerivAt η η' v) (h₂ : HasFDerivAt ψ ψ' v) (h₃ : HasFDerivAt a a' v) (h₄ : HasFDerivAt b b' v) :
    ‖fderiv ℝ (fun v => η v • a v + ψ v • b v) v‖ ≤ (‖η v‖ * ‖a'‖ + ‖η'‖ * ‖a v‖) + (‖ψ v‖ * ‖b'‖ + ‖ψ'‖ * ‖b v‖) := by
  have h := ((h₁.smul h₃).add (h₂.smul h₄)).fderiv
  have e : fderiv ℝ (fun v => η v • a v + ψ v • b v) v = _ := h
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans (le_of_eq ?_))
  rw [norm_smul,norm_smul,ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply]

end

/-- The cut keeps the growth of the derivatives, and the result has bounded derivatives. -/
theorem rise_cut : ∃ D, 1 ≤ D ∧ ∀ (φ : Density) (B : ℝ) (κ : ℕ), Rise φ B κ → ∀ r ≥ 1,
    Rise (cutAt r φ) (D*B) κ ∧ Mild (cutAt r φ) (D*B*(1+2*r)^κ) := by
  obtain ⟨D₀,hD₀,d₁,d₂⟩ := plateau_bounds
  refine ⟨1+4*D₀,by linarith,fun φ B κ h r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hB := h.nn
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr0
  have hinv1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hs := cutAt_smooth h.smooth r
  let η (v : Vel) : ℝ := plateau (r⁻¹ • v)
  let ψ (v : Vel) : ℝ := φ v - φ 0
  have hχ : ContDiff ℝ ∞ (plateau : Vel → ℝ) := plateau.contDiff
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ (plateau : Vel → ℝ)) := hχ.fderiv_right (by simp)
  have hφ' : ContDiff ℝ ∞ (fderiv ℝ φ) := h.smooth.fderiv_right (by simp)
  have a₁ (v : Vel) : HasFDerivAt (fun v : Vel => r⁻¹ • v) (r⁻¹ • ContinuousLinearMap.id ℝ Vel) v :=
    (hasFDerivAt_id v).const_smul r⁻¹
  have hη (v : Vel) : HasFDerivAt η (r⁻¹ • fderiv ℝ plateau (r⁻¹ • v)) v := by
    have := ((hχ.differentiable (by simp)) (r⁻¹ • v)).hasFDerivAt.comp v (a₁ v)
    refine this.congr_fderiv ?_
    ext x
    simp
  have hη' (v : Vel) : ∃ L : Vel →L[ℝ] (Vel →L[ℝ] ℝ), HasFDerivAt (fun v => r⁻¹ • fderiv ℝ plateau (r⁻¹ • v)) L v ∧
      ‖L‖ ≤ r⁻¹*r⁻¹*‖fderiv ℝ (fderiv ℝ plateau) (r⁻¹ • v)‖ := by
    obtain ⟨L,h₁,h₂⟩ := scaled_deriv r⁻¹ v ((hχ'.differentiable (by simp)) (r⁻¹ • v))
    rw [abs_of_pos hinv] at h₂
    exact ⟨L,h₁,h₂⟩
  have hψ (v : Vel) : HasFDerivAt ψ (fderiv ℝ φ v) v := ((h.smooth.differentiable (by simp)) v).hasFDerivAt.sub_const _
  -- far away the derivatives of the cut are zero
  have z₁ (v : Vel) (hv : 2*r < ‖v‖) : fderiv ℝ plateau (r⁻¹ • v) = 0 ∧ fderiv ℝ (fderiv ℝ plateau) (r⁻¹ • v) = 0 := by
    have h₁ : r⁻¹ • v ∉ tsupport (plateau : Vel → ℝ) := by
      rw [plateau.tsupport_eq,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hinv.le,inv_mul_eq_div,
        div_le_iff₀ hr0]
      exact not_le.mpr hv
    have h₂ : r⁻¹ • v ∉ tsupport (fderiv ℝ (plateau : Vel → ℝ)) := fun hm => h₁ (tsupport_fderiv_subset ℝ hm)
    exact ⟨image_eq_zero_of_notMem_tsupport h₂,image_eq_zero_of_notMem_tsupport fun hm => h₂ (tsupport_fderiv_subset ℝ hm)⟩
  have b₁ (v : Vel) : r⁻¹*‖fderiv ℝ plateau (r⁻¹ • v)‖*‖v‖ ≤ 2*D₀ := by
    rcases le_or_gt ‖v‖ (2*r) with hv|hv
    · have e : r⁻¹*‖v‖ ≤ 2 := by rw [inv_mul_eq_div,div_le_iff₀ hr0]; exact hv
      calc _ = (r⁻¹*‖v‖)*‖fderiv ℝ plateau (r⁻¹ • v)‖ := by ring
        _ ≤ 2*D₀ := mul_le_mul e (d₁ _) (norm_nonneg _) (by norm_num)
    · rw [(z₁ v hv).1,norm_zero,mul_zero,zero_mul]
      positivity
  have b₂ (v : Vel) : r⁻¹*r⁻¹*‖fderiv ℝ (fderiv ℝ plateau) (r⁻¹ • v)‖*‖v‖ ≤ 2*D₀ := by
    rcases le_or_gt ‖v‖ (2*r) with hv|hv
    · have e : r⁻¹*‖v‖ ≤ 2 := by rw [inv_mul_eq_div,div_le_iff₀ hr0]; exact hv
      have e' : r⁻¹*(r⁻¹*‖v‖) ≤ 1*2 := mul_le_mul hinv1 e (by positivity) (by norm_num)
      calc _ = (r⁻¹*(r⁻¹*‖v‖))*‖fderiv ℝ (fderiv ℝ plateau) (r⁻¹ • v)‖ := by ring
        _ ≤ (1*2)*D₀ := mul_le_mul e' (d₂ _) (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
        _ = _ := by ring
    · rw [zero_op (z₁ v hv).2,mul_zero,zero_mul]
      positivity
  have hη01 (v : Vel) : ‖η v‖ ≤ 1 := by rw [Real.norm_of_nonneg plateau.nonneg]; exact plateau.le_one
  have hd (v : Vel) : HasFDerivAt (cutAt r φ) (η v • fderiv ℝ φ v + ψ v • (r⁻¹ • fderiv ℝ plateau (r⁻¹ • v))) v :=
    ((hη v).mul (hψ v)).const_add (φ 0)
  have hfd : fderiv ℝ (cutAt r φ) = fun v => η v • fderiv ℝ φ v + ψ v • (r⁻¹ • fderiv ℝ plateau (r⁻¹ • v)) :=
    funext fun v => (hd v).fderiv
  have hdiff (v : Vel) : ‖ψ v‖ ≤ B*(1+‖v‖)^κ*‖v‖ := h.diff v
  have hP (v : Vel) : 0 ≤ B*(1+‖v‖)^κ := by positivity
  have c₁ (v : Vel) : ‖fderiv ℝ (cutAt r φ) v‖ ≤ (1+4*D₀)*B*(1+‖v‖)^κ := by
    rw [hfd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hinv.le]
    have h₁ := mul_le_mul (hη01 v) (h.der v) (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul_of_nonneg_right (hdiff v) (by positivity : 0 ≤ r⁻¹*‖fderiv ℝ plateau (r⁻¹ • v)‖)
    have h₃ := mul_le_mul_of_nonneg_left (b₁ v) (hP v)
    have h₄ : 0 ≤ D₀*(B*(1+‖v‖)^κ) := by positivity
    linarith
  have c₂ (v : Vel) : ‖fderiv ℝ (fderiv ℝ (cutAt r φ)) v‖ ≤ (1+4*D₀)*B*(1+‖v‖)^κ := by
    obtain ⟨L,hL,hLn⟩ := hη' v
    rw [hfd]
    refine (product_deriv (hη v) (hψ v) ((hφ'.differentiable (by simp)) v).hasFDerivAt hL).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hinv.le]
    have g₁ := mul_le_mul (hη01 v) (h.two v) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    have g₀ : r⁻¹*‖fderiv ℝ plateau (r⁻¹ • v)‖ ≤ 1*D₀ := mul_le_mul hinv1 (d₁ _) (norm_nonneg _) zero_le_one
    have g₂ := mul_le_mul g₀ (h.der v) (norm_nonneg _) (by positivity)
    have g₃ := mul_le_mul (hdiff v) hLn (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
    have g₄ := mul_le_mul_of_nonneg_left (b₂ v) (hP v)
    linarith
  refine ⟨⟨hs,by positivity,c₁,c₂⟩,?_⟩
  -- the derivatives vanish outside a ball
  have out (v : Vel) (hv : 2*r < ‖v‖) : cutAt r φ =ᶠ[𝓝 v] fun _ => φ 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hv)] with w hw
    exact cutAt_out hr0 hw.le
  have hA : 0 ≤ (1+4*D₀)*B := by positivity
  have inb (v : Vel) (hv : ‖v‖ ≤ 2*r) : (1+4*D₀)*B*(1+‖v‖)^κ ≤ (1+4*D₀)*B*(1+2*r)^κ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) κ) hA
  refine mild_of_two hs (fun v => ?_) fun v => ?_
  · rcases le_or_gt ‖v‖ (2*r) with hv|hv
    · exact (c₁ v).trans (inb v hv)
    · rw [(out v hv).fderiv_eq,fderiv_const_apply,norm_zero]
      positivity
  · rcases le_or_gt ‖v‖ (2*r) with hv|hv
    · exact (c₂ v).trans (inb v hv)
    · have h₁ : fderiv ℝ (cutAt r φ) =ᶠ[𝓝 v] fun _ => 0 := by
        refine (out v hv).fderiv.trans (Eventually.of_forall fun w => ?_)
        exact fderiv_const_apply _
      rw [zero_op (h₁.fderiv_eq.trans (fderiv_const_apply _))]
      positivity

/-- The size of a pair. -/
def size (z : Pair) : ℝ := 1+‖z.1‖+‖z.2‖

theorem size_one (z : Pair) : 1 ≤ size z := by unfold size; linarith [norm_nonneg z.1,norm_nonneg z.2]

theorem half_norm (k : Vel) : ‖(1/2:ℝ) • k‖ = ‖k‖/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  ring

/-- At one pair a function of growing derivatives may be replaced by one with bounded derivatives. -/
theorem rise_pair (κ : ℕ) : ∃ D, 1 ≤ D ∧ ∀ (φ : Density) (B : ℝ), Rise φ B κ → ∀ z : Pair, ∃ ψ : Density,
    Mild ψ (D*B*size z^κ) ∧ ∀ v, ‖v‖ ≤ size z → ψ v = φ v := by
  obtain ⟨D,hD,h⟩ := rise_cut
  refine ⟨D*3^κ,one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num)),fun φ B hφ z => ?_⟩
  have hs := size_one z
  refine ⟨cutAt (size z) φ,(h φ B κ hφ _ hs).2.mono ?_,fun v hv => cutAt_in (by linarith) hv⟩
  have h₁ : (1+2*size z)^κ ≤ (3*size z)^κ := pow_le_pow_left₀ (by linarith) (by linarith) κ
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by linarith : 0 ≤ D) hφ.nn)
  rw [mul_pow] at h₂
  exact h₂.trans (le_of_eq (by ring))

theorem jump_local {ψ : Density} {z : Collision} (h : ∀ v, ‖v‖ ≤ size z.1 → ψ v = φ v) : jump ψ z = jump φ z := by
  have hk : ‖(1/2:ℝ) • ‖z.1.2‖ • z.2.val‖ = ‖z.1.2‖/2 := by rw [half_norm,norm_direction_scaled]
  have hk' := half_norm z.1.2
  have n₁ := norm_nonneg z.1.2
  unfold jump pairTest
  rw [h _ ((norm_add_le _ _).trans (by rw [hk]; unfold size; linarith)),
    h _ ((norm_sub_le _ _).trans (by rw [hk]; unfold size; linarith)),
    h _ ((norm_add_le _ _).trans (by rw [hk']; unfold size; linarith)),
    h _ ((norm_sub_le _ _).trans (by rw [hk']; unfold size; linarith))]

/-- The derivatives at the two velocities of a pair agree too. -/
theorem germ_local {ψ : Density} {z : Pair} (h : ∀ v, ‖v‖ ≤ size z → ψ v = φ v) :
    ψ =ᶠ[𝓝 (z.1 + (1/2:ℝ) • z.2)] φ ∧ ψ =ᶠ[𝓝 (z.1 - (1/2:ℝ) • z.2)] φ := by
  have key (v : Vel) (hv : ‖v‖ < size z) : ψ =ᶠ[𝓝 v] φ := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with w hw
    exact h w hw.le
  have hk' := half_norm z.2
  have n₁ := norm_nonneg z.2
  exact ⟨key _ ((norm_add_le _ _).trans_lt (by rw [hk']; unfold size; linarith)),
    key _ ((norm_sub_le _ _).trans_lt (by rw [hk']; unfold size; linarith))⟩

/-- The first bounds for the jump at one collision. -/
theorem rise_bow (κ : ℕ) : ∃ D, 1 ≤ D ∧ ∀ (φ : Density) (B : ℝ), Rise φ B κ → ∀ z : Collision,
    |jump φ z| ≤ D*B*size z.1^κ*(bow (impact z)*‖z.1.2‖) ∧ |jump φ z| ≤ D*B*size z.1^κ*(bow (impact z)*‖z.1.2‖^2) ∧
    |axialJump φ z| ≤ 3*(D*B*size z.1^κ)*(bow (impact z)^2*‖z.1.2‖^2) := by
  obtain ⟨D,hD,h⟩ := rise_pair κ
  refine ⟨D,hD,fun φ B hφ z => ?_⟩
  obtain ⟨ψ,hψ,he⟩ := h φ B hφ z.1
  have h₁ := mild_bow hψ z
  have h₂ := axial_bow hψ z
  have e₁ : jump ψ z = jump φ z := jump_local he
  have e₂ : axialJump ψ z = axialJump φ z := by
    unfold axialJump
    rw [jump_local (z := z) he,jump_local (z := (z.1,dirMap (axialTurn z.1.2) z.2)) he]
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨h₁.1,h₁.2,h₂⟩

theorem testL_local {ψ : Density} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) {z : Pair}
    (h : ∀ v, ‖v‖ ≤ size z → ψ v = φ v) : testL ψ z = testL φ z := by
  obtain ⟨g₁,g₂⟩ := germ_local h
  ext i
  rw [testL_component hψ,testL_component hφ,g₁.fderiv_eq,g₂.fderiv_eq]

theorem gainL_local {ψ : Density} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (γ : ℝ) {z : Pair}
    (h : ∀ v, ‖v‖ ≤ size z → ψ v = φ v) : gainL γ ψ z = gainL γ φ z := by
  obtain ⟨g₁,g₂⟩ := germ_local h
  unfold gainL
  rw [testL_local hψ hφ h,divX_formula hψ,divX_formula hφ,g₁.fderiv_eq,g₂.fderiv_eq,g₁.fderiv.fderiv_eq,g₂.fderiv.fderiv_eq]

/-- The bounds for the Landau equation at one pair. -/
theorem rise_landau (κ : ℕ) : ∃ D, 1 ≤ D ∧ ∀ (φ : Density) (B : ℝ), Rise φ B κ → ∀ z : Pair,
    ‖testL φ z‖ ≤ 2*(D*B*size z^κ)*(‖z.2‖ * min ‖z.2‖ 1) ∧
    ∀ γ, 0 < ‖z.2‖ → |gainL γ φ z| ≤ (12*(D*B*size z^κ+(D*B*size z^κ)^2)) * ‖z.2‖^(γ+2) := by
  obtain ⟨D,hD,h⟩ := rise_pair κ
  refine ⟨D,hD,fun φ B hφ z => ?_⟩
  obtain ⟨ψ,hψ,he⟩ := h φ B hφ z
  have e₁ := testL_local hψ.smooth hφ.smooth he
  refine ⟨by rw [← e₁]; exact gradient_le hψ z,fun γ hz => ?_⟩
  rw [← gainL_local hψ.smooth hφ.smooth γ he]
  exact gainL_bound γ hψ z hz

end Grow

end Kinetic
end
