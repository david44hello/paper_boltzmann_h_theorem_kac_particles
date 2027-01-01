module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MomentRecovery

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

set_option maxHeartbeats 800000 in
def tangentMap (i : Fin 3) : Vel →L[ℝ] Vel :=
  let L : Vel →ₗ[ℝ] Vel :=
    { toFun := tangent i
      map_add' := by
        intro x y
        ext j
        fin_cases i <;> fin_cases j <;> simp [tangent] <;> ring
      map_smul' := by
        intro c x
        ext j
        fin_cases i <;> fin_cases j <;> simp [tangent] }
  L.toContinuousLinearMap

theorem smooth_rotationD {φ : Pair → ℝ} (h : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z => rotationD φ z i) := by
  have ht : ContDiff ℝ ∞ (fun z : Pair => ((0:Vel),tangent i z.2)) :=
    contDiff_const.prodMk ((tangentMap i).contDiff.comp contDiff_snd)
  exact (h.fderiv_right (by simp)).clm_apply ht

theorem smooth_testL {φ : Density} (h : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z => testL φ z i) := by
  have hp : ContDiff ℝ ∞ (fun z : Pair => z.1 + (1/2 : ℝ) • z.2) := by fun_prop
  have hm : ContDiff ℝ ∞ (fun z : Pair => z.1 - (1/2 : ℝ) • z.2) := by fun_prop
  exact smooth_rotationD ((h.comp hp).add (h.comp hm)) i

def gradientDifference (φ : Density) (c k : Vel) :=
  fderiv ℝ φ (c + (1/2:ℝ) • k) - fderiv ℝ φ (c - (1/2:ℝ) • k)

theorem gradientDifference_norm {φ : Density} {M : ℝ} (h : GradientBound φ M) (c k : Vel) :
    ‖gradientDifference φ c k‖ ≤ M*‖k‖ := by
  have he := h (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
  rw [show (c + (1/2:ℝ) • k) - (c - (1/2:ℝ) • k) = k by module] at he
  exact he

theorem gradientDifference_lip {φ : Density} {M : ℝ} (h : GradientBound φ M) (c k l : Vel) :
    ‖gradientDifference φ c k - gradientDifference φ c l‖ ≤ M*‖k-l‖ := by
  unfold gradientDifference
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq ?_)
  rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_left, norm_sub_rev ((1/2:ℝ) • l),
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem angular_first_bound {φ : Density} {M : ℝ} (hp : ContDiff ℝ ∞ φ)
    (hM : 0 ≤ M) (h : GradientBound φ M) (z : Pair) (i : Fin 3) :
    |testL φ z i| ≤ M * ‖z.2‖^2 := by
  have hb := ((gradientDifference φ z.1 z.2).le_opNorm (tangent i z.2)).trans
    (mul_le_mul (gradientDifference_norm h _ _) (tangent_norm _ _) (norm_nonneg _) (by positivity))
  rw [Real.norm_eq_abs] at hb
  rw [testL_component hp,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hb.trans_eq (by ring))

theorem angular_first_lip {φ : Density} {M : ℝ} (hp : ContDiff ℝ ∞ φ)
    (hM : 0 ≤ M) (h : GradientBound φ M) (c k l : Vel) (he : ‖l‖ = ‖k‖) (i : Fin 3) :
    |testL φ (c,l) i - testL φ (c,k) i| ≤ M * ‖k‖ * ‖l-k‖ := by
  let D := gradientDifference φ c
  have h₁ := ((D l - D k).le_opNorm (tangent i l)).trans
    (mul_le_mul (gradientDifference_lip h c l k) (tangent_norm _ _) (norm_nonneg _) (by positivity))
  have h₂ := ((D k).le_opNorm (tangent i (l-k))).trans
    (mul_le_mul (gradientDifference_norm h c k) (tangent_norm _ _) (norm_nonneg _) (by positivity))
  have e : tangent i (l-k) = tangent i l - tangent i k := map_sub (tangentMap i) _ _
  rw [Real.norm_eq_abs,he] at h₁
  rw [Real.norm_eq_abs,e] at h₂
  have heq : testL φ (c,l) i - testL φ (c,k) i =
      ((D l - D k) (tangent i l) + D k (tangent i l - tangent i k))/2 := by
    rw [testL_component hp,testL_component hp,map_sub]
    change D l (tangent i l) / 2 - D k (tangent i k) / 2 =
      (D l (tangent i l) - D k (tangent i l) + (D k (tangent i l) - D k (tangent i k)))/2
    ring
  rw [heq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem angular_second_bound {φ : Density} {M : ℝ} (hp : ContDiff ℝ ∞ φ)
    (hM : 0 ≤ M) (h : GradientBound φ M) (z : Pair) (i : Fin 3) :
    |rotationD (fun x => testL φ x i) z i| ≤ M * ‖z.2‖^2 := by
  obtain ⟨R,hR,hr,hm⟩ := tangent_rotations i
  have hd := rotation_derivative ((smooth_testL hp i).differentiable (by simp)) i R hR hr z
  refine le_of_tendsto hd.tendsto_slope_zero_right.abs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [zero_add,hR,Prod.mk.eta,smul_eq_mul,← div_eq_inv_mul,abs_div,abs_of_pos ht']
  rw [div_le_iff₀ ht']
  have hm' := hm t z.2
  rw [abs_of_pos ht',norm_sub_rev] at hm'
  exact (angular_first_lip hp hM h z.1 z.2 _ ((R t).norm_map _) i).trans
    ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ M * ‖z.2‖)).trans_eq (by ring))

end Kinetic
end
