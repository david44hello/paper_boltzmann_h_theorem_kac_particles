module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeTaylor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Graze

variable {β : ℕ → ℝ → ℝ} {k : Vel} {Y : Fin 3 → Pair → ℝ}

/-- The test function of a collision that belongs to a field of vectors. -/
def spinTest (Y : Fin 3 → Pair → ℝ) (z : Pair) (l : Vel) : ℝ :=
  (∑ i, inner ℝ (tangent i z.2) l * (Y i z + Y i (z.1,l))) / 2

def spinLinear (Y : Fin 3 → Pair → ℝ) (z : Pair) : Vel →L[ℝ] ℝ :=
  ∑ i, Y i z • innerSL ℝ (tangent i z.2)

theorem spinLinear_apply (Y : Fin 3 → Pair → ℝ) (z : Pair) (x : Vel) :
    spinLinear Y z x = ∑ i, Y i z * inner ℝ (tangent i z.2) x := by
  simp [spinLinear,Fin.sum_univ_three]

theorem tangent_axis (i : Fin 3) (k : Vel) : inner ℝ (tangent i k) k = 0 := by
  rw [vel_inner]
  fin_cases i <;> simp [tangent] <;> ring

theorem tangent_step (i : Fin 3) (k l : Vel) : inner ℝ (tangent i k) (l-k) = inner ℝ (tangent i k) l := by
  rw [inner_sub_right,tangent_axis,sub_zero]

theorem tangent_frame (i : Fin 3) (k : Vel) :
    ∑ j, inner ℝ (tangent i k) (tangent j k) • tangent j k = ‖k‖^2 • tangent i k := by
  ext j
  simp only [vel_sq,vel_inner]
  fin_cases i <;> fin_cases j <;> simp [tangent,Fin.sum_univ_three] <;> ring

theorem spinTest_diff (Y : Fin 3 → Pair → ℝ) (z : Pair) (l : Vel) :
    spinTest Y z l - spinLinear Y z (l - z.2) =
      (∑ i, inner ℝ (tangent i z.2) (l - z.2) * (Y i (z.1,l) - Y i z)) / 2 := by
  rw [spinLinear_apply,spinTest]
  simp only [tangent_step,Fin.sum_univ_three]
  ring

theorem spinTest_meas (hY : ∀ i, Continuous (Y i)) (z : Pair) : Measurable (spinTest Y z) := by
  have : Continuous (spinTest Y z) := by
    unfold spinTest
    refine (continuous_finsetSum _ fun i _ => ?_).div_const 2
    exact (continuous_const.inner continuous_id).mul (continuous_const.add
      ((hY i).comp (continuous_const.prodMk continuous_id)))
  exact this.measurable

/-- The expansion of the test function. -/
theorem spinTest_first (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (z : Pair) :
    (fun l => spinTest Y z l - (spinLinear Y z (l-z.2) + ((1/2:ℝ) • ∑ i, (innerSL ℝ (tangent i z.2)).smulRight
      (fderiv ℝ (fun l => Y i (z.1,l)) z.2)) (l-z.2) (l-z.2))) =o[𝓝 z.2] fun l => ‖l-z.2‖^2 := by
  have h (i : Fin 3) : (fun l => inner ℝ (tangent i z.2) (l-z.2) * (Y i (z.1,l) - Y i z -
      fderiv ℝ (fun l => Y i (z.1,l)) z.2 (l-z.2))) =o[𝓝 z.2] fun l => ‖l-z.2‖^2 := by
    have hd : Differentiable ℝ (fun l : Vel => Y i (z.1,l)) :=
      ((hY i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h₁ := (hd z.2).hasFDerivAt.isLittleO
    have h₂ : (fun l => inner ℝ (tangent i z.2) (l-z.2)) =O[𝓝 z.2] fun l => l-z.2 :=
      IsBigO.of_bound ‖tangent i z.2‖ (Eventually.of_forall fun l => norm_inner_le_norm _ _)
    have := h₂.norm_right.mul_isLittleO h₁.norm_right
    simpa only [← sq] using this
  have hs := (IsLittleO.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => h i).const_mul_left (1/2:ℝ)
  refine hs.congr_left fun l => ?_
  have e := spinTest_diff Y z l
  rw [← sub_sub,e]
  simp [Fin.sum_univ_three]
  ring

theorem spinTest_second (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (z : Pair) :
    (fun l => spinTest Y z l ^ 2 - ((0 : Vel →L[ℝ] ℝ) (l-z.2) + ((spinLinear Y z).smulRight (spinLinear Y z))
      (l-z.2) (l-z.2))) =o[𝓝 z.2] fun l => ‖l-z.2‖^2 := by
  let L := spinLinear Y z
  let B := (1/2:ℝ) • ∑ i, (innerSL ℝ (tangent i z.2)).smulRight (fderiv ℝ (fun l => Y i (z.1,l)) z.2)
  have ht : Tendsto (fun l : Vel => ‖l-z.2‖) (𝓝 z.2) (𝓝 0) := by
    have : Continuous fun l : Vel => ‖l-z.2‖ := by fun_prop
    simpa using this.tendsto z.2
  have hsq : (fun l : Vel => ‖l-z.2‖^2) =o[𝓝 z.2] fun l => ‖l-z.2‖ := by
    have h₁ : (fun l : Vel => ‖l-z.2‖) =o[𝓝 z.2] fun _ => (1:ℝ) := (isLittleO_one_iff ℝ).mpr ht
    have := h₁.mul_isBigO (isBigO_refl (fun l : Vel => ‖l-z.2‖) (𝓝 z.2))
    simpa only [← sq,one_mul] using this
  have hB : (fun l : Vel => B (l-z.2) (l-z.2)) =O[𝓝 z.2] fun l => ‖l-z.2‖^2 :=
    IsBigO.of_bound ‖B‖ (Eventually.of_forall fun l => by
      rw [Real.norm_of_nonneg (sq_nonneg _),sq,← mul_assoc]
      exact B.le_opNorm₂ _ _)
  have hdiff : (fun l => spinTest Y z l - L (l-z.2)) =o[𝓝 z.2] fun l => ‖l-z.2‖ := by
    have := ((spinTest_first hY z).trans hsq).add (hB.trans_isLittleO hsq)
    refine this.congr_left fun l => ?_
    simp only [L,B]
    ring
  have hL : (fun l : Vel => L (l-z.2)) =O[𝓝 z.2] fun l => ‖l-z.2‖ :=
    IsBigO.of_bound ‖L‖ (Eventually.of_forall fun l => by
      rw [norm_norm]
      exact L.le_opNorm _)
  have hsum : (fun l => spinTest Y z l + L (l-z.2)) =O[𝓝 z.2] fun l => ‖l-z.2‖ := by
    have := hdiff.isBigO.add (hL.const_mul_left 2)
    refine this.congr_left fun l => ?_
    ring
  have := hdiff.mul_isBigO hsum
  simp only [← sq] at this
  refine this.congr_left fun l => ?_
  simp [L]
  ring

theorem spin_square (Y : Fin 3 → Pair → ℝ) (z : Pair) :
    ∑ j, spinLinear Y z (tangent j z.2) ^ 2 ≤ ‖z.2‖^4 * ∑ i, Y i z ^ 2 := by
  have e : ∑ j, spinLinear Y z (tangent j z.2) ^ 2 = ‖z.2‖^4 * ∑ i, Y i z ^ 2 -
      ‖z.2‖^2 * (∑ i, z.2 i * Y i z)^2 := by
    simp only [spinLinear_apply,show ‖z.2‖^4 = (‖z.2‖^2)^2 by ring,vel_sq,vel_inner]
    simp [tangent,Fin.sum_univ_three]
    ring
  rw [e]
  linarith [mul_nonneg (sq_nonneg ‖z.2‖) (sq_nonneg (∑ i, z.2 i * Y i z))]

/-- The grazing limit of the two means that belong to the dual form. -/
theorem Grazing.spin_limit (h : Grazing β) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hc : ∀ i, HasCompactSupport (Y i))
    {z : Pair} (hz : z.2 ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val) ∂sphereLaw) atTop
      (𝓝 (4 * ‖z.2‖^2 * Weak.divX Y z)) ∧
    Tendsto (fun n => ∫ σ, β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val) ^ 2 ∂sphereLaw) atTop
      (𝓝 (8 * ∑ j, spinLinear Y z (tangent j z.2) ^ 2)) := by
  choose C hC using fun i => (hc i).exists_bound_of_continuous (hY i).continuous
  have hm := spinTest_meas (fun i => (hY i).continuous) z
  let D := (∑ i, ‖z.2‖ * ‖z.2‖ * (C i + C i))/2
  have hb (l : Vel) (hl : ‖l‖ = ‖z.2‖) : |spinTest Y z l| ≤ D := by
    rw [spinTest,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
    rw [abs_mul]
    refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_)
      ((abs_add_le _ _).trans (add_le_add (hC i _) (hC i _))) (abs_nonneg _) (by positivity)
    rw [hl]
    exact mul_le_mul_of_nonneg_right (tangent_norm _ _) (norm_nonneg _)
  constructor
  · refine (h.second_order hz hm hb _ _ (spinTest_first hY z)).trans (le_of_eq ?_)
    congr 1
    have e₁ : spinLinear Y z z.2 = 0 := by simp [spinLinear_apply,tangent_axis]
    have e₂ (i : Fin 3) : rotationD (Y i) z i = fderiv ℝ (fun l => Y i (z.1,l)) z.2 (tangent i z.2) :=
      rotationD_slice ((hY i).differentiable (by simp)) z.1 z.2 i
    have e₃ (i : Fin 3) : ∑ j, inner ℝ (tangent i z.2) (tangent j z.2) *
        fderiv ℝ (fun l => Y i (z.1,l)) z.2 (tangent j z.2) =
        ‖z.2‖^2 * fderiv ℝ (fun l => Y i (z.1,l)) z.2 (tangent i z.2) := by
      have := congrArg (fderiv ℝ (fun l => Y i (z.1,l)) z.2) (tangent_frame i z.2)
      simpa only [map_sum,map_smul,smul_eq_mul] using this
    have e₄ (j : Fin 3) : ((1/2:ℝ) • ∑ i, (innerSL ℝ (tangent i z.2)).smulRight
        (fderiv ℝ (fun l => Y i (z.1,l)) z.2)) (tangent j z.2) (tangent j z.2) =
        1/2 * ∑ i, inner ℝ (tangent i z.2) (tangent j z.2) *
          fderiv ℝ (fun l => Y i (z.1,l)) z.2 (tangent j z.2) := by
      simp [Fin.sum_univ_three]
      ring
    simp only [e₁,e₄,← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e₃,Weak.divX,e₂,← Finset.mul_sum]
    ring
  · refine (h.second_order hz (f := fun l => spinTest Y z l ^ 2) (hm.pow_const 2) (C := D^2)
      (fun l hl => ?_) _ _ (spinTest_second hY z)).trans (le_of_eq ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb l hl) 2
    · congr 1
      simp [sq]

/-- Bounds that do not depend on the sequence. -/
theorem Grazing.spin_bound (h : Grazing β) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hc : ∀ i, HasCompactSupport (Y i)) :
    ∃ C, 0 ≤ C ∧ (∀ n (z : Pair), |∫ σ, β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val) ∂sphereLaw| ≤ C) ∧
      (∀ n (z : Pair), |∫ σ, β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val) ^ 2 ∂sphereLaw| ≤ C) ∧
      (∀ z l, ‖l‖ = ‖z.2‖ → |spinTest Y z l| ≤ C) ∧ ∃ R, ∀ z l, ‖l‖ = ‖z.2‖ → R < ‖z.2‖ → spinTest Y z l = 0 := by
  have hc1 (i) := (hc i).exists_bound_of_continuous (hY i).continuous
  have hR1 (i) : ∃ R, ∀ z : Pair, R < ‖z.2‖ → Y i z = 0 := by
    obtain ⟨R,hR⟩ := (hc i).isCompact.isBounded.subset_closedBall 0
    refine ⟨R,fun z hz => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
    have := mem_closedBall_zero_iff.mp (hR hm)
    exact absurd (hz.trans_le ((norm_snd_le z).trans this)) (lt_irrefl _)
  have hL1 (i) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (c k l : Vel), |Y i (c,l) - Y i (c,k)| ≤ L * ‖l-k‖ := by
    obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc i) (hY i) (by simp)
    refine ⟨L,L.2,fun c k l => ?_⟩
    have := hL.dist_le_mul (c,l) (c,k)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,dist_eq_norm,max_eq_right (norm_nonneg _)] at this
    exact this
  choose B hB using hc1
  choose R hR using hR1
  choose L hL0 hL using hL1
  let S := max 0 (max (R 0) (max (R 1) (R 2)))
  have hS0 : 0 ≤ S := le_max_left _ _
  have hSi (i : Fin 3) : R i ≤ S := by
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB0 (i) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  have hzero (z : Pair) (l : Vel) (hl : ‖l‖ = ‖z.2‖) (hz : S < ‖z.2‖) (i : Fin 3) :
      Y i z = 0 ∧ Y i (z.1,l) = 0 :=
    ⟨hR i z ((hSi i).trans_lt hz),hR i (z.1,l) ((hSi i).trans_lt (by rw [hl]; exact hz))⟩
  let A := (∑ i, S * (B i + B i))/2
  let E := (∑ i, S * L i)/2
  have hA : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg hS0 (add_nonneg (hB0 i) (hB0 i))) (by norm_num)
  have hE : 0 ≤ E := div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg hS0 (hL0 i)) (by norm_num)
  have h₁ (z : Pair) (l : Vel) (hl : ‖l‖ = ‖z.2‖) : |spinTest Y z l| ≤ A * ‖l-z.2‖ := by
    rcases lt_or_ge S ‖z.2‖ with hz|hz
    · have : spinTest Y z l = 0 := by simp [spinTest,hzero z l hl hz]
      rw [this,abs_zero]
      positivity
    · rw [spinTest,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,Finset.sum_mul]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
      rw [abs_mul,← tangent_step]
      have h₂ : |inner ℝ (tangent i z.2) (l-z.2)| ≤ S * ‖l-z.2‖ := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((tangent_norm _ _).trans hz) (norm_nonneg _))
      have h₃ : |Y i z + Y i (z.1,l)| ≤ B i + B i := (abs_add_le _ _).trans (add_le_add (hB i _) (hB i _))
      refine (mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h₂ (z : Pair) (l : Vel) (hl : ‖l‖ = ‖z.2‖) :
      |spinTest Y z l - spinLinear Y z (l-z.2)| ≤ E * ‖l-z.2‖^2 := by
    rw [spinTest_diff]
    rcases lt_or_ge S ‖z.2‖ with hz|hz
    · simp only [hzero z l hl hz,sub_self,mul_zero,Finset.sum_const_zero,zero_div,abs_zero]
      positivity
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,Finset.sum_mul]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
      rw [abs_mul]
      have h₂ : |inner ℝ (tangent i z.2) (l-z.2)| ≤ S * ‖l-z.2‖ := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((tangent_norm _ _).trans hz) (norm_nonneg _))
      refine (mul_le_mul h₂ (hL i z.1 z.2 l) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hk0 {z : Pair} (hz : z.2 = 0) (σ : Direction) : spinTest Y z (‖z.2‖ • σ.val) = 0 := by
    simp [spinTest,hz]
  have hstep (z : Pair) (σ : Direction) (hz : ‖z.2‖ ≤ S) : ‖‖z.2‖ • σ.val - z.2‖ ≤ S * angle z.2 σ :=
    (step_norm z.2 σ).trans ((mul_le_mul_of_nonneg_left hz (angle_nn _ _)).trans_eq (mul_comm _ _))
  have hfar (z : Pair) (l : Vel) (hl : ‖l‖ = ‖z.2‖) (hz : S < ‖z.2‖) : spinTest Y z l = 0 := by
    simp [spinTest,hzero z l hl hz]
  have hcm := fun z => spinTest_meas (fun i => (hY i).continuous) z
  let C := 17 * (E * S^2) + 17 * (A*S)^2 + A * (2*S)
  refine ⟨C,by positivity,fun n z => ?_,fun n z => ?_,fun z l hl => ?_,S,hfar⟩
  · by_cases hz : z.2 = 0
    · simp only [hk0 hz,mul_zero,integral_zero,abs_zero]
      positivity
    rcases lt_or_ge S ‖z.2‖ with hz'|hz'
    · simp only [hfar z _ (norm_direction_scaled _ _) hz',mul_zero,integral_zero,abs_zero]
      positivity
    · let LL := spinLinear Y z
      have e₁ : (∫ σ, β n (angle z.2 σ) * LL (step z.2 σ) ∂sphereLaw) = 0 := by
        rw [h.first_exact hz]
        have : LL z.2 = 0 := by simp [LL,spinLinear_apply,tangent_axis]
        rw [this,neg_zero,zero_mul]
      have hm₁ : Measurable (fun σ : Direction => spinTest Y z (‖z.2‖ • σ.val)) := (hcm z).comp (by fun_prop)
      have hm₂ : Measurable (fun σ : Direction => LL (step z.2 σ)) :=
        LL.continuous.measurable.comp (step_meas _)
      have i₁ : Integrable (fun σ => β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val)) sphereLaw :=
        h.fint hz n hm₁ (C := A * (2*‖z.2‖)) fun σ => (h₁ z _ (norm_direction_scaled _ _)).trans
          (mul_le_mul_of_nonneg_left (step_bound z.2 σ) hA)
      have i₂ : Integrable (fun σ => β n (angle z.2 σ) * LL (step z.2 σ)) sphereLaw :=
        h.fint hz n hm₂ (C := ‖LL‖ * (2*‖z.2‖)) fun σ => (LL.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (step_bound z.2 σ) (norm_nonneg _))
      have e₂ : (∫ σ, β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val) ∂sphereLaw) =
          ∫ σ, β n (angle z.2 σ) * (spinTest Y z (‖z.2‖ • σ.val) - LL (step z.2 σ)) ∂sphereLaw := by
        rw [← sub_zero (∫ σ, β n (angle z.2 σ) * spinTest Y z (‖z.2‖ • σ.val) ∂sphereLaw),← e₁,
          ← integral_sub i₁ i₂]
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        simp only
        ring
      rw [e₂]
      refine (h.quad_bound hz n (C := E*S^2) (by positivity) fun σ => ?_).trans ?_
      · refine (h₂ z _ (norm_direction_scaled _ _)).trans ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (hstep z σ hz') 2
        calc E * ‖‖z.2‖ • σ.val - z.2‖^2 ≤ E * (S * angle z.2 σ)^2 := mul_le_mul_of_nonneg_left this hE
          _ = _ := by ring
      · have : 0 ≤ 17 * (A*S)^2 + A * (2*S) := by positivity
        simp only [C]
        linarith
  · by_cases hz : z.2 = 0
    · simp only [hk0 hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,integral_zero,abs_zero]
      positivity
    rcases lt_or_ge S ‖z.2‖ with hz'|hz'
    · simp only [hfar z _ (norm_direction_scaled _ _) hz',ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,integral_zero,abs_zero]
      positivity
    · refine (h.quad_bound hz n (F := fun σ => spinTest Y z (‖z.2‖ • σ.val) ^ 2) (C := (A*S)^2)
        (by positivity) fun σ => ?_).trans ?_
      · rw [abs_pow]
        have h₃ := (h₁ z _ (norm_direction_scaled z.2 σ)).trans
          (mul_le_mul_of_nonneg_left (hstep z σ hz') hA)
        exact (pow_le_pow_left₀ (abs_nonneg _) h₃ 2).trans (le_of_eq (by ring))
      · have : 0 ≤ 17 * (E * S^2) + A * (2*S) := by positivity
        simp only [C]
        linarith
  · rcases lt_or_ge S ‖z.2‖ with hz'|hz'
    · rw [hfar z l hl hz',abs_zero]
      positivity
    · have h₃ : ‖l-z.2‖ ≤ 2*S := (norm_sub_le _ _).trans (by rw [hl]; linarith)
      refine (h₁ z l hl).trans ((mul_le_mul_of_nonneg_left h₃ hA).trans ?_)
      have : 0 ≤ 17 * (E * S^2) + 17 * (A*S)^2 := by positivity
      simp only [C]
      linarith

/-- The test function changes its sign if the velocities before and after are exchanged. -/
theorem spinTest_swap (Y : Fin 3 → Pair → ℝ) (c k l : Vel) :
    spinTest Y (c,l) k = -spinTest Y (c,k) l := by
  have h (i : Fin 3) : inner ℝ (tangent i l) k = -inner ℝ (tangent i k) l := by
    rw [vel_inner,vel_inner]
    fin_cases i <;> simp [tangent] <;> ring
  simp only [spinTest,h,Fin.sum_univ_three]
  ring

end Graze

end Kinetic
end
