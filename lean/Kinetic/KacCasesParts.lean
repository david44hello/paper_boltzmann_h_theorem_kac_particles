module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ B : ℝ} {u φ : Density}

/-! ### Coordinates -/

section maps
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem clm_add (A C : Vel →L[ℝ] F) (x : Vel) : (A+C) x = A x + C x := rfl
theorem clm_sub (A C : Vel →L[ℝ] F) (x : Vel) : (A-C) x = A x - C x := rfl
theorem clm_neg (A : Vel →L[ℝ] F) (x : Vel) : (-A) x = -A x := rfl
theorem clm_smul (c : ℝ) (A : Vel →L[ℝ] F) (x : Vel) : (c • A) x = c • A x := rfl
end maps

theorem tangent_add (i : Fin 3) (k l : Vel) (s : ℝ) : tangent i (k + s • l) = tangent i k + s • tangent i l := by
  fin_cases i <;> (ext j; fin_cases j <;> simp [tangent] <;> ring)

theorem tangent_sum (k : Vel) : (∑ i, tangent i (tangent i k)) = (-2:ℝ) • k := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three,tangent] <;> ring

theorem tangent_square (A : Vel →L[ℝ] Vel →L[ℝ] ℝ) (k : Vel) : (∑ i, A (tangent i k) (tangent i k)) =
    ∑ a, ∑ b, ((if a = b then ‖k‖^2 else 0) - k a * k b) * A (axisVec a) (axisVec b) := by
  have hv (v : Vel) : v = v 0 • axisVec 0 + v 1 • axisVec 1 + v 2 • axisVec 2 := by
    ext j
    fin_cases j <;> simp [axisVec]
  have hb (v : Vel) : A v v = ∑ a, ∑ b, v a * v b * A (axisVec a) (axisVec b) := by
    conv_lhs => rw [hv v]
    simp only [map_add,map_smul,clm_add,clm_smul,smul_eq_mul,Fin.sum_univ_three]
    ring
  have hn : ‖k‖^2 = (k 0)^2 + (k 1)^2 + (k 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  simp_rw [hb]
  rw [hn]
  simp only [Fin.sum_univ_three,tangent]
  simp
  ring

theorem coord_sum (L : Vel →L[ℝ] ℝ) (k : Vel) : (∑ a, k a * L (axisVec a)) = L k := by
  have hv : k = k 0 • axisVec 0 + k 1 • axisVec 1 + k 2 • axisVec 2 := by
    ext j
    fin_cases j <;> simp [axisVec]
  conv_rhs => rw [hv]
  simp only [map_add,map_smul,smul_eq_mul,Fin.sum_univ_three]

/-! ### The generator, with undistinguished particles -/

/-- The mean over the two orders of a pair. -/
def evenMean (γ : ℝ) (φ : Density) (z : Pair) : ℝ :=
  (landauMean γ φ (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2) + landauMean γ φ (z.1 - (1/2:ℝ) • z.2) (z.1 + (1/2:ℝ) • z.2)) / 2

theorem landauMean_form (γ : ℝ) (φ : Density) {v w : Vel} (h : v - w ≠ 0) : landauMean γ φ v w =
    ‖v-w‖^γ * ((1/2:ℝ) * (∑ i, fderiv ℝ (fderiv ℝ φ) v (tangent i (v-w)) (tangent i (v-w))) - 2 * fderiv ℝ φ v (v-w)) := by
  have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr h
  have hp : ‖v-w‖^(2+γ) = ‖v-w‖^γ * ‖v-w‖^2 := by
    rw [add_comm,Real.rpow_add hk,Real.rpow_two]
  rw [tangent_square,← coord_sum (fderiv ℝ φ v)]
  unfold landauMean
  rw [hp,mul_sub]
  have e₁ : (1/2:ℝ) * (∑ a, ∑ b, ‖v-w‖^γ * ‖v-w‖^2 * ((if a = b then 1 else 0) - (v-w) a * (v-w) b / ‖v-w‖^2) *
      fderiv ℝ (fderiv ℝ φ) v (axisVec a) (axisVec b)) = ‖v-w‖^γ * ((1/2:ℝ) * ∑ a, ∑ b, ((if a = b then ‖v-w‖^2 else 0) -
        (v-w) a * (v-w) b) * fderiv ℝ (fderiv ℝ φ) v (axisVec a) (axisVec b)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := hk.ne'
    by_cases hab : a = b
    · simp only [hab,if_true]
      field_simp
    · simp only [hab,if_false]
      field_simp
      ring
  have e₂ : (∑ a, -2 * ‖v-w‖^γ * (v-w) a * fderiv ℝ φ v (axisVec a)) =
      -(‖v-w‖^γ * (2 * ∑ a, (v-w) a * fderiv ℝ φ v (axisVec a))) := by
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e₁,e₂]
  ring

theorem evenMean_form (γ : ℝ) (φ : Density) {z : Pair} (h : z.2 ≠ 0) : evenMean γ φ z =
    ‖z.2‖^γ * ∑ i, ((1/4:ℝ) * (fderiv ℝ (fderiv ℝ φ) (z.1 + (1/2:ℝ) • z.2) (tangent i z.2) (tangent i z.2) +
      fderiv ℝ (fderiv ℝ φ) (z.1 - (1/2:ℝ) • z.2) (tangent i z.2) (tangent i z.2)) +
      (1/2:ℝ) * (fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) - fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2)) (tangent i (tangent i z.2))) := by
  let v := z.1 + (1/2:ℝ) • z.2
  let w := z.1 - (1/2:ℝ) • z.2
  have hvw : v - w = z.2 := by simp only [v,w]; module
  have hwv : w - v = -z.2 := by simp only [v,w]; module
  have hneg (i : Fin 3) (k : Vel) : tangent i (-k) = -tangent i k := by
    have := tangent_add i 0 k (-1)
    have h0 : tangent i 0 = 0 := by fin_cases i <;> (ext j; fin_cases j <;> simp [tangent])
    rwa [zero_add,neg_one_smul,neg_one_smul,h0,zero_add] at this
  have e₁ := landauMean_form γ φ (v := v) (w := w) (by rw [hvw]; exact h)
  have e₂ := landauMean_form γ φ (v := w) (w := v) (by rw [hwv]; exact neg_ne_zero.mpr h)
  rw [hvw] at e₁
  rw [hwv,norm_neg] at e₂
  simp only [hneg,map_neg,clm_neg,neg_neg] at e₂
  change (landauMean γ φ v w + landauMean γ φ w v)/2 = _
  rw [e₁,e₂]
  have e₃ : (∑ i, (fderiv ℝ φ v - fderiv ℝ φ w) (tangent i (tangent i z.2))) = -2 * (fderiv ℝ φ v z.2 - fderiv ℝ φ w z.2) := by
    rw [← map_sum,tangent_sum,map_smul]
    rfl
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,e₃]
  ring

/-! ### The divergence of the cut field -/

/-- Cut functions of the center and of the length of the relative velocity. -/
def ringCut (M : ℕ) (z : Pair) : ℝ :=
  Real.smoothTransition (((M:ℝ)+1)^2*‖z.2‖^2 - 1) * Real.smoothTransition (2 - ‖z.2‖^2/((M:ℝ)+1)^2) *
    Real.smoothTransition (2 - ‖z.1‖^2/((M:ℝ)+1)^2)

theorem ringCut_smooth (M : ℕ) : ContDiff ℝ ∞ (ringCut M) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h₁ : ContDiff ℝ ∞ (fun z : Pair => ‖z.1‖^2) := contDiff_fst.norm_sq ℝ
  have h₂ : ContDiff ℝ ∞ (fun z : Pair => ‖z.2‖^2) := contDiff_snd.norm_sq ℝ
  exact ((hs.comp ((contDiff_const.mul h₂).sub contDiff_const)).mul (hs.comp (contDiff_const.sub (h₂.div_const _)))).mul
    (hs.comp (contDiff_const.sub (h₁.div_const _)))

theorem ringCut_range (M : ℕ) (z : Pair) : ringCut M z ∈ Icc (0:ℝ) 1 := by
  have h (x : ℝ) := And.intro (Real.smoothTransition.nonneg x) (Real.smoothTransition.le_one x)
  unfold ringCut
  exact ⟨mul_nonneg (mul_nonneg (h _).1 (h _).1) (h _).1,
    mul_le_one₀ (mul_le_one₀ (h _).2 (h _).1 (h _).2) (h _).1 (h _).2⟩

theorem ringCut_support (M : ℕ) {z : Pair} (h : ringCut M z ≠ 0) :
    1 ≤ ((M:ℝ)+1)^2*‖z.2‖^2 ∧ ‖z.2‖^2 ≤ 2*((M:ℝ)+1)^2 ∧ ‖z.1‖^2 ≤ 2*((M:ℝ)+1)^2 := by
  have hM : (0:ℝ) < ((M:ℝ)+1)^2 := by positivity
  have hz {x : ℝ} (hx : Real.smoothTransition x ≠ 0) : 0 ≤ x := by
    by_contra hn
    exact hx (Real.smoothTransition.zero_of_nonpos (not_le.mp hn).le)
  unfold ringCut at h
  have h₁ := hz (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₂ := hz (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₃ := hz (right_ne_zero_of_mul h)
  refine ⟨by linarith,?_,?_⟩
  · rw [← div_le_iff₀ hM]; linarith
  · rw [← div_le_iff₀ hM]; linarith

theorem ringCut_compact (M : ℕ) : HasCompactSupport (ringCut M) ∧ tsupport (ringCut M) ⊆ offAxis := by
  let K : Set Pair := {z | 1 ≤ ((M:ℝ)+1)^2*‖z.2‖^2 ∧ ‖z.2‖^2 ≤ 2*((M:ℝ)+1)^2 ∧ ‖z.1‖^2 ≤ 2*((M:ℝ)+1)^2}
  have hK : IsClosed K := by
    have k₁ : Continuous fun z : Pair => ((M:ℝ)+1)^2*‖z.2‖^2 := by fun_prop
    have k₂ : Continuous fun z : Pair => ‖z.2‖^2 := by fun_prop
    have k₃ : Continuous fun z : Pair => ‖z.1‖^2 := by fun_prop
    exact (isClosed_le continuous_const k₁).inter ((isClosed_le k₂ continuous_const).inter (isClosed_le k₃ continuous_const))
  have hsub : tsupport (ringCut M) ⊆ K := closure_minimal (fun z hz => ringCut_support M hz) hK
  have hb : K ⊆ Metric.closedBall 0 (2*((M:ℝ)+1)) := by
    intro z hz
    have hM : (0:ℝ) ≤ (M:ℝ)+1 := by positivity
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le (abs_le_of_sq_le_sq' (by nlinarith [hz.2.2,sq_nonneg ((M:ℝ)+1)]) (by positivity)).2
      (abs_le_of_sq_le_sq' (by nlinarith [hz.2.1,sq_nonneg ((M:ℝ)+1)]) (by positivity)).2
  refine ⟨(isCompact_closedBall (0:Pair) _).of_isClosed_subset (isClosed_tsupport _) (hsub.trans hb),fun z hz => ?_⟩
  intro h0
  have h₁ := (hsub hz).1
  rw [h0,norm_zero] at h₁
  norm_num at h₁

theorem ringCut_limit {z : Pair} (h : z.2 ≠ 0) : Tendsto (fun M => ringCut M z) atTop (𝓝 1) := by
  have hk : 0 < ‖z.2‖ := norm_pos_iff.mpr h
  obtain ⟨N,hN⟩ := exists_nat_ge (max (2/‖z.2‖) (max ‖z.2‖ ‖z.1‖))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  have hM' : (N:ℝ) ≤ M := by exact_mod_cast hM
  have h₁ : 2/‖z.2‖ ≤ (M:ℝ)+1 := (le_max_left _ _).trans (hN.trans (by linarith))
  have h₂ : ‖z.2‖ ≤ (M:ℝ)+1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (hN.trans (by linarith))
  have h₃ : ‖z.1‖ ≤ (M:ℝ)+1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hN.trans (by linarith))
  have hp : (0:ℝ) < ((M:ℝ)+1)^2 := by positivity
  rw [div_le_iff₀ hk] at h₁
  have k₁ : 1 ≤ ((M:ℝ)+1)^2*‖z.2‖^2 - 1 := by nlinarith
  have k₂ : 1 ≤ 2 - ‖z.2‖^2/((M:ℝ)+1)^2 := by
    have : ‖z.2‖^2/((M:ℝ)+1)^2 ≤ 1 := by rw [div_le_one hp]; exact pow_le_pow_left₀ hk.le h₂ 2
    linarith
  have k₃ : 1 ≤ 2 - ‖z.1‖^2/((M:ℝ)+1)^2 := by
    have : ‖z.1‖^2/((M:ℝ)+1)^2 ≤ 1 := by rw [div_le_one hp]; exact pow_le_pow_left₀ (norm_nonneg _) h₃ 2
    linarith
  unfold ringCut
  rw [Real.smoothTransition.one_of_one_le k₁,Real.smoothTransition.one_of_one_le k₂,Real.smoothTransition.one_of_one_le k₃]
  norm_num

/-- A function of the center and the length does not change to first order in a rotation of the relative velocity. -/
theorem radial_flat {R : ℝ → ℝ} {k t : Vel} (ht : inner ℝ k t = 0) (hR : DifferentiableAt ℝ R (‖k‖^2)) :
    HasDerivAt (fun s : ℝ => R (‖k + s • t‖^2)) 0 0 := by
  have e (s : ℝ) : ‖k + s • t‖^2 = ‖k‖^2 + s^2*‖t‖^2 := by
    rw [norm_add_sq_real,inner_smul_right,ht,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  simp_rw [e]
  have h₁ : HasDerivAt (fun s : ℝ => ‖k‖^2 + s^2*‖t‖^2) 0 0 := by
    have := (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖t‖^2)).const_add (‖k‖^2)
    simpa using this
  have h₂ : HasDerivAt R (deriv R (‖k‖^2)) (‖k‖^2 + (0:ℝ)^2*‖t‖^2) := by
    simpa using hR.hasDerivAt
  have h₃ := h₂.comp (0:ℝ) h₁
  rw [mul_zero] at h₃
  exact h₃

theorem tangent_perp (i : Fin 3) (k : Vel) : inner ℝ k (tangent i k) = 0 := by
  fin_cases i <;> simp [tangent,vel_inner] <;> ring

/-- The divergence of the cut field is the cut generator. -/
theorem div_cut (hφ : ContDiff ℝ ∞ φ) (M : ℕ) {z : Pair} (hz : z.2 ≠ 0) :
    divX (cutField γ φ (ringCut M)) z = ringCut M z * evenMean γ φ z := by
  have hk : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  have hkk : ‖z.2‖^2 ≠ 0 := (pow_pos hk 2).ne'
  obtain ⟨hc,hs⟩ := ringCut_compact M
  have hΨ : OffTest (cutField γ φ (ringCut M)) := cutField_test hφ (ringCut_smooth M) hc hs
  have hd1 := hφ.differentiable (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd2 := hD.differentiable (by simp)
  rw [evenMean_form γ φ hz]
  unfold divX
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := tangent i z.2
  let v := z.1 + (1/2:ℝ) • z.2
  let w := z.1 - (1/2:ℝ) • z.2
  -- the derivative along the line
  have hline : HasDerivAt (fun s : ℝ => ((z.1,z.2 + s • t) : Pair)) ((0:Vel),t) 0 := by
    have h₁ : HasDerivAt (fun s : ℝ => z.2 + s • t) t 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const t).const_add z.2
      simpa using this
    exact (hasDerivAt_const (0:ℝ) z.1).prodMk h₁
  have hz0 : ((z.1,z.2 + (0:ℝ) • t) : Pair) = z := by rw [zero_smul,add_zero]
  have h₁ : HasDerivAt (fun s : ℝ => cutField γ φ (ringCut M) i (z.1,z.2 + s • t))
      (fderiv ℝ (cutField γ φ (ringCut M) i) z (0,t)) 0 := by
    have hdf : HasFDerivAt (cutField γ φ (ringCut M) i) (fderiv ℝ (cutField γ φ (ringCut M) i) z) ((z.1,z.2 + (0:ℝ) • t) : Pair) := by
      rw [hz0]
      exact ((hΨ.smooth i).differentiable (by simp) z).hasFDerivAt
    exact hdf.comp_hasDerivAt (0:ℝ) hline
  -- the radial factor
  let R (y : ℝ) : ℝ := (Real.smoothTransition (((M:ℝ)+1)^2*y - 1) * Real.smoothTransition (2 - y/((M:ℝ)+1)^2) *
    Real.smoothTransition (2 - ‖z.1‖^2/((M:ℝ)+1)^2)) * y^(γ/2)
  have hR : DifferentiableAt ℝ R (‖z.2‖^2) := by
    have hst : Differentiable ℝ Real.smoothTransition := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    refine DifferentiableAt.mul (((hst.comp (by fun_prop)).mul (hst.comp (by fun_prop))).mul_const _).differentiableAt ?_
    exact (differentiableAt_id.rpow_const (Or.inl hkk))
  have hRz (k : Vel) : ringCut M (z.1,k) * ‖k‖^γ = R (‖k‖^2) := by
    have : ‖k‖^γ = (‖k‖^2)^(γ/2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg k)]
      congr 1
      push_cast
      ring
    rw [this]
    rfl
  have h₂ := radial_flat (tangent_perp i z.2) hR
  -- the factor of the test function
  have h₃ : HasDerivAt (fun s : ℝ => testL φ (z.1,z.2 + s • t) i)
      ((1/4:ℝ) * (fderiv ℝ (fderiv ℝ φ) v t t + fderiv ℝ (fderiv ℝ φ) w t t) + (1/2:ℝ) * (fderiv ℝ φ v - fderiv ℝ φ w) (tangent i t)) 0 := by
    have e (s : ℝ) : testL φ (z.1,z.2 + s • t) i = ((fderiv ℝ φ (v + s • ((1/2:ℝ) • t)) - fderiv ℝ φ (w + s • (-((1/2:ℝ) • t))))
        (t + s • tangent i t)) / 2 := by
      rw [testL_once hd1]
      have e₁ : z.1 + (1/2:ℝ) • (z.2 + s • t) = v + s • ((1/2:ℝ) • t) := by simp only [v]; module
      have e₂ : z.1 - (1/2:ℝ) • (z.2 + s • t) = w + s • (-((1/2:ℝ) • t)) := by simp only [w]; module
      simp only [e₁,e₂,tangent_add]
      rfl
    simp_rw [e]
    have hl (x y : Vel) : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const y).const_add x
      simpa using this
    have hf (x y : Vel) : HasDerivAt (fun s : ℝ => fderiv ℝ φ (x + s • y)) (fderiv ℝ (fderiv ℝ φ) x y) 0 := by
      have h₅ : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (x + (0:ℝ) • y) := by
        rw [zero_smul,add_zero]
        exact (hd2 x).hasFDerivAt
      exact h₅.comp_hasDerivAt (0:ℝ) (hl x y)
    have h₆ := (((hf v ((1/2:ℝ) • t)).sub (hf w (-((1/2:ℝ) • t)))).clm_apply (hl t (tangent i t))).div_const 2
    convert h₆ using 1
    simp only [Pi.sub_apply,zero_smul,add_zero,map_smul,map_neg,clm_sub,clm_neg,
      clm_smul,smul_eq_mul]
    ring
  have h₄ : HasDerivAt (fun s : ℝ => cutField γ φ (ringCut M) i (z.1,z.2 + s • t))
      (0 * testL φ (z.1,z.2 + (0:ℝ) • t) i + R (‖z.2 + (0:ℝ) • t‖^2) *
        ((1/4:ℝ) * (fderiv ℝ (fderiv ℝ φ) v t t + fderiv ℝ (fderiv ℝ φ) w t t) + (1/2:ℝ) * (fderiv ℝ φ v - fderiv ℝ φ w) (tangent i t))) 0 := by
    refine (h₂.mul h₃).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [cutField,Pi.mul_apply]
    rw [← hRz]
    ring
  have h₅ := h₁.unique h₄
  change fderiv ℝ (cutField γ φ (ringCut M) i) z (0,t) = _
  rw [h₅,zero_mul,zero_add,zero_smul,add_zero,← hRz]

end Kinetic.Outside
end
