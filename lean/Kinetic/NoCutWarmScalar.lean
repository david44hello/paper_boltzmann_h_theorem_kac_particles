module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! Elementary inequalities for the energy at large velocities, Maxwell molecules. -/

/-- The cosine without its second-order Taylor polynomial. -/
def dip (x : ℝ) : ℝ := Real.cos x - 1 + x^2/2

/-- The same with a difference quotient in place of the square. -/
def dipAt (m x : ℝ) : ℝ := Real.cos x - 1 + m^2 * (1 - Real.cos (x/m))

theorem dip_nn (x : ℝ) : 0 ≤ dip x := by
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  unfold dip
  linarith

theorem dip_low (x : ℝ) : x^2/2 - 2 ≤ dip x := by
  have := Real.neg_one_le_cos x
  unfold dip
  linarith

theorem dip_high (x : ℝ) : dip x ≤ x^2 * min 1 (x^2) := by
  have hx := sq_nonneg x
  rcases le_total |x| 1 with h | h
  · have h₁ := (abs_le.mp (Real.cos_bound h)).2
    have h₂ : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) h
    have h₃ : |x|^4 = x^2 * x^2 := by rw [show |x|^4 = (|x|^2)^2 by ring,sq_abs]; ring
    rw [min_eq_right h₂]
    rw [h₃] at h₁
    unfold dip
    nlinarith [mul_nonneg hx hx]
  · have h₂ : 1 ≤ x^2 := by rw [← sq_abs]; exact one_le_pow₀ h
    have := Real.cos_le_one x
    rw [min_eq_left h₂]
    unfold dip
    linarith

theorem dipAt_le {m : ℝ} (hm : 0 < m) (x : ℝ) : dipAt m x ≤ dip x := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x/m)
  have h₁ : m^2 * (1 - Real.cos (x/m)) ≤ m^2 * ((x/m)^2/2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have h₂ : m^2 * ((x/m)^2/2) = x^2/2 := by field_simp
  unfold dipAt dip
  linarith

theorem dipAt_low (m x : ℝ) : -2 ≤ dipAt m x := by
  have h₁ := Real.neg_one_le_cos x
  have h₂ : 0 ≤ m^2 * (1 - Real.cos (x/m)) := mul_nonneg (sq_nonneg m) (by linarith [Real.cos_le_one (x/m)])
  unfold dipAt
  linarith

theorem dipAt_limit (x : ℝ) : Tendsto (fun n : ℕ => dipAt ((n:ℝ)+1) x) atTop (𝓝 (dip x)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => x^4/((n:ℝ)+1)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁
  filter_upwards [hn.eventually_ge_atTop |x|] with n h
  set m : ℝ := (n:ℝ)+1 with hm'
  have hm : 0 < m := by positivity
  have h₂ : |x/m| ≤ 1 := by rw [abs_div,abs_of_pos hm]; exact (div_le_one hm).mpr h
  have h₃ := Real.cos_bound h₂
  have e : dipAt m x - dip x = -(m^2 * (Real.cos (x/m) - (1 - (x/m)^2/2))) := by
    unfold dipAt dip
    field_simp
    ring
  rw [e,norm_neg,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg m)]
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg m)).trans ?_
  have h₄ : |x/m|^4 = x^4/m^4 := by rw [show |x/m|^4 = (|x/m|^2)^2 by ring,sq_abs,div_pow,div_pow,← pow_mul,← pow_mul]
  rw [h₄]
  have h₅ : m^2 * (x^4/m^4 * (5/96)) = x^4/m^2 * (5/96) := by field_simp
  rw [h₅]
  have : 0 ≤ x^4/m^2 := by positivity
  linarith

theorem sin_gap (x : ℝ) : |Real.sin x - x| ≤ 2*x^2 := by
  wlog hx : 0 ≤ x with H
  · have := H (-x) (by linarith)
    rw [Real.sin_neg,neg_sq] at this
    rwa [show Real.sin x - x = -(-Real.sin x - -x) by ring,abs_neg]
  rcases le_total x 1 with h | h
  · rcases hx.eq_or_lt with h0 | h0
    · simp [← h0]
    have h₁ := Real.sin_gt_sub_cube h0
    have h₂ := Real.sin_le hx
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  · have h₁ := Real.neg_one_le_sin x
    have h₂ := Real.sin_le hx
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    nlinarith

/-- The gain of a cubic term when a frequency is split. -/
theorem split_gain {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) (hr1 : r ≤ 1) (h : x^2+y^2 = r^2) :
    x^3 + y^3 + x^2*y^2 ≤ r^3 := by
  have hxr : x ≤ r := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg y]) hr.le |>.2
  have hyr : y ≤ r := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg x]) hr.le |>.2
  have h₁ : y^2 ≤ 2*(r-x) := by
    have : y^2 = (r-x)*(r+x) := by linarith [h,show (r-x)*(r+x) = r^2-x^2 by ring]
    rw [this]
    nlinarith [sub_nonneg.mpr hxr]
  have h₂ : x^2 ≤ 2*(r-y) := by
    have : x^2 = (r-y)*(r+y) := by linarith [h,show (r-y)*(r+y) = r^2-y^2 by ring]
    rw [this]
    nlinarith [sub_nonneg.mpr hyr]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg x)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg y)
  have h₅ : r^3 = r*x^2 + r*y^2 := by rw [← mul_add,h]; ring
  rw [h₅]
  nlinarith

/-- A continuous function that is pulled towards `c` at the rate `N` stays strictly below `c`. -/
theorem pulled {y : ℝ → ℝ} {N c T : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 ≤ 0)
    (h : ∀ s t, 0 ≤ s → s < t → t ≤ T → y t - y s ≤ ∫ τ in Ioc s t, N * (c - y τ)) :
    ∀ t ∈ Icc 0 T, y t ≤ c * (1 - Real.exp (-N*T)) := by
  intro t ht
  have hg : ∀ x ∈ Icc 0 T, y x - c ≤ gronwallBound (-c) (-N) 0 (x-0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun x => -N * (y x - c)) (hy.sub continuousOn_const) (fun x hx r hr => ?_)
      (by linarith) (fun x _ => by linarith)
    refine Eventually.frequently ?_
    let r' := (-N * (y x - c) + r)/2
    have hr₁ : -N * (y x - c) < r' := by simp only [r']; linarith
    have hr₂ : r' < r := by simp only [r']; linarith
    have hcont : ContinuousWithinAt (fun τ => N * (c - y τ)) (Icc 0 T) x :=
      ((continuousOn_const.sub hy).const_smul N) x ⟨hx.1,hx.2.le⟩
    have hev : ∀ᶠ τ in 𝓝[Icc 0 T] x, N * (c - y τ) < r' := hcont.eventually (gt_mem_nhds (by linarith))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hz : ∀ᶠ z in 𝓝[>] x, z < min (x+δ) T := by
      have : Iio (min (x+δ) T) ∈ 𝓝 x := Iio_mem_nhds (lt_min (by linarith) hx.2)
      exact mem_nhdsWithin_of_mem_nhds this
    filter_upwards [hz,self_mem_nhdsWithin] with z hz₁ hz₂
    have hxz : x < z := hz₂
    have hzT : z ≤ T := (hz₁.trans_le (min_le_right _ _)).le
    have hzδ : z < x+δ := hz₁.trans_le (min_le_left _ _)
    have h₁ := h x z hx.1 hxz hzT
    have h₂ : (∫ τ in Ioc x z, N * (c - y τ)) ≤ ∫ _ in Ioc x z, r' := by
      have hsub : Icc x z ⊆ Icc 0 T := Icc_subset_Icc hx.1 hzT
      have hi : IntegrableOn (fun τ => N * (c - y τ)) (Ioc x z) :=
        (((continuousOn_const.sub (hy.mono hsub)).const_smul N).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
      refine setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ioc fun τ hτ => ?_
      refine le_of_lt (hball ⟨?_,hx.1.trans hτ.1.le,hτ.2.trans hzT⟩)
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith [hτ.1])]
      linarith [hτ.2]
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hxz.le] at h₂
    have hd : 0 < z - x := by linarith
    have h₃ : (z-x)⁻¹ * ((y z - c) - (y x - c)) ≤ r' := by
      rw [inv_mul_le_iff₀ hd]
      linarith
    exact h₃.trans_lt hr₂
  have h₁ := hg t ht
  rw [gronwallBound_ε0,sub_zero] at h₁
  have h₂ : Real.exp (-N*T) ≤ Real.exp (-N*t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have h₃ := mul_le_mul_of_nonneg_left h₂ hc
  linarith

end Kinetic.NoCut
end
