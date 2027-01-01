module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowWeight
public import Kinetic.UniqueLandauGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff Convolution
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {κ : ℕ} {C : ℝ}

theorem peak_near {n : ℕ} {x : Vel} (h : peak n x ≠ 0) : ‖x‖ < 1 := by
  have h₁ : x ∈ Metric.ball (0:Vel) (bump n).rOut := by rw [← (bump n).support_normed_eq (μ := volume)]; exact h
  rw [Metric.mem_ball,dist_zero_right] at h₁
  refine h₁.trans_le ?_
  change 1/((n:ℝ)+1) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem lift_near {v t : Vel} (h : ‖v-t‖ < 1) : lift t ≤ 2*lift v ∧ lift v ≤ 2*lift t := by
  have h₁ := norm_sub_norm_le t v
  have h₂ := norm_sub_norm_le v t
  rw [norm_sub_rev] at h₁
  unfold lift
  constructor <;> linarith [norm_nonneg t,norm_nonneg v]

/-- A mollified function has the same growth. -/
theorem mol_power (n : ℕ) (hC : 0 ≤ C) {r : Density} (hr : ∀ᵐ y, |r y| ≤ C*lift y^κ) (v : Vel) :
    |mol n r v| ≤ 2^κ*C*lift v^κ := by
  obtain ⟨h₁,h₂⟩ := peak_shift n v
  rw [mol_apply]
  have := norm_integral_le_of_norm_le (f := fun t => peak n (v-t) * r t) (h₁.mul_const (2^κ*C*lift v^κ))
    (hr.mono fun t ht => by
      rw [norm_mul,Real.norm_of_nonneg (peak_nn n _),Real.norm_eq_abs]
      by_cases hp : peak n (v-t) = 0
      · rw [hp,zero_mul,zero_mul]
      · refine mul_le_mul_of_nonneg_left (ht.trans ?_) (peak_nn n _)
        have h₃ := pow_le_pow_left₀ (lift_pos t).le (lift_near (peak_near hp)).1 κ
        rw [mul_pow] at h₃
        have := mul_le_mul_of_nonneg_left h₃ hC
        linarith)
  rwa [integral_mul_const,h₂,one_mul,Real.norm_eq_abs] at this

theorem peak_mul_int (n : ℕ) (v : Vel) {u : Density} (hu : LocallyIntegrable u) : Integrable fun t => peak n (v-t) * u t := by
  have := (peak_compact n).convolutionExists_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    (peak_smooth n).continuous hu v
  exact this.integrable_swap

theorem mol_int (n : ℕ) {u : Density} (hu : Integrable u) : Integrable (mol n u) ∧ (∫ v, mol n u v) = ∫ v, u v := by
  refine ⟨(peak_int n).integrable_convolution _ hu,?_⟩
  have h := integral_convolution (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    (peak_int n) hu
  change (∫ v, mol n u v) = _ at h
  rw [h,peak_total]
  simp

theorem mol_nn (n : ℕ) {u : Density} (h : ∀ v, 0 ≤ u v) (v : Vel) : 0 ≤ mol n u v := by
  rw [mol_apply]
  exact integral_nonneg fun t => mul_nonneg (peak_nn n _) (h t)

/-- The moments of a mollified state. -/
theorem mol_moment (n j : ℕ) {u : Density} {m : ℝ} (h : Load m j u) : Load (2^j*m) j (mol n u) := by
  have iu := h.zero.1
  have hs := (mol_smooth n iu.locallyIntegrable).continuous.measurable
  have hle (v : Vel) : lift v^j*mol n u v ≤ 2^j*mol n (fun t => lift t^j*u t) v := by
    rw [mol_apply,mol_apply,← integral_const_mul,← integral_const_mul]
    refine integral_mono ((peak_mul_int n v iu.locallyIntegrable).const_mul _)
      ((peak_mul_int n v h.int.locallyIntegrable).const_mul _) fun t => ?_
    simp only
    by_cases hp : peak n (v-t) = 0
    · rw [hp]
      simp
    · have h₃ := pow_le_pow_left₀ (lift_pos v).le (lift_near (peak_near hp)).2 j
      rw [mul_pow] at h₃
      have := mul_le_mul_of_nonneg_right h₃ (mul_nonneg (peak_nn n (v-t)) (h.nn t))
      linarith
  obtain ⟨i₁,e₁⟩ := mol_int n h.int
  have hn := mol_nn n h.nn
  have hi : Integrable fun v => lift v^j*mol n u v := (i₁.const_mul (2^j)).mono' ((lift_meas.pow_const j).mul hs).aestronglyMeasurable
    (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (lift_pos v).le _) (hn v))]
      exact hle v)
  refine ⟨hs,hn,hi,(integral_mono hi (i₁.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul,e₁]
  exact mul_le_mul_of_nonneg_left h.mom (by positivity)

/-- Mollified states converge in the mean. -/
theorem mol_mean {u : Density} (hu : Integrable u) (h0 : ∀ v, 0 ≤ u v) :
    Tendsto (fun n => ∫ v, |mol n u v - u v|) atTop (𝓝 0) := by
  have hm (n) := (mol_smooth n hu.locallyIntegrable).continuous.aestronglyMeasurable (μ := (volume : Measure Vel))
  have i₁ (n) : Integrable fun v => max (u v - mol n u v) 0 := (hu.sub (mol_int n hu).1).pos_part
  have h₁ : Tendsto (fun n => ∫ v, max (u v - mol n u v) 0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun n v => max (u v - mol n u v) 0) (f := fun _ => 0) u
      (fun n => (i₁ n).aestronglyMeasurable) hu (fun n => ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [mol_nn n h0 v]) (h0 v))
      ((mol_limit hu.locallyIntegrable).mono fun v hv => by
        have := (hv.const_sub (u v)).max (tendsto_const_nhds (x := (0:ℝ)))
        rwa [sub_self,max_self] at this)
    simpa using this
  have h₂ := h₁.const_mul 2
  rw [mul_zero] at h₂
  refine h₂.congr fun n => ?_
  have e (v : Vel) : |mol n u v - u v| = (mol n u v - u v) + 2*max (u v - mol n u v) 0 := by
    rcases le_total (mol n u v) (u v) with h|h
    · rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]
      ring
  have i₂ : Integrable fun v => mol n u v - u v := (mol_int n hu).1.sub hu
  simp_rw [e]
  rw [integral_add i₂ ((i₁ n).const_mul 2),integral_sub (mol_int n hu).1 hu,(mol_int n hu).2,sub_self,zero_add,integral_const_mul]

/-- The inequality of Jensen for the mollified logarithm. -/
theorem mol_exp (n : ℕ) {ρ : Density} (hρ : LocallyIntegrable ρ) (he : Integrable fun v => Real.exp (ρ v)) (v : Vel) :
    Real.exp (mol n ρ v) ≤ mol n (fun v => Real.exp (ρ v)) v := by
  set a := mol n ρ v with ha
  obtain ⟨h₁,h₂⟩ := peak_shift n v
  have i₁ := peak_mul_int n v hρ
  have i₂ := peak_mul_int n v he.locallyIntegrable
  have hpt (t : Vel) : Real.exp a*((1-a)*peak n (v-t) + peak n (v-t)*ρ t) ≤ peak n (v-t)*Real.exp (ρ t) := by
    have h₃ := Real.add_one_le_exp (ρ t - a)
    have h₄ : Real.exp (ρ t) = Real.exp a*Real.exp (ρ t - a) := by rw [← Real.exp_add]; congr 1; ring
    rw [h₄]
    have := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (peak_nn n (v-t)) (Real.exp_pos a).le)
    linarith
  have h₅ := integral_mono (((h₁.const_mul (1-a)).add i₁).const_mul (Real.exp a)) i₂ hpt
  have h₆ : (∫ t, Real.exp a*((1-a)*peak n (v-t) + peak n (v-t)*ρ t)) = Real.exp a := by
    rw [integral_const_mul,integral_add (h₁.const_mul (1-a)) i₁,integral_const_mul,h₂,← mol_apply,← ha]
    ring
  rw [mol_apply]
  exact h₆.symm.le.trans h₅

/-- Weak derivatives with a growing bound. -/
structure Steep (ρ : Density) (p : Vel → Covector) (A : Vel → Hessian) (C : ℝ) (κ : ℕ) : Prop where
  meas : Measurable ρ
  jet : WeakJet ρ p A
  nn : 0 ≤ C
  le : ∀ᵐ v, ‖p v‖ + ‖A v‖ ≤ C*lift v^κ

variable {ρ : Density} {p : Vel → Covector} {A : Vel → Hessian}

/-- The mollified functions are smooth and their derivatives have the same growth. -/
theorem Steep.rise (h : Steep ρ p A C κ) (n : ℕ) : Rise (mol n ρ) (2^κ*C) κ := by
  have hC := h.nn
  have hs := mol_smooth n h.jet.1.1
  have hL (v : Vel) : 0 ≤ lift v^κ := pow_nonneg (lift_pos v).le _
  have d₁ (v k : Vel) : |fderiv ℝ (mol n ρ) v k| ≤ 2^κ*C*lift v^κ*‖k‖ := by
    rw [mol_fderiv n h.jet.1]
    have := mol_power n (C := C*‖k‖) (κ := κ) (by positivity) (r := fun v => p v k) (h.le.mono fun v hv => by
      have h₁ := (p v).le_opNorm k
      rw [Real.norm_eq_abs] at h₁
      have := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (A v)] : ‖p v‖ ≤ C*lift v^κ) (norm_nonneg k)
      linarith) v
    linarith
  have d₂ (v k l : Vel) : |fderiv ℝ (fderiv ℝ (mol n ρ)) v l k| ≤ 2^κ*C*lift v^κ*‖l‖*‖k‖ := by
    rw [← secondD_eq hs]
    have e : secondD (mol n ρ) v k l = mol n (fun v => A v k l) v := by
      unfold secondD
      simp only [mol_fderiv n h.jet.1]
      exact mol_fderiv n (h.jet.2 k) v l
    rw [e]
    have := mol_power n (C := C*(‖k‖*‖l‖)) (κ := κ) (by positivity) (r := fun v => A v k l) (h.le.mono fun v hv => by
      have h₁ := (A v k).le_opNorm l
      have h₂ := (A v).le_opNorm k
      rw [Real.norm_eq_abs] at h₁
      have h₃ := mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg (p v)] : ‖A v‖ ≤ C*lift v^κ) (norm_nonneg k))) (norm_nonneg l)
      linarith) v
    linarith
  refine ⟨hs,by positivity,fun v => ?_,fun v => ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (hL v)) fun k => d₁ v k
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (hL v)) fun l => ?_
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by positivity) (hL v)) (norm_nonneg l)) fun k => d₂ v k l

theorem jet_one (h : WeakJet ρ p A) :
    ∀ᵐ v, ∀ k, Tendsto (fun n => fderiv ℝ (mol n ρ) v k) atTop (𝓝 (p v k)) := by
  have h₁ : ∀ᵐ v, ∀ i : Fin 3, Tendsto (fun n => mol n (fun v => p v (unit3 i)) v) atTop
      (𝓝 (p v (unit3 i))) := ae_all_iff.mpr fun i => mol_limit (h.2 _).1
  filter_upwards [h₁] with v hv k
  have e (n : ℕ) : fderiv ℝ (mol n ρ) v k = ∑ i, k i * mol n (fun v => p v (unit3 i)) v := by
    rw [one_sum (fderiv ℝ (mol n ρ) v) k]
    simp only [mol_fderiv n h.1]
  simp only [e]
  rw [one_sum (p v) k]
  exact tendsto_finsetSum _ fun i _ => (hv i).const_mul _

theorem jet_two (h : WeakJet ρ p A) :
    ∀ᵐ v, ∀ k l, Tendsto (fun n => secondD (mol n ρ) v k l) atTop (𝓝 (A v k l)) := by
  have he (n : ℕ) (v k l : Vel) : secondD (mol n ρ) v k l = mol n (fun v => A v k l) v := by
    unfold secondD
    simp only [mol_fderiv n h.1]
    exact mol_fderiv n (h.2 k) v l
  have hloc (i j : Fin 3) : LocallyIntegrable (fun v => A v (unit3 i) (unit3 j)) := by
    have := (h.2 (unit3 i)).2.1
    intro x
    obtain ⟨s,hs,hi⟩ := this x
    exact ⟨s,hs,(ContinuousLinearMap.apply ℝ ℝ (unit3 j)).integrable_comp hi⟩
  have h₁ : ∀ᵐ v, ∀ i j : Fin 3, Tendsto (fun n => mol n (fun v => A v (unit3 i) (unit3 j)) v) atTop
      (𝓝 (A v (unit3 i) (unit3 j))) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => mol_limit (hloc i j)
  filter_upwards [h₁] with v hv k l
  have hs (n : ℕ) : secondD (mol n ρ) v k l =
      ∑ i, ∑ j, k i * (l j * mol n (fun v => A v (unit3 i) (unit3 j)) v) := by
    have hC := mol_smooth n h.1.1
    have h₃ := two_sum (fderiv ℝ (fderiv ℝ (mol n ρ)) v).flip k l
    simp only [ContinuousLinearMap.flip_apply,← secondD_eq hC,he] at h₃ ⊢
    exact h₃
  simp only [hs]
  rw [two_sum (A v) k l]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hv i j).const_mul _).const_mul _

theorem jet_gain (h : WeakJet ρ p A) (γ : ℝ) :
    ∀ᵐ z : Pair, Tendsto (fun n => gainL γ (mol n ρ) z) atTop (𝓝 (valueL γ p A z)) := by
  filter_upwards [pair_ae (jet_one h),pair_ae (jet_two h)] with z hz₁ hz₂
  have hs (n) := mol_smooth n h.1.1
  have e (n : ℕ) : gainL γ (mol n ρ) z = 4 * ‖z.2‖^γ * landauTerm (fderiv ℝ (mol n ρ))
      (fun v => fderiv ℝ (fderiv ℝ (mol n ρ)) v) (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2) := by
    have h₁ := gainL_term (γ := γ) (hs n) (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2)
    have e₁ : (1/2:ℝ) • ((z.1 + (1/2:ℝ) • z.2) + (z.1 - (1/2:ℝ) • z.2)) = z.1 := by module
    have e₂ : (z.1 + (1/2:ℝ) • z.2) - (z.1 - (1/2:ℝ) • z.2) = z.2 := by module
    rw [e₁,e₂] at h₁
    exact h₁
  simp only [e]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
  have two (k : Vel) : Tendsto (fun n => fderiv ℝ (fderiv ℝ (mol n ρ)) (z.1 + (1/2:ℝ) • z.2) k k) atTop
      (𝓝 (A (z.1 + (1/2:ℝ) • z.2) k k)) := by
    have := hz₂.1 k k
    simpa only [secondD_eq (hs _)] using this
  have two' (k : Vel) : Tendsto (fun n => fderiv ℝ (fderiv ℝ (mol n ρ)) (z.1 - (1/2:ℝ) • z.2) k k) atTop
      (𝓝 (A (z.1 - (1/2:ℝ) • z.2) k k)) := by
    have := hz₂.2 k k
    simpa only [secondD_eq (hs _)] using this
  exact ((((two _).add (two' _)).div_const 4).add (((hz₁.1 _).sub (hz₁.2 _)).div_const 2)).add
    ((((hz₁.1 _).sub (hz₁.2 _)).div_const 2).pow 2)

/-- All moments of a Gaussian. -/
theorem gauss_power {a : ℝ} (ha : 0 < a) (j : ℕ) : Integrable (fun v : Vel => lift v^j*Real.exp (-a*‖v‖^2)) := by
  have hi := (Tail.gauss_int (b := a/2) (by positivity)).const_mul (j.factorial*Real.exp (1+1/(2*a)))
  refine hi.mono' ((lift_meas.pow_const j).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hL := lift_pos v
  rw [Real.norm_of_nonneg (by positivity)]
  have h₁ := Real.pow_div_factorial_le_exp (lift v) hL.le j
  rw [div_le_iff₀ (by positivity)] at h₁
  have h₂ : lift v ≤ 1+1/(2*a) + a/2*‖v‖^2 := by
    have h₃ : ‖v‖ ≤ 1/(2*a) + a/2*‖v‖^2 := by
      have h₄ : 0 ≤ (a*‖v‖-1)^2/(2*a) := by positivity
      have h₅ : (a*‖v‖-1)^2/(2*a) = 1/(2*a) + a/2*‖v‖^2 - ‖v‖ := by field_simp; ring
      linarith
    unfold lift
    linarith
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₂) (by positivity))
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (-a*‖v‖^2)).le
  refine h₄.trans (le_of_eq ?_)
  have e : Real.exp (1+1/(2*a) + a/2*‖v‖^2)*Real.exp (-a*‖v‖^2) = Real.exp (1+1/(2*a))*Real.exp (-(a/2)*‖v‖^2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  linear_combination (j.factorial:ℝ)*e

/-- An exact Maxwellian is bounded and has all moments. -/
theorem exact_load {M : Density} (hM : ExactMaxwellian M) (j : ℕ) : ∃ A₀ m₀, 0 < A₀ ∧ 0 ≤ m₀ ∧ (∀ v, 0 < M v) ∧ (∀ v, M v ≤ A₀) ∧
    Load m₀ j M := by
  obtain ⟨A₀,a,hA₀,ha,hMm,hMp,hMl⟩ := exact_below hM
  have hi := (gauss_power ha j).const_mul A₀
  have hL (v : Vel) : 0 ≤ lift v^j := pow_nonneg (lift_pos v).le _
  have hle (v : Vel) : lift v^j*M v ≤ A₀*(lift v^j*Real.exp (-a*‖v‖^2)) := by
    have := mul_le_mul_of_nonneg_left (hMl v) (hL v)
    linarith
  have hMi : Integrable fun v => lift v^j*M v := hi.mono' ((lift_meas.pow_const j).mul hMm).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (mul_nonneg (hL v) (hMp v).le)]
    exact hle v)
  refine ⟨A₀,∫ v, lift v^j*M v,hA₀,integral_nonneg fun v => mul_nonneg (hL v) (hMp v).le,hMp,fun v => ?_,
    ⟨hMm,fun v => (hMp v).le,hMi,le_rfl⟩⟩
  refine (hMl v).trans (mul_le_of_le_one_right hA₀.le (Real.exp_le_one_iff.mpr ?_))
  nlinarith [mul_nonneg ha.le (sq_nonneg ‖v‖)]

end Grow

end Kinetic
end
