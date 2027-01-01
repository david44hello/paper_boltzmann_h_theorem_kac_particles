module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFlow2

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal InnerProductSpace ComplexOrder
namespace Kinetic.Kac.Fixed

/-! Monotone families of bounded positive operators. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem clm_sub (S T : H →L[ℂ] H) (u : H) : (S - T) u = S u - T u := rfl

/-- The resolvent `(1+A)⁻¹`. -/
def res (A : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun x : ℝ => (1+x)⁻¹) A

theorem inv_cont {A : H →L[ℂ] H} (h : 0 ≤ A) : ContinuousOn (fun x : ℝ => (1+x)⁻¹) (spectrum ℝ A) :=
  (continuousOn_const.add continuousOn_id).inv₀ fun x hx => by
    have := spectrum_nonneg_of_nonneg h hx
    change 1 + x ≠ 0; positivity

theorem res_anti {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hAB : A ≤ B) : res B ≤ res A := by
  have hB := hA.trans hAB
  have key (C : H →L[ℂ] H) (hC : 0 ≤ C) : cfcₙ (fun x : ℝ => 1 - (1+x)⁻¹) C = 1 - res C := by
    have hsa : IsSelfAdjoint C := .of_nonneg hC
    have hc := inv_cont hC
    have hc' : ContinuousOn (fun x : ℝ => 1 - (1+x)⁻¹) (quasispectrum ℝ C) := fun x hx => by
      have := quasispectrum_nonneg_of_nonneg C hC x hx
      have h₁ : ContinuousAt (fun x : ℝ => (1+x)⁻¹) x := ContinuousAt.inv₀ (by fun_prop) (by positivity)
      exact (continuousAt_const.sub h₁).continuousWithinAt
    rw [cfcₙ_eq_cfc (f := fun x : ℝ => 1 - (1+x)⁻¹) (hf := hc') (hf0 := by simp),cfc_sub (fun _ => (1:ℝ)) _ C continuousOn_const hc,cfc_const_one ℝ C]
    rfl
  have h := CFC.monotoneOn_one_sub_one_add_inv_real (A := H →L[ℂ] H) hA hB hAB
  rw [key A hA,key B hB] at h
  exact sub_le_sub_iff_left _ |>.mp h

theorem res_nn {A : H →L[ℂ] H} (h : 0 ≤ A) : 0 ≤ res A :=
  cfc_nonneg fun x hx => by have := spectrum_nonneg_of_nonneg h hx; positivity

theorem res_le {A : H →L[ℂ] H} (h : 0 ≤ A) : res A ≤ 1 :=
  cfc_le_one _ _ fun x hx => by have := spectrum_nonneg_of_nonneg h hx; exact inv_le_one_of_one_le₀ (by linarith)

theorem res_norm {A : H →L[ℂ] H} (h : 0 ≤ A) : ‖res A‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun x hx => by
    have := spectrum_nonneg_of_nonneg h hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)

theorem self_inner {T : H →L[ℂ] H} (h : IsSelfAdjoint T) (u : H) : (⟪(T*T) u,u⟫_ℂ).re = ‖T u‖^2 := by
  have e : ⟪(T*T) u,u⟫_ℂ = ⟪T u,T u⟫_ℂ := by
    change ⟪T (T u),u⟫_ℂ = _
    nth_rewrite 1 [← h.adjoint_eq]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [e]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (T u)

theorem form_mono {S T : H →L[ℂ] H} (h : S ≤ T) (u : H) : (⟪S u,u⟫_ℂ).re ≤ (⟪T u,u⟫_ℂ).re := by
  have := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left u
  rw [clm_sub,inner_sub_left,map_sub] at this
  exact sub_nonneg.mp this

theorem small_square {D : H →L[ℂ] H} (h0 : 0 ≤ D) (h1 : D ≤ 1) (u : H) : ‖D u‖^2 ≤ (⟪D u,u⟫_ℂ).re := by
  have hsa : IsSelfAdjoint D := .of_nonneg h0
  have hs : ∀ x ∈ spectrum ℝ D, x ≤ 1 := by
    have : cfc (id : ℝ → ℝ) D ≤ 1 := by rwa [cfc_id ℝ D]
    exact (cfc_le_one_iff id D).mp this
  have h : D*D ≤ D := by
    have e : D*D = cfc (fun x : ℝ => x*x) D := by rw [cfc_mul (fun x : ℝ => x) (fun x => x) D,cfc_id' ℝ D]
    have h' : cfc (fun x : ℝ => x*x) D ≤ cfc (id : ℝ → ℝ) D := cfc_mono fun x hx => by
      have a := spectrum_nonneg_of_nonneg h0 hx
      have b := hs x hx
      simp only [id]; nlinarith
    rw [e]
    exact h'.trans (cfc_id ℝ D).le
  rw [← self_inner hsa]
  exact form_mono h u

/-- Pointwise Cauchy families of operators. -/
def Strong (T : ℝ → H →L[ℂ] H) : Prop := ∀ u, ∃ w, Tendsto (fun r => T r u) atTop (𝓝 w)

theorem res_strong {A : ℝ → H →L[ℂ] H} (h0 : ∀ r, 0 ≤ A r) (hm : Monotone A) : Strong fun r => res (A r) := by
  intro u
  let q (r : ℝ) : ℝ := (⟪res (A r) u,u⟫_ℂ).re
  have hq : Antitone q := fun r s h => form_mono (res_anti (h0 r) (hm h)) u
  have hb : BddBelow (range q) := ⟨0,by
    rintro _ ⟨r,rfl⟩
    have := form_mono (res_nn (h0 r)) u
    simpa using this⟩
  have hc := (tendsto_atTop_ciInf hq hb).cauchySeq
  have key (r s : ℝ) : ‖res (A r) u - res (A s) u‖^2 ≤ |q r - q s| := by
    have main {r s : ℝ} (h : r ≤ s) : ‖res (A r) u - res (A s) u‖^2 ≤ |q r - q s| := by
      have hle := res_anti (h0 r) (hm h)
      have := small_square (sub_nonneg.mpr hle) ((sub_le_self _ (res_nn (h0 s))).trans (res_le (h0 r))) u
      rw [clm_sub,inner_sub_left,Complex.sub_re] at this
      exact this.trans (le_abs_self _)
    rcases le_total r s with h | h
    · exact main h
    · rw [norm_sub_rev,abs_sub_comm]; exact main h
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (ε^2) (by positivity)
  refine ⟨N,fun r hr s hs => ?_⟩
  have := (key r s).trans_lt (hN r hr s hs)
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le this

theorem strong_mul {T S : ℝ → H →L[ℂ] H} (hT : Strong T) (hS : Strong S) (h1 : ∀ r, ‖T r‖ ≤ 1) : Strong fun r => T r * S r := by
  intro u
  obtain ⟨v,hv⟩ := hS u
  obtain ⟨w,hw⟩ := hT v
  refine ⟨w,?_⟩
  have h₁ : Tendsto (fun r => T r (S r u - v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hv)
    exact ((T r).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (h1 r))
  have := h₁.add hw
  rw [zero_add] at this
  refine this.congr fun r => ?_
  rw [map_sub,sub_add_cancel]; rfl

theorem strong_poly {T : ℝ → H →L[ℂ] H} (hT : Strong T) (h1 : ∀ r, ‖T r‖ ≤ 1) (p : Polynomial ℝ) :
    Strong fun r => Polynomial.aeval (T r) p := by
  have hpow (k : ℕ) : Strong fun r => T r ^ k := by
    induction k with
    | zero => intro u; exact ⟨u,by simp [tendsto_const_nhds]⟩
    | succ k ih =>
      have := strong_mul hT ih h1
      intro u
      obtain ⟨w,hw⟩ := this u
      exact ⟨w,hw.congr fun r => by beta_reduce; rw [pow_succ']⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro u
    obtain ⟨a,ha⟩ := hp u
    obtain ⟨b,hb⟩ := hq u
    exact ⟨a+b,(ha.add hb).congr fun r => by beta_reduce; rw [map_add]; rfl⟩
  | monomial k c =>
    intro u
    obtain ⟨a,ha⟩ := hpow k u
    refine ⟨c • a,(ha.const_smul c).congr fun r => ?_⟩
    beta_reduce
    rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]; rfl

theorem strong_close {T : ℝ → H →L[ℂ] H} (h : ∀ ε > 0, ∃ S : ℝ → H →L[ℂ] H, Strong S ∧ ∀ r, ‖S r - T r‖ ≤ ε) : Strong T := by
  intro u
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  let δ := ε/(3*(‖u‖+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨S,hS,hd⟩ := h δ hδ
  obtain ⟨w,hw⟩ := hS u
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε/3) (by positivity)
  have hclose (r) : dist (T r u) (S r u) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm,← clm_sub]
    refine ((S r - T r).le_opNorm u).trans ?_
    calc ‖S r - T r‖*‖u‖ ≤ δ*(‖u‖+1) := mul_le_mul (hd r) (by linarith) (norm_nonneg _) hδ.le
      _ = ε/3 := by simp only [δ]; field_simp
  refine ⟨N,fun r hr s hs => ?_⟩
  have h₁ := hclose r
  have h₂ := hclose s
  have h₃ := hN r hr s hs
  have h₄ := dist_triangle4 (T r u) (S r u) (S s u) (T s u)
  rw [dist_comm (S s u)] at h₄
  linarith

/-- The exponential as a function of the resolvent. -/
def expo (t y : ℝ) : ℝ := if y ≤ 0 then 0 else Real.exp (-t*(y⁻¹-1))

theorem expo_cont {t : ℝ} (ht : 0 < t) : ContinuousOn (expo t) (Icc 0 1) := by
  intro y hy
  rcases hy.1.eq_or_lt with h | h
  · subst h
    have h0 : expo t 0 = 0 := by simp [expo]
    unfold ContinuousWithinAt
    rw [h0]
    have hl : Tendsto (fun y : ℝ => Real.exp t / t * y) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have : ContinuousAt (fun y : ℝ => Real.exp t / t * y) 0 := by fun_prop
      have h := this.tendsto
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hl
    · exact Eventually.of_forall fun y => by unfold expo; split_ifs <;> positivity
    · filter_upwards [self_mem_nhdsWithin] with y hy
      unfold expo
      split_ifs with h
      · have := hy.1; positivity
      · have hy0 : 0 < y := not_le.mp h
        have e : -t*(y⁻¹-1) = t + -(t/y) := by field_simp; ring
        rw [e,Real.exp_add,Real.exp_neg,div_mul_eq_mul_div,mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h₁ : t/y ≤ Real.exp (t/y) := by linarith [Real.add_one_le_exp (t/y)]
        calc (Real.exp (t/y))⁻¹ ≤ (t/y)⁻¹ := inv_anti₀ (by positivity) h₁
          _ = y/t := inv_div _ _
  · have hc : ContinuousAt (fun y : ℝ => Real.exp (-t*(y⁻¹-1))) y := by
      have : ContinuousAt (fun y : ℝ => y⁻¹) y := continuousAt_inv₀ h.ne'
      fun_prop
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h] with z hz
    unfold expo
    rw [if_neg (not_le.mpr hz)]

theorem exp_cfc {A : H →L[ℂ] H} (h : 0 ≤ A) (t : ℝ) : NormedSpace.exp ((-t) • A) = cfc (fun x : ℝ => Real.exp (-t*x)) A := by
  have hsa : IsSelfAdjoint A := .of_nonneg h
  rw [cfc_comp_const_mul (-t) Real.exp A (by fun_prop)]
  exact (CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all (-t)).smul hsa)).symm

/-- The monotone convergence of the forms gives the convergence of the semigroups. -/
theorem flow_strong {A : ℝ → H →L[ℂ] H} (h0 : ∀ r, 0 ≤ A r) (hm : Monotone A) {t : ℝ} (ht : 0 < t) :
    Strong fun r => NormedSpace.exp ((-t) • A r) := by
  refine strong_close fun ε hε => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (expo t) (expo_cont ht) ε hε
  refine ⟨fun r => Polynomial.aeval (res (A r)) p,strong_poly (res_strong h0 hm) (fun r => res_norm (h0 r)) p,fun r => ?_⟩
  have hsa : IsSelfAdjoint (A r) := .of_nonneg (h0 r)
  have hc := inv_cont (h0 r)
  have hc' : ContinuousOn (fun x : ℝ => p.eval ((1+x)⁻¹)) (spectrum ℝ (A r)) := p.continuous.comp_continuousOn hc
  unfold res
  beta_reduce
  rw [exp_cfc (h0 r),← cfc_map_polynomial p _ (A r),← cfc_sub _ _ (A r) hc' (by fun_prop)]
  refine norm_cfc_le hε.le fun x hx => ?_
  have hx0 := spectrum_nonneg_of_nonneg (h0 r) hx
  have hy : 0 < (1+x)⁻¹ := by positivity
  have := hp (1+x)⁻¹ ⟨hy.le,inv_le_one_of_one_le₀ (by linarith)⟩
  unfold expo at this
  rw [if_neg (not_le.mpr hy),inv_inv,add_sub_cancel_left] at this
  exact this.le

/-- The distance from the start, by the form. -/
theorem flow_start {A : H →L[ℂ] H} (h : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) (u : H) :
    ‖NormedSpace.exp ((-t) • A) u - u‖^2 ≤ t * (⟪A u,u⟫_ℂ).re := by
  have hsa : IsSelfAdjoint A := .of_nonneg h
  let f (x : ℝ) := Real.exp (-t*x) - 1
  have e : NormedSpace.exp ((-t) • A) - 1 = cfc f A := by
    rw [exp_cfc h,cfc_sub _ (fun _ => (1:ℝ)) A (by fun_prop) continuousOn_const,cfc_const_one ℝ A]
  have hsf : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  have h₁ : NormedSpace.exp ((-t) • A) u - u = cfc f A u := by rw [← e]; rfl
  rw [h₁,← self_inner hsf]
  have h₂ : cfc f A * cfc f A ≤ t • A := by
    rw [← cfc_mul f f A (by fun_prop) (by fun_prop)]
    have h₃ : t • A = cfc (fun x : ℝ => t*x) A := by rw [cfc_const_mul t (fun x => x) A,cfc_id' ℝ A]
    rw [h₃]
    refine cfc_mono fun x hx => ?_
    have hx0 := spectrum_nonneg_of_nonneg h hx
    have h₄ : Real.exp (-t*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h₅ := Real.add_one_le_exp (-t*x)
    have h₆ := Real.exp_pos (-t*x)
    simp only [f]
    nlinarith
  refine (form_mono h₂ u).trans (le_of_eq ?_)
  have : (t • A) u = (t:ℂ) • A u := (Complex.coe_smul t (A u)).symm
  rw [this,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]

/-- A symmetric measure of jumps with a bounded total rate. -/
structure Swap {X : Type*} [MeasurableSpace X] (ν : Measure X) (κ : Measure (X × X)) (Λ : ℝ≥0) : Prop where
  sym : κ.map Prod.swap = κ
  fst : κ.map Prod.fst ≤ (Λ : ℝ≥0∞) • ν

end Kinetic.Kac.Fixed
end
