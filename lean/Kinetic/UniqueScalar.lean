module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GibbsState

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

/-- A smooth truncation: the identity up to 16 and zero from 32 on. -/
def cap (p : ℝ) : ℝ := p * (1 - Real.smoothTransition ((p-16)/16))

theorem cap_eq {p : ℝ} (h : p ≤ 16) : cap p = p := by
  rw [cap,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero,mul_one]

theorem cap_zero {p : ℝ} (h : 32 ≤ p) : cap p = 0 := by
  rw [cap,Real.smoothTransition.one_of_one_le (by linarith),sub_self,mul_zero]

theorem cap_smooth : ContDiff ℝ ∞ cap := by
  unfold cap
  exact contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

theorem cap_bounds {p : ℝ} (h : 0 ≤ p) : 0 ≤ cap p ∧ cap p ≤ p ∧ cap p ≤ 32 := by
  have h₁ := Real.smoothTransition.nonneg ((p-16)/16)
  have h₂ := Real.smoothTransition.le_one ((p-16)/16)
  have h₃ : 0 ≤ cap p := mul_nonneg h (by linarith)
  have h₄ : cap p ≤ p := mul_le_of_le_one_right h (by linarith)
  refine ⟨h₃,h₄,?_⟩
  rcases le_total p 32 with hp|hp
  · exact h₄.trans hp
  · rw [cap_zero hp]
    norm_num

theorem cap_deriv_one {p : ℝ} (h : p < 16) : deriv cap p = 1 := by
  have : cap =ᶠ[𝓝 p] fun p => p := by
    filter_upwards [gt_mem_nhds h] with q hq
    exact cap_eq hq.le
  rw [this.deriv_eq]
  exact deriv_id p

theorem cap_deriv_bound : ∃ L, 1 ≤ L ∧ ∀ p, |deriv cap p| ≤ L := by
  have hc : Continuous (deriv cap) := cap_smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (15:ℝ) 33) hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun p => ?_⟩
  rcases lt_or_ge p 16 with h|h
  · rw [cap_deriv_one h,abs_one]
    exact le_max_right _ _
  rcases le_or_gt p 32 with h'|h'
  · exact (hC p ⟨by linarith,by linarith⟩).trans (le_max_left _ _)
  · have : cap =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h'] with q hq
      exact cap_zero hq.le
    rw [this.deriv_eq,deriv_const,abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

theorem cap_lip : ∃ L, 1 ≤ L ∧ ∀ p q, |(p - cap p) - (q - cap q)| ≤ L * |p-q| := by
  obtain ⟨L,hL,hb⟩ := cap_deriv_bound
  refine ⟨1+L,by linarith,fun p q => ?_⟩
  have h₁ : |cap p - cap q| ≤ L * |p-q| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := cap) (s := univ) (C := L)
      (fun x _ => (cap_smooth.differentiable (by simp)).differentiableAt) (fun x _ => hb x) convex_univ
      (mem_univ q) (mem_univ p)
    simpa only [Real.norm_eq_abs] using this
  have h₂ : (p - cap p) - (q - cap q) = (p-q) - (cap p - cap q) := by ring
  rw [h₂]
  have := abs_sub (p-q) (cap p - cap q)
  linarith

theorem root_kl {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * Real.log (p/q) - p + q := by
  have a := Real.sqrt_pos.mpr hp
  have b := Real.sqrt_pos.mpr hq
  have ha := Real.sq_sqrt hp.le
  have hb := Real.sq_sqrt hq.le
  have h₁ : Real.log (p/q) = 2 * Real.log (Real.sqrt p/Real.sqrt q) := by
    rw [← Real.sqrt_div hp.le,Real.log_sqrt (by positivity)]
    ring
  have h₂ := Real.one_sub_inv_le_log_of_pos (div_pos a b)
  rw [inv_div] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*p)
  have h₄ : 2*p*(1 - Real.sqrt q/Real.sqrt p) = 2*p - 2*Real.sqrt p*Real.sqrt q := by
    have : p * (Real.sqrt q/Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
      nth_rewrite 1 [← ha]
      field_simp
    linear_combination (-2)*this
  rw [h₁]
  nlinarith

theorem root_kl_unit {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x - 1)^2 ≤ klFun x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [klFun]
  · have := root_kl hx one_pos
    rw [Real.sqrt_one,div_one] at this
    unfold klFun
    linarith

theorem kl_square {x : ℝ} (hx : 0 ≤ x) (h2 : x ≤ 2) : (x-1)^2 ≤ 6 * klFun x := by
  have h₁ := root_kl_unit hx
  have h₂ := Real.sq_sqrt hx
  have h₃ := Real.sqrt_nonneg x
  have h₄ : (x-1)^2 = (Real.sqrt x-1)^2 * (Real.sqrt x+1)^2 := by
    nth_rewrite 1 [← h₂]
    ring
  have h₅ : (Real.sqrt x+1)^2 ≤ 6 := by nlinarith [sq_nonneg (Real.sqrt x - 3/2)]
  rw [h₄]
  nlinarith [sq_nonneg (Real.sqrt x-1),mul_nonneg (sq_nonneg (Real.sqrt x-1)) (sub_nonneg.mpr h₅)]

theorem kl_large {x : ℝ} (h2 : 2 ≤ x) : x ≤ 12 * klFun x := by
  have hx : 0 ≤ x := by linarith
  have h₁ := root_kl_unit hx
  have h₂ := Real.sq_sqrt hx
  have h₃ : (7/5:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₃)]

/-- The inequality of Young for the relative entropy. -/
theorem kl_young {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) : |x-1| * s ≤ klFun x + (Real.exp s - 1 - s) := by
  have key (y : ℝ) (hy : 0 < y) : 0 ≤ x * Real.log x - x * Real.log y + y - x := by
    rw [← Weak.scaled_kl hy hx]
    exact mul_nonneg hy.le (klFun_nonneg (div_nonneg hx hy.le))
  rcases le_total 1 x with h|h
  · have := key (Real.exp s) (Real.exp_pos _)
    rw [Real.log_exp] at this
    rw [abs_of_nonneg (by linarith),klFun]
    linarith
  · have h₁ := key (Real.exp (-s)) (Real.exp_pos _)
    rw [Real.log_exp] at h₁
    rw [abs_of_nonpos (by linarith),klFun]
    have h₂ : Real.exp (-s) + s ≤ Real.exp s - s := by
      have := Real.self_le_sinh_iff.mpr hs
      rw [Real.sinh_eq] at this
      linarith
    linarith

theorem exp_second {y : ℝ} (hy : 0 ≤ y) : Real.exp y - 1 - y ≤ y^2 * Real.exp y := by
  have h₁ := Real.add_one_le_exp (-y)
  have h₂ : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h₃ := Real.exp_pos y
  have h₄ := mul_le_mul_of_nonneg_left h₁ h₃.le
  rw [h₂] at h₄
  nlinarith [Real.add_one_le_exp y]

theorem exp_first {y Λ : ℝ} (hy : |y| ≤ Λ) : |Real.exp y - 1| ≤ Real.exp Λ * |y| := by
  have h₀ := Real.exp_le_exp.mpr (le_abs_self y |>.trans hy)
  have h₁ : (1:ℝ) ≤ Real.exp Λ := Real.one_le_exp ((abs_nonneg _).trans hy)
  rcases le_total 0 y with h|h
  · have h₂ := Real.add_one_le_exp (-y)
    have h₃ : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos y).le
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp y]),abs_of_nonneg h]
    nlinarith
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h]),abs_of_nonpos h]
    nlinarith [Real.add_one_le_exp y]

/-- The production together with a perturbation, for one pair of values and without a cut. -/
theorem collision_far {x y G Δ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -((x-y) * Real.log (x/y)) - (x-y)*Δ ≤ x*(Real.exp Δ-1) + y*(Real.exp (-Δ)-1) := by
  have h₁ := root_kl hx (mul_pos hy (Real.exp_pos (-Δ)))
  have h₂ := root_kl hy (mul_pos hx (Real.exp_pos Δ))
  have e₁ : Real.log (x/(y*Real.exp (-Δ))) = Real.log (x/y) + Δ := by
    rw [Real.log_div hx.ne' (by positivity),Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp,
      Real.log_div hx.ne' hy.ne']
    ring
  have e₂ : Real.log (y/(x*Real.exp Δ)) = -Real.log (x/y) - Δ := by
    rw [Real.log_div hy.ne' (by positivity),Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp,
      Real.log_div hx.ne' hy.ne']
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have := (sq_nonneg _).trans h₁
  have := (sq_nonneg _).trans h₂
  linarith

/-- The same with the cut of large values. The price is quadratic in the perturbation. -/
theorem collision_near (Λ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x y G Δ : ℝ, 0 < x → 0 < y → 0 < G → |Δ| ≤ Λ →
    -((x-y) * Real.log (x/y)) - (x-y)*Δ ≤ G*cap (x/G)*(Real.exp Δ-1) +
      (G*Real.exp Δ)*cap (y/(G*Real.exp Δ))*(Real.exp (-Δ)-1) +
      C * Δ^2 * (max (x-8*G) 0 + max (y-8*(G*Real.exp Δ)) 0) := by
  obtain ⟨L,hL,hcap⟩ := cap_lip
  refine ⟨2*L^2*(Real.exp Λ)^2*Real.exp Λ,by positivity,fun x y G Δ hx hy hG hΔ => ?_⟩
  have hE := Real.exp_pos Δ
  set E := Real.exp Δ with hEd
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hΔ
  have hEE : E * Real.exp (-Δ) = 1 := by rw [hEd,← Real.exp_add]; simp
  have hEl : 1 ≤ Real.exp Λ * E := by
    rw [hEd,← Real.exp_add]
    exact Real.one_le_exp (by linarith [neg_abs_le Δ])
  let p := x/G
  let q := y/(G*E)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have ex : x = G*p := by simp only [p]; field_simp
  have ey : y = G*E*q := by simp only [q]; field_simp
  have hl : Real.log (x/y) = Real.log (p/q) - Δ := by
    have : x/y = (p/q)/E := by rw [ex,ey]; field_simp
    rw [this,Real.log_div (by positivity) hE.ne',hEd,Real.log_exp]
  have hl' : Real.log (q/p) = -Real.log (p/q) := by rw [← Real.log_inv,inv_div]
  have k₁ := root_kl hp hq
  have k₂ := root_kl hq hp
  rw [hl'] at k₂
  have k₂' : 0 ≤ q * -Real.log (p/q) - q + p := (sq_nonneg _).trans k₂
  -- the reduced inequality
  have red : (E-1)*((p - cap p) - (q - cap q)) ≤ (p * Real.log (p/q) - p + q) +
      E*(q * -Real.log (p/q) - q + p) + 2*L^2*(Real.exp Λ)^2*Real.exp Λ*Δ^2*(max (p-8) 0 + E*max (q-8) 0) := by
    have hm₁ := le_max_right (p-8) 0
    have hm₂ := le_max_right (q-8) 0
    have hEk := mul_nonneg hE.le k₂'
    by_cases h : p ≤ 16 ∧ q ≤ 16
    · rw [cap_eq h.1,cap_eq h.2]
      have h₁ := (sq_nonneg _).trans k₁
      have : 0 ≤ 2*L^2*(Real.exp Λ)^2*Real.exp Λ*Δ^2*(max (p-8) 0 + E*max (q-8) 0) := by positivity
      simp only [sub_self,mul_zero]
      linarith
    · have hs : p + q ≤ 4*(max (p-8) 0 + max (q-8) 0) := by
        have h₁ := le_max_left (p-8) 0
        have h₂ := le_max_left (q-8) 0
        rcases not_and_or.mp h with h'|h' <;> push Not at h' <;> rcases le_total p q with h''|h'' <;> linarith
      set a := Real.sqrt p
      set b := Real.sqrt q
      have ha : a^2 = p := Real.sq_sqrt hp.le
      have hb : b^2 = q := Real.sq_sqrt hq.le
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have h₁ := hcap p q
      have h₂ := exp_first hΔ
      rw [← hEd] at h₂
      have h₃ : |p-q| = |a-b| * (a+b) := by
        rw [← abs_of_nonneg (add_nonneg ha0 hb0),← abs_mul]
        congr 1
        rw [← ha,← hb]
        ring
      have h₄ : (E-1)*((p - cap p) - (q - cap q)) ≤ (Real.exp Λ * |Δ|)*(L*(|a-b| * (a+b))) := by
        rw [← h₃]
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity))
      have h₅ : (Real.exp Λ * |Δ|)*(L*(|a-b| * (a+b))) ≤ (a-b)^2 + (Real.exp Λ * |Δ| * L)^2*(p+q)/2 := by
        have e₁ := sq_nonneg (|a-b| - (Real.exp Λ * |Δ| * L)*(a+b)/2)
        have e₂ := sq_abs (a-b)
        have e₃ : (a+b)^2 ≤ 2*(p+q) := by rw [← ha,← hb]; nlinarith [sq_nonneg (a-b)]
        have e₄ := mul_le_mul_of_nonneg_left e₃ (sq_nonneg (Real.exp Λ * |Δ| * L))
        nlinarith
      have h₆ : (Real.exp Λ * |Δ| * L)^2 = L^2*(Real.exp Λ)^2*Δ^2 := by
        rw [mul_pow,mul_pow,sq_abs]
        ring
      have h₇ : max (p-8) 0 + max (q-8) 0 ≤ Real.exp Λ*(max (p-8) 0 + E*max (q-8) 0) := by
        have i₁ : 1*max (p-8) 0 ≤ Real.exp Λ*max (p-8) 0 :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp hΛ) hm₁
        have i₂ : 1*max (q-8) 0 ≤ (Real.exp Λ*E)*max (q-8) 0 := mul_le_mul_of_nonneg_right hEl hm₂
        linarith
      have h₈ : (Real.exp Λ * |Δ| * L)^2*(p+q)/2 ≤
          2*L^2*(Real.exp Λ)^2*Real.exp Λ*Δ^2*(max (p-8) 0 + E*max (q-8) 0) := by
        rw [h₆]
        have i₀ : 0 ≤ L^2*(Real.exp Λ)^2*Δ^2 := by positivity
        have i₁ := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left h₇ (by norm_num : (0:ℝ) ≤ 4))) i₀
        linarith
      linarith
  have m₁ : max (x-8*G) 0 = G*max (p-8) 0 := by
    rw [mul_max_of_nonneg _ _ hG.le,mul_zero]
    congr 1
    rw [ex]
    ring
  have m₂ : max (y-8*(G*E)) 0 = G*(E*max (q-8) 0) := by
    have hh : G*(E*max (q-8) 0) = (G*E)*max (q-8) 0 := by ring
    rw [hh,mul_max_of_nonneg _ _ (mul_pos hG hE).le,mul_zero]
    congr 1
    linear_combination ey
  rw [m₁,m₂,hl]
  change -((x-y)*(Real.log (p/q)-Δ)) - (x-y)*Δ ≤ G*cap p*(E-1) + (G*E)*cap q*(Real.exp (-Δ)-1) + _
  have := mul_le_mul_of_nonneg_left red hG.le
  have e₃ : (G*E)*cap q*(Real.exp (-Δ)-1) = G*cap q*(1-E) := by linear_combination (G*cap q)*hEE
  have e₄ : (x-y)*(Real.log (p/q)-Δ) = G*(p-E*q)*(Real.log (p/q)-Δ) := by rw [ex,ey]; ring
  have e₅ : (x-y)*Δ = G*(p-E*q)*Δ := by rw [ex,ey]; ring
  rw [e₃,e₄,e₅]
  linarith

/-- The Landau case at one point. -/
theorem landau_point_cap : ∃ C, 0 ≤ C ∧ ∀ (x G : ℝ) (a b : Vel), 0 ≤ x → (x = 0 → a = 0) → 0 < G →
    -(‖a‖^2/x) + inner ℝ a b ≤ -(deriv cap (x/G) * inner ℝ (a - x • b) b) +
      C * ‖b‖^2 * max (x-8*G) 0 := by
  obtain ⟨L,hL,hb⟩ := cap_deriv_bound
  refine ⟨(1+L)^2,by positivity,fun x G a b hx h0 hG => ?_⟩
  have hm := le_max_right (x-8*G) 0
  rcases hx.eq_or_lt with rfl|hx
  · rw [h0 rfl]
    simp
    positivity
  have hin : inner ℝ (a - x • b) b = inner ℝ a b - x*‖b‖^2 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hc := abs_real_inner_le_norm a b
  have ha : ‖a‖^2/x*x = ‖a‖^2 := by field_simp
  set s := ‖a‖^2/x
  rw [hin]
  rcases lt_or_ge (x/G) 16 with h|h
  · rw [cap_deriv_one h]
    have h₁ : 0 ≤ ‖a - x • b‖^2 := sq_nonneg _
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hx.le] at h₁
    have h₂ : 0 ≤ x*(s - 2*inner ℝ a b + x*‖b‖^2) := by nlinarith
    have h₃ := nonneg_of_mul_nonneg_right h₂ hx
    have : 0 ≤ (1+L)^2*‖b‖^2*max (x-8*G) 0 := by positivity
    linarith
  · set t := deriv cap (x/G)
    have ht : |t| ≤ L := hb _
    have hxG : 16*G ≤ x := (le_div_iff₀ hG).mp h
    have h₁ : x ≤ 2*max (x-8*G) 0 := by linarith [le_max_left (x-8*G) 0]
    have h₂ : (1-t)^2 ≤ (1+L)^2 := by
      have := abs_le.mp ht
      exact sq_le_sq' (by linarith) (by linarith)
    have h₃ : 0 ≤ ‖a - ((1+t)/2*x) • b‖^2 := sq_nonneg _
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₃
    have h₄ : 0 ≤ x*(s - (1+t)*inner ℝ a b + ((1+t)/2)^2*x*‖b‖^2) := by nlinarith
    have h₅ := nonneg_of_mul_nonneg_right h₄ hx
    have h₆ : (1-t)^2/4*(x*‖b‖^2) ≤ (1+L)^2*‖b‖^2*max (x-8*G) 0 := by
      have i₁ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖b‖)
      have i₂ : 0 ≤ x*‖b‖^2 := by positivity
      have i₃ := mul_le_mul_of_nonneg_right h₂ i₂
      have i₄ := mul_le_mul_of_nonneg_left i₁ (sq_nonneg (1+L))
      have i₅ : 0 ≤ (1+L)^2*(x*‖b‖^2) := by positivity
      linarith
    have h₇ : ((1+t)/2)^2*x*‖b‖^2 - t*(x*‖b‖^2) = (1-t)^2/4*(x*‖b‖^2) := by ring
    linarith

end Unique

end Kinetic
end
