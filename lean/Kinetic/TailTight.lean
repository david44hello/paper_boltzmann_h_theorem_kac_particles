module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {γ M : ℝ} {f : Path} {K : Dynamics}

/-- In a long window of time the energy between two levels is small at some time. -/
theorem window_real {E Y P : ℝ → ℝ} {c C κ τ M' q F B s t : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hst : s < t) (hτ : t - s = τ) (hYi : IntegrableOn Y (Ioc s t))
    (hlow : ∀ r ∈ Ioc s t, M' ≤ q * Y r)
    (hE : E t ≤ E s - c * (∫ r in Ioc s t, Y r) + C * (∫ r in Ioc s t, P r) + C * ((t-s) * F))
    (hE0 : 0 ≤ E t) (hEs : E s ≤ B) (hP : C * (∫ r in Ioc s t, P r) ≤ κ) (hF : C * (τ * F) ≤ c * (τ * M'/q)/2)
    (hbig : 2*(B + κ + 1) ≤ c * (τ * M'/q)) : False := by
  have hint : τ * M'/q ≤ ∫ r in Ioc s t, Y r := by
    have h₁ : (∫ _ in Ioc s t, M'/q) ≤ ∫ r in Ioc s t, Y r := by
      refine integral_mono_ae (integrable_const _) hYi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [div_le_iff₀ hq,mul_comm]
      exact hlow r hr
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst.le,hτ] at h₁
    linarith [mul_div_assoc τ M' q]
  have := mul_le_mul_of_nonneg_left hint hc.le
  rw [hτ] at hE
  linarith

/-- The energy at large velocities is small, uniformly in time. This bound holds for all times. -/
theorem Settled.high_uniform (h : Settled γ K f M) :
    ∃ R₁ N C : ℝ, 1 ≤ R₁ ∧ 0 ≤ N ∧ 0 ≤ C ∧ ∀ R, R₁ ≤ R → ∀ t, 0 ≤ t →
      highEnergy f R t ≤ highEnergy f R 0 + N/Real.sqrt R + C * rare γ K f R := by
  obtain ⟨A,c,C,hA,hc,hC,hd⟩ := descent h.low h.neg h.active h.pos h.nn
  have hM := h.nn
  let M' := M*(1+A^8)
  have hM' : 0 < M' := by have : 0 < A := by linarith
                          positivity
  let D := rare γ K f 1
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let κ := 2*(M + C*D + 1)/(c*M')
  have hκ : 0 < κ := by positivity
  let R₁ := max A ((4*C/(c*M'))^2 + 1)
  have hR₁A : A ≤ R₁ := le_max_left _ _
  have hrare (R : ℝ) (hR : 1 ≤ R) : rare γ K f R ≤ D := by
    refine ENNReal.toReal_mono (h.rare_fin 1).ne ?_
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    exact part_anti (h.adm (le_of_lt ht)) one_pos hR
  let N := 18*M' + 2*C*κ
  have hN : 0 ≤ N := by positivity
  -- basic facts at one level
  have basic (R : ℝ) (hR : R₁ ≤ R) : 1 ≤ R ∧ 0 < Real.sqrt R ∧ 1 ≤ delay γ R ∧
      C * (κ * (Real.sqrt R * delay γ R) * fade γ R) ≤ 2*C*κ/Real.sqrt R ∧ 4*C/(c*M') ≤ Real.sqrt R := by
    have hR1 : 1 ≤ R := hA.trans (hR₁A.trans hR)
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
    obtain ⟨d₁,d₂⟩ := delay_facts h.low h.neg hR1
    refine ⟨hR1,hs,d₁,?_,?_⟩
    · have := mul_le_mul_of_nonneg_left d₂ (by positivity : 0 ≤ C*κ)
      calc C * (κ * (Real.sqrt R * delay γ R) * fade γ R) =
            C*κ*(Real.sqrt R * delay γ R * fade γ R) := by ring
        _ ≤ C*κ*(2/Real.sqrt R) := this
        _ = _ := by ring
    · refine Real.le_sqrt_of_sq_le ?_
      have : (4*C/(c*M'))^2 + 1 ≤ R := (le_max_right _ _).trans hR
      linarith
  -- the energy after a short time
  have short (R : ℝ) (hR : R₁ ≤ R) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
      (hτ : t - s ≤ κ * (Real.sqrt R * delay γ R)) :
      highEnergy f R t ≤ highEnergy f R s + C * (∫ r in Ioc s t, (partK γ K R (f r)).toReal) +
        2*C*κ/Real.sqrt R := by
    obtain ⟨b₁,b₂,b₃,b₄,_⟩ := basic R hR
    rcases hst.eq_or_lt with he|he
    · subst he
      have : 0 ≤ 2*C*κ/Real.sqrt R := by positivity
      simp only [Ioc_self,setIntegral_empty,mul_zero,add_zero]
      linarith
    · obtain ⟨_,hE⟩ := h.high_change hA hd (hR₁A.trans hR) hs he
      have hY : 0 ≤ ∫ r in Ioc s t, tailSize γ A R (f r) := setIntegral_nonneg measurableSet_Ioc
        fun r hr => tail_nn (h.adm (hs.trans hr.1.le))
      have hf := fade_nn γ (by linarith : 0 < R)
      have h₁ : C * ((t-s) * fade γ R) ≤ C * (κ * (Real.sqrt R * delay γ R) * fade γ R) := by gcongr
      have h₂ := mul_nonneg hc.le hY
      linarith
  -- a good time in each long window
  have good (R : ℝ) (hR : R₁ ≤ R) (t : ℝ) (ht : κ * (Real.sqrt R * delay γ R) ≤ t) :
      ∃ s, 0 ≤ s ∧ s ≤ t ∧ t - s ≤ κ * (Real.sqrt R * delay γ R) ∧
        highEnergy f R s ≤ highEnergy f (2*R) s + 18*M'/Real.sqrt R := by
    obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := basic R hR
    let τ := κ * (Real.sqrt R * delay γ R)
    have hτ : 0 < τ := by positivity
    by_contra hn
    push Not at hn
    have hs0 : 0 ≤ t - τ := sub_nonneg.mpr ht
    obtain ⟨hYi,hE⟩ := h.high_change hA hd (hR₁A.trans hR) hs0 (by linarith : t - τ < t)
    have hrate : τ * (M'/Real.sqrt R)/delay γ R = κ*M' := by
      simp only [τ]
      field_simp
    have hdc := h.rare_bound (t := t) hs0 R
    refine window_real (E := highEnergy f R) (Y := fun r => tailSize γ A R (f r))
      (P := fun r => (partK γ K R (f r)).toReal) (M' := M'/Real.sqrt R) (q := delay γ R) (τ := τ) (F := fade γ R)
      (B := M) (κ := C*D) hc (by linarith) (by linarith) (by ring) hYi (fun r hr => ?_) hE
      (h.high_bounds b₁ (by linarith)).1 (h.high_bounds b₁ hs0).2 ?_ ?_ ?_
    · have hr0 : 0 ≤ r := hs0.trans hr.1.le
      have h₁ := hn r hr0 hr.2 (by linarith [hr.1])
      have h₂ := (h.high_step hA (hR₁A.trans hR) hr0).2
      have e : 18*M'/Real.sqrt R = 18*(M'/Real.sqrt R) := by ring
      rw [e] at h₁
      change _ ≤ 9 * (delay γ R * tailSize γ A R (f r) + M'/Real.sqrt R) at h₂
      linarith
    · exact mul_le_mul_of_nonneg_left (hdc.trans (hrare R b₁)) hC
    · rw [hrate]
      refine b₄.trans ?_
      rw [div_le_iff₀ (by positivity)] at b₅
      rw [div_le_iff₀ b₂]
      have := mul_le_mul_of_nonneg_left b₅ hκ.le
      linarith
    · rw [hrate]
      refine le_of_eq ?_
      simp only [κ]
      field_simp
  -- induction over the levels
  have climb : ∀ n : ℕ, ∀ R, R₁ ≤ R → ∀ t, 0 ≤ t → t < κ * Real.sqrt ((2:ℝ)^n*R) → highEnergy f R t ≤
      highEnergy f R 0 + 4*N/Real.sqrt R + C * ∫ r in Ioc 0 t, (partK γ K R (f r)).toReal := by
    intro n
    induction n with
    | zero =>
      intro R hR t ht hlt
      obtain ⟨b₁,b₂,b₃,_,_⟩ := basic R hR
      rw [pow_zero,one_mul] at hlt
      have h₁ : t - 0 ≤ κ * (Real.sqrt R * delay γ R) := by
        rw [sub_zero]
        refine hlt.le.trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
        exact le_mul_of_one_le_right b₂.le b₃
      have h₂ := short R hR 0 t le_rfl ht h₁
      have h₃ : 2*C*κ/Real.sqrt R ≤ 4*N/Real.sqrt R := by
        refine div_le_div_of_nonneg_right ?_ b₂.le
        have : 0 ≤ 2*C*κ := by positivity
        simp only [N]
        linarith
      linarith
    | succ n ih =>
      intro R hR t ht hlt
      obtain ⟨b₁,b₂,b₃,_,_⟩ := basic R hR
      have hNR : 2*C*κ/Real.sqrt R + 18*M'/Real.sqrt R = N/Real.sqrt R := by
        simp only [N]
        ring
      rcases le_total t (κ * (Real.sqrt R * delay γ R)) with hτ|hτ
      · have h₂ := short R hR 0 t le_rfl ht (by rwa [sub_zero])
        have h₃ : 2*C*κ/Real.sqrt R ≤ 4*N/Real.sqrt R := by
          refine div_le_div_of_nonneg_right ?_ b₂.le
          have : 0 ≤ 2*C*κ := by positivity
          simp only [N]
          linarith
        linarith
      · obtain ⟨s,hs0,hst,hsτ,hs⟩ := good R hR t hτ
        have h₁ := short R hR s t hs0 hst hsτ
        have hR2 : R₁ ≤ 2*R := by linarith
        have h₂ := ih (2*R) hR2 s hs0 (hst.trans_lt (by
          rw [show (2:ℝ)^n*(2*R) = 2^(n+1)*R by ring]
          exact hlt))
        have h₃ := (h.high_step hA (hR₁A.trans hR) (le_refl (0:ℝ))).1
        have h₄ : 4*N/Real.sqrt (2*R) ≤ 3*N/Real.sqrt R := by
          have hs2 : 4/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
          rw [Real.sqrt_mul (by norm_num),div_le_div_iff₀ (by positivity) b₂]
          have := mul_le_mul_of_nonneg_right hs2 b₂.le
          nlinarith [mul_nonneg hN b₂.le]
        have hP0 := h.parts (s := 0) (t := s) le_rfl R
        have hP2 := h.parts (s := 0) (t := s) le_rfl (2*R)
        have h₅ : (∫ r in Ioc 0 s, (partK γ K (2*R) (f r)).toReal) ≤
            ∫ r in Ioc 0 s, (partK γ K R (f r)).toReal := by
          rcases hs0.eq_or_lt with hz|hz
          · rw [← hz]
            simp
          · have hsol := h.sol s hz
            refine integral_mono_ae hP2 hP0 ?_
            filter_upwards [ae_lt_top' (sol_measurable (admits_of_active h.active) hsol) (sol_data hsol).2.ne,
              ae_restrict_mem measurableSet_Ioc] with r hr hm
            have hu := h.adm hm.1.le
            exact ENNReal.toReal_mono ((part_le_total hu hr R).trans_lt hr).ne
              (part_anti hu (by linarith) (by linarith))
        have h₆ : (∫ r in Ioc 0 t, (partK γ K R (f r)).toReal) =
            (∫ r in Ioc 0 s, (partK γ K R (f r)).toReal) + ∫ r in Ioc s t, (partK γ K R (f r)).toReal := by
          rw [← Ioc_union_Ioc_eq_Ioc hs0 hst,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
            measurableSet_Ioc hP0 (h.parts hs0 R)]
        have h₇ := mul_le_mul_of_nonneg_left h₅ hC
        rw [h₆]
        have e : 4*N/Real.sqrt R = 3*N/Real.sqrt R + N/Real.sqrt R := by ring
        rw [e]
        linarith
  refine ⟨R₁,4*N,C,hA.trans hR₁A,by positivity,hC,fun R hR t ht => ?_⟩
  obtain ⟨b₁,b₂,_,_,_⟩ := basic R hR
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((t/κ)^2) (by norm_num : (1:ℝ) < 2)
  have hlt : t < κ * Real.sqrt ((2:ℝ)^n*R) := by
    have h₁ : t/κ < Real.sqrt ((2:ℝ)^n*R) := by
      refine Real.lt_sqrt_of_sq_lt (hn.trans_le ?_)
      exact le_mul_of_one_le_right (by positivity) b₁
    rwa [div_lt_iff₀ hκ,mul_comm] at h₁
  have h₁ := climb n R hR t ht hlt
  have h₂ := mul_le_mul_of_nonneg_left (h.rare_bound (t := t) (le_refl (0:ℝ)) R) hC
  linarith

/-- No energy escapes to infinity: the tails are small uniformly for all times. -/
theorem Settled.tight (h : Settled γ K f M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ t, 0 ≤ t → ∫ v, (if ρ ≤ ‖v‖ then 1+‖v‖^2 else 0) * f t v ≤ ε := by
  obtain ⟨R₁,N,C,hR₁,hN,hC,hall⟩ := h.high_uniform
  let R (n : ℕ) : ℝ := R₁ + n
  have hR (n) : R₁ ≤ R n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hR1 (n) : 1 ≤ R n := hR₁.trans (hR n)
  have hRl : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hu₀ := h.adm (le_refl (0:ℝ))
  have h₁ : Tendsto (fun n => highEnergy f (R n) 0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Vel))
      (F := fun n v => above (R n) v * f 0 v) (f := fun _ => 0) (fun v => ‖v‖^2 * f 0 v)
      (fun n => ((above_meas _ (hR1 n)).mul hu₀.1).aestronglyMeasurable) hu₀.2.2.2 (fun n => ae_of_all _ fun v => by
        obtain ⟨a,b⟩ := above_bounds (by linarith [hR1 n] : 0 < R n) v
        rw [Real.norm_of_nonneg (mul_nonneg a (hu₀.2.1 v))]
        exact mul_le_mul_of_nonneg_right b (hu₀.2.1 v)) (ae_of_all _ fun v => by
        have k₁ : Tendsto (fun n => above (R n) v) atTop (𝓝 0) := by
          have k₂ : Tendsto (fun n => ‖v‖^4/(R n)^2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hRl)
          refine squeeze_zero' (Eventually.of_forall fun n => (above_bounds (by linarith [hR1 n]) v).1)
            ?_ k₂
          filter_upwards [hRl.eventually_ge_atTop (‖v‖+1)] with n hn
          have hRn : 0 < R n := by linarith [hR1 n]
          rw [above_eq hRn]
          have hx := sq_nonneg (‖v‖/R n)
          have hx1 : (‖v‖/R n)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hRn).mpr (by linarith))
          have hl : lev ((‖v‖/R n)^2) ≤ ((‖v‖/R n)^2)^2 := by
            set x := (‖v‖/R n)^2
            have k : lev x ≤ x^4 := div_le_self (by positivity) (one_le_pow₀ (by linarith))
            have : x^4 ≤ x^2 := pow_le_pow_of_le_one hx hx1 (by norm_num)
            linarith
          calc R n^2 * lev ((‖v‖/R n)^2) ≤ R n^2 * ((‖v‖/R n)^2)^2 := by gcongr
            _ = _ := by field_simp
        simpa using k₁.mul_const (f 0 v))
    rw [integral_zero] at this
    exact this
  have h₂ : Tendsto (fun n => N/Real.sqrt (R n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hRl)
  have h₃ := (h.rare_vanish hRl hR1).const_mul C
  have h₄ := (h₁.add h₂).add h₃
  simp only [mul_zero,add_zero] at h₄
  obtain ⟨n,hn⟩ := (h₄.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))).exists
  refine ⟨R n,hR1 n,fun t ht => ?_⟩
  have hu := h.adm ht
  have hRn : 0 < R n := by linarith [hR1 n]
  have h₅ := hall (R n) (hR n) t ht
  have hsm : Measurable (fun v : Vel => if R n ≤ ‖v‖ then 1+‖v‖^2 else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_norm) (by fun_prop) measurable_const
  have hpt (v : Vel) : (if R n ≤ ‖v‖ then 1+‖v‖^2 else 0) * f t v ≤ 16 * (above (R n) v * f t v) := by
    obtain ⟨a,_⟩ := above_bounds hRn v
    have hv := hu.2.1 v
    split_ifs with hh
    · have k₁ := above_large hRn v hh
      have k₂ : 1 ≤ ‖v‖^2 := one_le_pow₀ ((hR1 n).trans hh)
      have := mul_le_mul_of_nonneg_right (by linarith : 1+‖v‖^2 ≤ 16 * above (R n) v) hv
      linarith
    · rw [zero_mul]
      positivity
  have i₁ := (above_int (hR1 n) hu).const_mul 16
  have i₂ : Integrable (fun v => (if R n ≤ ‖v‖ then 1+‖v‖^2 else 0) * f t v) :=
    i₁.mono' (hsm.mul hu.1).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> positivity) (hu.2.1 v))]
      exact hpt v)
  have := integral_mono i₂ i₁ hpt
  rw [integral_const_mul] at this
  change _ ≤ 16 * highEnergy f (R n) t at this
  linarith

end Tail

end Kinetic
end
