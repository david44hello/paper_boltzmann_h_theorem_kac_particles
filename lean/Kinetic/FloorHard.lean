module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorHardBase
public import Kinetic.FloorHardSpread

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Floor
open Weak Kac.Hard Kac.Free

variable {γ A β : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

theorem ratio_pow (n : ℕ) : (2:ℝ)^n ≤ ((12/11:ℝ)^n)^8 := by
  rw [← pow_mul,mul_comm n 8,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem ratio_two (n : ℕ) : (12/11:ℝ)^(n+1) ≤ 2*2^n := by
  rw [← pow_succ']
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) (n+1)

/-- The lower bound spreads from a ball to all velocities, and becomes a Gaussian. -/
theorem spread_all (h : Cap γ b A) (hβ : 0 < β) (hb : ∀ θ ∈ Icc 0 Real.pi, β ≤ b θ) (h0 : ProbState f₀)
    (hf : conservative (power γ b) f₀ f) {r η T U : ℝ} (hr : 0 < r) (hη : 0 < η) (hT : 0 < T) (hU : 0 ≤ U) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ s ≥ 0, ∀ u : Vel, ‖u‖ ≤ U →
      (∀ t ∈ Icc (s+T/4) (s+T), ∀ᵐ v, ‖v-u‖ ≤ r → η ≤ f t v) → ∀ᵐ v, c*Real.exp (-C*‖v‖^2) ≤ f (s+T) v := by
  obtain ⟨N,hN,hgain⟩ := spread_gain h hβ hb hr
  let L := A*(2+energy f₀)
  have hL : 0 ≤ L := mul_nonneg h.nn (by linarith [energy_nn h0.1])
  let K₁ := L*(1+U+2*r)*T
  let W := Real.exp (-K₁)*(3*T/8)*r^8*N/16^8
  have hW : 0 < W := by positivity
  let Λ := 1/W
  have hΛ : 0 < Λ := by positivity
  have hWΛ : W*Λ = 1 := mul_one_div_cancel hW.ne'
  obtain ⟨a,ha,hsmall⟩ := profile_small hΛ hr hη
  let c₀ := min η Λ
  have hc₀ : 0 < c₀ := lt_min hη hΛ
  refine ⟨c₀*Real.exp (-(2*a*U^2)),by positivity,2*a,by positivity,fun s hs u hu hbase => ?_⟩
  let F := profile Λ a r u
  have hF0 (v) : 0 ≤ F v := profile_nn hΛ.le a r u v
  have step (n : ℕ) : ∀ t ∈ Icc (s+T-(3*T/4)/2^n) (s+T), ∀ᵐ v, r/4 ≤ ‖v-u‖ → ‖v-u‖ ≤ r*(12/11)^n → F v ≤ f t v := by
    induction n with
    | zero =>
      intro t ht
      have ht' : t ∈ Icc (s+T/4) (s+T) := ⟨by have := ht.1; rw [pow_zero,div_one] at this; linarith,ht.2⟩
      filter_upwards [hbase t ht'] with v hv h₁ h₂
      rw [pow_zero,mul_one] at h₂
      exact (hsmall u v h₁).trans (hv h₂)
    | succ n ih =>
      intro t ht
      let P : ℝ := 2^n
      have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
      have hP0 : 0 < P := zero_lt_one.trans_le hP
      let d := (3*T/8)/P
      have hd : 0 < d := by positivity
      have hd2 : (3*T/4)/2^(n+1) = d := by
        simp only [d,P]
        rw [pow_succ]
        field_simp
        norm_num
      have hd3 : (3*T/4)/2^n = 2*d := by
        simp only [d,P]
        field_simp
        norm_num
      have hdT : d ≤ 3*T/8 := div_le_self (by positivity) hP
      rw [hd2] at ht
      rw [hd3] at ih
      let q₁ := (12/11:ℝ)^n
      let q₂ := (12/11:ℝ)^(n+1)
      have hq₁ : 0 < q₁ := by positivity
      have hq₂ : q₂ = q₁*(12/11) := pow_succ _ _
      let ρ := U+r*q₂
      have hρ : 0 ≤ ρ := by positivity
      let Q : Density := {v | r*q₁ ≤ ‖v-u‖ ∧ ‖v-u‖ ≤ r*q₂}.indicator fun v => N*(Λ/16^8*(1+‖v-u‖^2)^4*F v)
      have hnm : Measurable fun v : Vel => ‖v-u‖ := by fun_prop
      have hSm : MeasurableSet {v : Vel | r*q₁ ≤ ‖v-u‖ ∧ ‖v-u‖ ≤ r*q₂} :=
        (measurableSet_le measurable_const hnm).inter (measurableSet_le hnm measurable_const)
      have hcont : Continuous fun v : Vel => N*(Λ/16^8*(1+‖v-u‖^2)^4*F v) := by
        simp only [F,profile]
        fun_prop
      have hQ0 (v) : 0 ≤ Q v := indicator_nonneg (fun x _ => by have := hF0 x; positivity) v
      have hs' : 0 ≤ t-d := by linarith [ht.1]
      have hduh := duhamel h h0 hf hρ hs' (by linarith : t-d ≤ t) (q := Q) (hcont.measurable.indicator hSm) hQ0
        ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).indicator hSm) (fun τ hτ => by
          have hτ' : τ ∈ Icc (s+T-2*d) (s+T) := ⟨by linarith [hτ.1,ht.1],hτ.2.trans ht.2⟩
          have hτ0 : 0 ≤ τ := hs'.trans hτ.1.le
          have hfτ := (sol_state h0 hf hτ0).1
          classical
          let g : Density := fun x => if r/4 ≤ ‖x-u‖ ∧ ‖x-u‖ ≤ r*q₁ then max (f τ x) (F x) else f τ x
          have hg : f τ =ᵐ[volume] g := by
            filter_upwards [ih τ hτ'] with x hx
            simp only [g]
            split_ifs with h₁
            · rw [max_eq_left (hx h₁.1 h₁.2)]
            · rfl
          have hg0 (x) : 0 ≤ g x := by
            simp only [g]
            split_ifs
            · exact (hfτ.2.1 x).trans (le_max_left _ _)
            · exact hfτ.2.1 x
          have hgF {x : Vel} (h₁ : r/4 ≤ ‖x-u‖) (h₂ : ‖x-u‖ ≤ r*q₁) : F x ≤ g x := by
            simp only [g,if_pos (And.intro h₁ h₂)]
            exact le_max_right _ _
          filter_upwards [gain_congr (γ := γ) (b := b) hg] with v hv _
          by_cases hvS : v ∈ {v : Vel | r*q₁ ≤ ‖v-u‖ ∧ ‖v-u‖ ≤ r*q₂}
          · rw [hv]
            simp only [Q,indicator_of_mem hvS]
            have hrv : r ≤ ‖v-u‖ := le_trans (le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))) hvS.1
            have hF := hF0 v
            refine hgain u g v _ hg0 hrv (by positivity) fun x y hx hx' hy hy' hxy => ?_
            have hup {z : Vel} (hz : ‖z-u‖ ≤ (11/12)*‖v-u‖) : ‖z-u‖ ≤ r*q₁ := by
              have := hvS.2
              rw [hq₂] at this
              linarith
            exact (profile_product hΛ.le ha.le hx hy hxy).trans
              (mul_le_mul (hgF (by linarith) (hup hx')) (hgF (by linarith) (hup hy')) (hF0 y) (hg0 x))
          · simp only [Q,indicator_of_notMem hvS,ENNReal.ofReal_zero]
            exact bot_le)
      filter_upwards [hduh,ih t ⟨by linarith [ht.1],ht.2⟩] with v h₁ h₂ h₃ h₄
      rcases le_total ‖v-u‖ (r*q₁) with h₅|h₅
      · exact h₂ h₃ h₅
      have hvS : v ∈ {v : Vel | r*q₁ ≤ ‖v-u‖ ∧ ‖v-u‖ ≤ r*q₂} := ⟨h₅,h₄⟩
      have hvρ : ‖v‖ ≤ ρ := by
        have h₆ := norm_add_le (v-u) u
        rw [sub_add_cancel] at h₆
        have h₇ : ‖v-u‖ ≤ r*q₂ := h₄
        simp only [ρ]
        linarith
      have h₆ := h₁ hvρ
      have h₇ : Q v = N*(Λ/16^8*(1+‖v-u‖^2)^4*F v) := indicator_of_mem hvS _
      rw [h₇,sub_sub_cancel] at h₆
      refine le_trans ?_ h₆
      -- the decay
      have hKd : lossRate A f₀ ρ*d ≤ K₁ := by
        have h₈ : q₂ ≤ 2*P := ratio_two n
        have h₉ : (1+ρ)*d ≤ (1+U+2*r)*T := by
          have e₁ : P*d = 3*T/8 := by simp only [d]; field_simp
          have e₂ : r*q₂*d ≤ r*(2*P)*d := by gcongr
          have e₃ : r*(2*P)*d = 2*r*(3*T/8) := by rw [← e₁]; ring
          have e₄ : (1+U)*d ≤ (1+U)*(3*T/8) := mul_le_mul_of_nonneg_left hdT (by positivity)
          have e₅ : 0 ≤ (1+U)*T := by positivity
          have e₆ : 0 ≤ r*T := by positivity
          calc (1+ρ)*d = (1+U)*d + r*q₂*d := by simp only [ρ]; ring
            _ ≤ (1+U)*(3*T/8) + 2*r*(3*T/8) := add_le_add e₄ (e₂.trans e₃.le)
            _ ≤ _ := by nlinarith
        calc lossRate A f₀ ρ*d = L*((1+ρ)*d) := by simp only [lossRate,L]; ring
          _ ≤ L*((1+U+2*r)*T) := mul_le_mul_of_nonneg_left h₉ hL
          _ = K₁ := by simp only [K₁]; ring
      have hexp : Real.exp (-K₁) ≤ Real.exp (-lossRate A f₀ ρ*d) := Real.exp_le_exp.mpr (by linarith)
      -- the time is long enough
      have htime : (3*T/8)*r^8 ≤ d*(1+‖v-u‖^2)^4 := by
        have h₈ : P ≤ q₁^8 := ratio_pow n
        have h₉ : (r*q₁)^8 ≤ ‖v-u‖^8 := pow_le_pow_left₀ (by positivity) h₅ 8
        have h₁₀ : ‖v-u‖^8 ≤ (1+‖v-u‖^2)^4 := by
          calc ‖v-u‖^8 = (‖v-u‖^2)^4 := by ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 4
        have h₁₁ : r^8*P ≤ (1+‖v-u‖^2)^4 := by
          calc r^8*P ≤ r^8*q₁^8 := by gcongr
            _ = (r*q₁)^8 := by ring
            _ ≤ _ := h₉.trans h₁₀
        have h₁₂ : P*d = 3*T/8 := by simp only [d]; field_simp
        calc (3*T/8)*r^8 = d*(r^8*P) := by rw [← h₁₂]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₁₁ hd.le
      have hFv := hF0 v
      calc F v = W*Λ*F v := by rw [hWΛ,one_mul]
        _ = Real.exp (-K₁)*(((3*T/8)*r^8)*(N*(Λ/16^8)*F v)) := by simp only [W]; ring
        _ ≤ Real.exp (-lossRate A f₀ ρ*d)*((d*(1+‖v-u‖^2)^4)*(N*(Λ/16^8)*F v)) := by
            refine mul_le_mul hexp (mul_le_mul_of_nonneg_right htime (by positivity)) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-lossRate A f₀ ρ*d)*(d*(N*(Λ/16^8*(1+‖v-u‖^2)^4*F v))) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            linarith [(sol_state h0 hf hs').1.2.1 v]
  have hall : ∀ᵐ v, ∀ n : ℕ, r/4 ≤ ‖v-u‖ → ‖v-u‖ ≤ r*(12/11)^n → F v ≤ f (s+T) v :=
    ae_all_iff.mpr fun n => by
      have hpos : 0 < (3*T/4)/2^n := by positivity
      exact step n (s+T) ⟨by linarith,le_rfl⟩
  filter_upwards [hall,hbase (s+T) ⟨by linarith,le_rfl⟩] with v h₁ h₂
  have h₃ : c₀*Real.exp (-a*‖v-u‖^2) ≤ f (s+T) v := by
    rcases le_total ‖v-u‖ r with h₄|h₄
    · refine le_trans ?_ (h₂ h₄)
      refine (mul_le_of_le_one_right hc₀.le (Real.exp_le_one_iff.mpr ?_)).trans (min_le_left _ _)
      nlinarith [sq_nonneg ‖v-u‖]
    · obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 12/11)).eventually_ge_atTop (‖v-u‖/r)).exists
      have h₅ : ‖v-u‖ ≤ r*(12/11)^n := by
        have := (div_le_iff₀ hr).mp hn
        linarith
      refine le_trans ?_ (h₁ n (by linarith) h₅)
      have h₆ : 1 ≤ Real.exp (a*(r/64)^2) := Real.one_le_exp (by positivity)
      have h₇ : 1 ≤ (1+‖v-u‖^2)^4 := one_le_pow₀ (by linarith [sq_nonneg ‖v-u‖])
      calc c₀*Real.exp (-a*‖v-u‖^2) ≤ Λ*Real.exp (-a*‖v-u‖^2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
        _ = Λ*1*(1*Real.exp (-a*‖v-u‖^2)) := by ring
        _ ≤ Λ*Real.exp (a*(r/64)^2)*((1+‖v-u‖^2)^4*Real.exp (-a*‖v-u‖^2)) := by gcongr
  refine le_trans ?_ h₃
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀.le
  have h₄ : ‖v-u‖^2 ≤ 2*‖v‖^2+2*U^2 := by
    have h₅ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2
    have h₆ := pow_le_pow_left₀ (norm_nonneg _) hu 2
    nlinarith [sq_nonneg (‖v‖-‖u‖)]
  have h₅ := mul_le_mul_of_nonneg_left h₄ ha.le
  linarith

/-- A positive continuous angular function lies between two positive constants. -/
theorem cap_of_continuous (h : Kinetic.Hard γ b) (hb : PositiveContinuous b) :
    ∃ A β : ℝ, Cap γ b A ∧ 0 < β ∧ ∀ θ ∈ Icc 0 Real.pi, β ≤ b θ := by
  have hne : (Icc (0:ℝ) Real.pi).Nonempty := ⟨0,le_rfl,Real.pi_pos.le⟩
  obtain ⟨x,hx,hxm⟩ := isCompact_Icc.exists_isMinOn hne hb.1
  obtain ⟨y,hy,hym⟩ := isCompact_Icc.exists_isMaxOn hne hb.1
  exact ⟨b y,b x,⟨h.1,h.2.1,h.2.2.1.1,(hb.2 y hy).le,fun θ hθ => max_le (hb.2 y hy).le (hym hθ)⟩,hb.2 x hx,fun θ hθ => hxm hθ⟩

/-- The Gaussian lower bound of Mouhot, for hard potentials and Maxwell molecules with a positive continuous angular
function. The bounds do not depend on the time. -/
theorem gaussian_floor (h : Kinetic.Hard γ b) (hb : PositiveContinuous b) (h0 : ProbState f₀)
    (hf : conservative (power γ b) f₀ f)
    (hl : ∃ g : Density, Admissible g ∧ Tendsto (fun t => ∫ v, |f t v - g v|) atTop (𝓝 0)) :
    ∀ t₀ > 0, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ t ≥ t₀, ∀ᵐ v, c * Real.exp (-C*‖v‖^2) ≤ f t v := by
  intro t₀ ht₀
  obtain ⟨A,β,hA,hβ,hbβ⟩ := cap_of_continuous h hb
  obtain ⟨r,hr,η,hη,U,hU,hbase⟩ := base hA hβ hbβ h0 hf hl ht₀
  obtain ⟨c,hc,C,hC,hall⟩ := spread_all hA hβ hbβ h0 hf hr hη ht₀ hU
  refine ⟨c,hc,C,hC,fun t ht => ?_⟩
  have hs : t - t₀ ≥ 0 := by linarith
  obtain ⟨u,hu,hu'⟩ := hbase (t-t₀) hs
  have := hall (t-t₀) hs u hu hu'
  rwa [sub_add_cancel] at this

end Kinetic.Kac.Floor
end
