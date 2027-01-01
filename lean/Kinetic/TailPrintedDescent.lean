module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedFlow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze Weak

variable {b : ℝ → ℝ} {γ A K R M N η : ℝ} {u : Density}

theorem soft_good (hb : Good b) : Soft b := ⟨hb.meas,hb.nn,hb.fin⟩

theorem trim_moment (hb : Good b) (η : ℝ) : bowMoment (trim η b) ≤ bowMoment b := by
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
  have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
  have := trim_le hb.nn η θ
  gcongr

theorem soft_trim (hb : Good b) (η : ℝ) : Soft (trim η b) := ⟨trim_meas hb.meas η,trim_nn hb.nn η,(trim_moment hb η).trans_lt hb.fin⟩

/-- The far bound for one pair of velocities. -/
theorem far_velocities (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (hη : 0 < η) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : 2^33*ρ ≤ A) {ζ : Pair → ℝ} (hζ : Split K ζ) (v w : Vel) (hvw : v ≠ w) (hwv : ‖w‖ ≤ ‖v‖) {p : Pair}
    (hpk : ‖p.2‖ = ‖v-w‖) (hf : fast p = ‖v‖) (hs : slow p = ‖w‖) :
    farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) ≤
      (1+‖w‖^2)*((2^86/A^2+2^35/K^2)*speedRate γ b A R v + 2^15*(bowMoment b).toReal*A^12/R^10*(1+‖v‖^2)) -
      1/2^31*((if A ≤ ‖v‖ ∧ ‖v‖^2 ≤ N-ρ^2 then ‖v‖^γ*levelRate (trim η b) R ‖v‖ else 0)*(if ‖w‖ ≤ ρ then 1 else 0)) := by
  have hR0 : 0 < R := by linarith
  have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
  have hk' : p.2 ≠ 0 := norm_pos_iff.mp (by rw [hpk]; exact hk)
  have hSb := soft_good hb
  have hSt := soft_trim hb η
  obtain ⟨a₂,a₁,a₃⟩ := pair_rate_bounds hSt (trim_rate hb hη) hR0 p hk'
  rw [hf] at a₁ a₂ a₃
  rw [hs] at a₂
  rw [hpk] at a₃ ⊢
  obtain ⟨z₀,z₁,z₂⟩ := farZ_bounds hζ N p
  obtain ⟨b₁,b₂,b₃⟩ := rate_bounds hSb hR0 (norm_nonneg v)
  have hE : Tail.pairEnergy p = ‖v‖^2+‖w‖^2 := by
    have : Tail.pairEnergy p = (fast p)^2+(slow p)^2 := by
      unfold Tail.pairEnergy fast slow
      rcases le_total ‖p.1 + (1/2:ℝ) • p.2‖ ‖p.1 - (1/2:ℝ) • p.2‖ with h | h
      · rw [max_eq_right h,min_eq_left h]; ring
      · rw [max_eq_left h,min_eq_right h]
    rw [this,hf,hs]
  refine far_one_pair hl hg hK hA hR hρ0 hρ (norm_nonneg w) hwv (norm_sub_norm_le v w) (norm_sub_le v w) hk z₀ z₁ (fun h => ?_)
    (fun h₁ h₂ h₃ => ?_) (rate_bounds hSt hR0 (norm_nonneg v)).1 (rate_mono hSb hSt (trim_le hb.nn η) hR0 (norm_nonneg v))
    (ENNReal.toReal_nonneg) (ENNReal.toReal_mono hb.fin.ne (trim_moment hb η)) (kappaLevel_nn R ‖v‖) b₃ (b₂.trans ?_) a₁ a₂ a₃
  · unfold farZ; rw [hζ.small p (by rw [hpk]; exact h),zero_mul]
  · unfold farZ
    have h₄ : ‖w‖^2 ≤ ρ^2 := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
    rw [hζ.large p (by rw [hpk]; exact h₁),if_pos (by rw [hE]; linarith),mul_one]
  · have := rise1_pow (show 0 ≤ ‖v‖^2/R^2 by positivity)
    gcongr

/-- The far part after integration. -/
theorem far_total (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (hη : 0 < η) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : 2^33*ρ ≤ A) {ζ : Pair → ℝ} (hζ : Split K ζ) (hu : Admissible u) (h1 : mass u = 1)
    (hM : mass u + energy u ≤ M) (hr : 2*M ≤ ρ^2)
    (hi : Integrable fun p : Pair => farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) * binaryDensity u p) :
    (∫ p : Pair, farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) * binaryDensity u p) ≤
      2*M*(2^86/A^2+2^35/K^2) * (∫ v, speedRate γ b A R v * u v) -
      1/2^31 * (∫ v, (if A ≤ ‖v‖ ∧ ‖v‖^2 ≤ N-ρ^2 then ‖v‖^γ*levelRate (trim η b) R ‖v‖ else 0) * u v) +
      2*M^2*(2^15*(bowMoment b).toReal*A^12/R^10) := by
  have hA1 : 1 ≤ A := by linarith
  have hR0 : 0 < R := by linarith
  have hS : 0 ≤ (bowMoment b).toReal := ENNReal.toReal_nonneg
  have hSb := soft_good hb
  have hSt := soft_trim hb η
  have hg0' (v : Vel) : 0 ≤ (if A ≤ ‖v‖ ∧ ‖v‖^2 ≤ N-ρ^2 then ‖v‖^γ*levelRate (trim η b) R ‖v‖ else 0) := by
    split_ifs
    · exact mul_nonneg (by positivity) (rate_bounds hSt hR0 (norm_nonneg v)).1
    · exact le_rfl
  have hi' : Integrable fun v => (if A ≤ ‖v‖ ∧ ‖v‖^2 ≤ N-ρ^2 then ‖v‖^γ*levelRate (trim η b) R ‖v‖ else 0) * u v := by
    have hm : Measurable fun v : Vel => (if A ≤ ‖v‖ ∧ ‖v‖^2 ≤ N-ρ^2 then ‖v‖^γ*levelRate (trim η b) R ‖v‖ else 0) :=
      Measurable.ite ((measurableSet_le measurable_const measurable_norm).inter (measurableSet_le (measurable_norm.pow_const 2) measurable_const))
        ((by fun_prop : Measurable fun v : Vel => ‖v‖^γ).mul ((rate_meas hSt R).comp measurable_norm)) measurable_const
    refine (speed_int hSt hg hA1 hR0 hu).mono' (hm.mul hu.1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0' v) (hu.2.1 v))]
    refine mul_le_mul_of_nonneg_right ?_ (hu.2.1 v)
    by_cases hc : A ≤ ‖v‖ ∧ ‖v‖^2 ≤ N-ρ^2
    · rw [if_pos hc,speedRate,if_pos hc.1]
    · rw [if_neg hc]; exact (speed_bounds hSt hg hA1 hR0 v).1
  have h := pair_weights hu hM (m := 1) (δ := 2^86/A^2+2^35/K^2) (ε := 2^15*(bowMoment b).toReal*A^12/R^10) (η := 1/2^31)
    one_pos h1.ge hρ0 (by rw [one_mul]; exact hr) (by positivity) (by positivity) (by norm_num)
    (fun v => (speed_bounds hSb hg hA1 hR0 v).1) hg0' (speed_int hSb hg hA1 hR0 hu) hi' hi fun v w hvw => ?_
  · rwa [mul_one] at h
  obtain ⟨f₁,f₂⟩ := fast_velocities v w
  have t₁ (x y : Vel) : 0 ≤ (1+‖y‖^2)*((2^86/A^2+2^35/K^2)*speedRate γ b A R x + 2^15*(bowMoment b).toReal*A^12/R^10*(1+‖x‖^2)) := by
    have := (speed_bounds hSb hg hA1 hR0 x).1
    positivity
  -- the slower particle adds nothing negative
  have t₂ (x y : Vel) (hxy : ‖y‖ ≤ ‖x‖) : (if A ≤ ‖y‖ ∧ ‖y‖^2 ≤ N-ρ^2 then ‖y‖^γ*levelRate (trim η b) R ‖y‖ else 0)*(if ‖x‖ ≤ ρ then (1:ℝ) else 0) = 0 := by
    by_cases h₁ : ‖x‖ ≤ ρ
    · rw [if_neg (fun h => by norm_num at hρ; linarith [h.1]),zero_mul]
    · rw [if_neg h₁,mul_zero]
  rcases le_total ‖w‖ ‖v‖ with hwv | hwv
  · rw [max_eq_left hwv] at f₁
    rw [min_eq_right hwv] at f₂
    have := far_velocities (N := N) hl hg hb hK hA hR hη hρ0 hρ hζ v w hvw hwv (p := ((1/2:ℝ) • (v+w),v-w)) rfl f₁ f₂
    rw [t₂ v w hwv,mul_zero,sub_zero]
    exact this.trans (le_add_of_nonneg_right (t₁ w v))
  · rw [max_eq_right hwv] at f₁
    rw [min_eq_left hwv] at f₂
    have := far_velocities (N := N) hl hg hb hK hA hR hη hρ0 hρ hζ w v hvw.symm hwv (p := ((1/2:ℝ) • (v+w),v-w)) (norm_sub_rev v w) f₁ f₂
    rw [t₂ w v hwv,mul_zero,sub_zero]
    exact this.trans (le_add_of_nonneg_left (t₁ v w))

/-- The pairs of close velocities are controlled by the loss. -/
theorem near_total (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (hS : 0 < (bowMoment b).toReal) (hK : 1 ≤ K) (hA : 1 ≤ A) (hR : A ≤ R)
    (hu : Admissible u) (h1 : mass u = 1) (hM : mass u + energy u ≤ M) :
    (∫ p : Pair, nearW γ K R p * binaryDensity u p) ≤
      2*M*((2*K)^4*2^22/(bowMoment b).toReal) * (∫ v, speedRate γ b A R v * u v) + 2*M^2*((2*K)^4*2^11*A^10/R^10) := by
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  have hSb := soft_good hb
  have hM0 : 0 < M := by linarith [energy_nn hu]
  have h := pair_weights hu hM (m := 1) (ρ := Real.sqrt (2*M)+1) (δ := (2*K)^4*2^22/(bowMoment b).toReal) (ε := (2*K)^4*2^11*A^10/R^10) (η := 0)
    (g' := fun _ => 0) one_pos h1.ge (by positivity) (by nlinarith [Real.sq_sqrt (show 0 ≤ 2*M by linarith),Real.sqrt_nonneg (2*M)])
    (by positivity) (by positivity) le_rfl (fun v => (speed_bounds hSb hg hA hR0 v).1) (fun _ => le_rfl) (speed_int hSb hg hA hR0 hu)
    (by simp) (nearW_int hl hg hK R hu) fun v w hvw => ?_
  · simpa using h
  obtain ⟨f₁,f₂⟩ := fast_velocities v w
  have t₁ (x y : Vel) : 0 ≤ (1+‖y‖^2)*((2*K)^4*2^22/(bowMoment b).toReal*speedRate γ b A R x + (2*K)^4*2^11*A^10/R^10*(1+‖x‖^2)) := by
    have := (speed_bounds hSb hg hA hR0 x).1
    positivity
  have key (x y : Vel) (hyx : ‖y‖ ≤ ‖x‖) (p : Pair) (hpk : ‖p.2‖ = ‖x-y‖) (hf : fast p = ‖x‖) :
      nearW γ K R p ≤ (1+‖y‖^2)*((2*K)^4*2^22/(bowMoment b).toReal*speedRate γ b A R x + (2*K)^4*2^11*A^10/R^10*(1+‖x‖^2)) := by
    by_cases ht : ‖p.2‖ ≤ 2*K ∧ tight p
    · have h₁ := (nearW_le (K := K) hl hg hK R p).2
      have h₂ := (joint_compare hR0 p).2
      have h₃ := tight_fast ht.2
      rw [hf] at h₂ h₃
      have hk0 := kappaLevel_nn R ‖x‖
      have hb₁ : nearW γ K R p ≤ (2*K)^4*2^11*kappaLevel R ‖x‖ := by
        refine h₁.trans ?_
        calc (2*K)^4*kappaJoint R p ≤ (2*K)^4*(2^11*kappaLevel R ‖x‖) := by gcongr
          _ = _ := by ring
      have hy : ‖x‖/2 ≤ ‖y‖ := by have := norm_sub_norm_le x y; rw [hpk] at h₃; linarith
      have hs := (speed_bounds hSb hg hA hR0 x).1
      rcases lt_or_ge ‖x‖ A with hx | hx
      · have hκ : kappaLevel R ‖x‖ ≤ A^10/R^10 := by
          rw [kappa_eq hR0]
          have ha : 0 ≤ ‖x‖^2/R^2 := by positivity
          calc ‖x‖^2/R^2*rise2 (‖x‖^2/R^2) ≤ ‖x‖^2/R^2*(‖x‖^2/R^2)^4 := mul_le_mul_of_nonneg_left (rise2_pow ha) ha
            _ = (‖x‖^2/R^2)^5 := by ring
            _ ≤ (A^2/R^2)^5 := by gcongr
            _ = _ := by field_simp
        have h₄ : nearW γ K R p ≤ (2*K)^4*2^11*A^10/R^10 := hb₁.trans (by rw [mul_div_assoc]; gcongr)
        have h₅ : 0 ≤ (2*K)^4*2^11*A^10/R^10 := by positivity
        have h₆ : 0 ≤ (1+‖y‖^2)*((2*K)^4*2^22/(bowMoment b).toReal*speedRate γ b A R x) := by positivity
        nlinarith [mul_nonneg h₅ (sq_nonneg ‖x‖),mul_nonneg h₅ (sq_nonneg ‖y‖),mul_nonneg (mul_nonneg h₅ (sq_nonneg ‖x‖)) (sq_nonneg ‖y‖)]
      · have hx1 : 1 ≤ ‖x‖ := hA.trans hx
        have hx0 : 0 < ‖x‖ := by linarith
        have b₃ := (rate_bounds hSb hR0 (norm_nonneg x)).2.2
        have hpw : 1 ≤ ‖x‖^γ*‖x‖^4 := by
          have e : ‖x‖^γ*‖x‖^4 = ‖x‖^(γ+4) := by
            rw [Real.rpow_add hx0,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
          rw [e]; exact Real.one_le_rpow hx1 (by linarith)
        have hxy : ‖x‖^2 ≤ 4*‖y‖^2 := by nlinarith [norm_nonneg y]
        have hκ : (bowMoment b).toReal*kappaLevel R ‖x‖ ≤ 1280*‖y‖^2*speedRate γ b A R x := by
          rw [speedRate,if_pos hx]
          have hγ0 : 0 ≤ ‖x‖^γ := by positivity
          calc (bowMoment b).toReal*kappaLevel R ‖x‖ = 1*((bowMoment b).toReal*kappaLevel R ‖x‖) := by ring
            _ ≤ (‖x‖^γ*‖x‖^4)*((bowMoment b).toReal*kappaLevel R ‖x‖) := by gcongr
            _ = ‖x‖^γ*‖x‖^2*((bowMoment b).toReal*(‖x‖^2*kappaLevel R ‖x‖)) := by ring
            _ ≤ ‖x‖^γ*(4*‖y‖^2)*(320*levelRate b R ‖x‖) := by gcongr
            _ = _ := by ring
        have hκ' : kappaLevel R ‖x‖ ≤ 1280*‖y‖^2*speedRate γ b A R x/(bowMoment b).toReal := by
          rw [le_div_iff₀ hS,mul_comm]; exact hκ
        refine hb₁.trans ?_
        have h₅ : 0 ≤ (1+‖y‖^2)*((2*K)^4*2^11*A^10/R^10*(1+‖x‖^2)) := by positivity
        have h₆ : 0 ≤ (2*K)^4/(bowMoment b).toReal*speedRate γ b A R x := by positivity
        calc (2*K)^4*2^11*kappaLevel R ‖x‖ ≤ (2*K)^4*2^11*(1280*‖y‖^2*speedRate γ b A R x/(bowMoment b).toReal) := by gcongr
          _ = 2^11*1280*‖y‖^2*((2*K)^4/(bowMoment b).toReal*speedRate γ b A R x) := by ring
          _ ≤ 2^22*(1+‖y‖^2)*((2*K)^4/(bowMoment b).toReal*speedRate γ b A R x) := by
              refine mul_le_mul_of_nonneg_right ?_ h₆
              nlinarith [sq_nonneg ‖y‖]
          _ = (1+‖y‖^2)*((2*K)^4*2^22/(bowMoment b).toReal*speedRate γ b A R x) := by ring
          _ ≤ _ := by linarith
    · unfold nearW; rw [if_neg ht]; exact t₁ x y
  simp only [zero_mul,mul_zero,sub_zero]
  rcases le_total ‖w‖ ‖v‖ with hwv | hwv
  · rw [max_eq_left hwv] at f₁
    exact (key v w hwv ((1/2:ℝ) • (v+w),v-w) rfl f₁).trans (le_add_of_nonneg_right (t₁ w v))
  · rw [max_eq_right hwv] at f₁
    exact (key w v hwv ((1/2:ℝ) • (v+w),v-w) (norm_sub_rev v w) f₁).trans (le_add_of_nonneg_left (t₁ v w))

end Kinetic.Printed
end
