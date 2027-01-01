module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedOne

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {v w m y : Vel} {R θ h g : ℝ}

theorem phi_low (R : ℝ) (hR : 0 < R) (v : Vel) : phiR R v = cap*‖v‖^2 - R^2*(cap*(‖v‖/R)^2 - rise ((‖v‖/R)^2)) := by
  unfold phiR
  rw [div_pow]
  field_simp
  ring

/-- The bound by the first derivative. -/
theorem change_first (hR : 0 < R) (hy : ‖y‖ = ‖v-w‖) : |change R v w y| ≤ 4*R*‖y-(v-w)‖ := by
  obtain ⟨a₁,a₂,-⟩ := center_energy v w hy
  have hsum : ‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2 + ‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2 = ‖v‖^2 + ‖w‖^2 := by linarith
  set v' := (1/2:ℝ) • (v+w) + (1/2:ℝ) • y with hv'
  set w' := (1/2:ℝ) • (v+w) - (1/2:ℝ) • y with hw'
  have d₁ : ‖v'-v‖ = ‖y-(v-w)‖/2 := by
    have : v'-v = (1/2:ℝ) • (y-(v-w)) := by rw [hv']; module
    rw [this,norm_smul]; norm_num; ring
  have d₂ : ‖w'-w‖ = ‖y-(v-w)‖/2 := by
    have : w'-w = -((1/2:ℝ) • (y-(v-w))) := by rw [hw']; module
    rw [this,norm_neg,norm_smul]; norm_num; ring
  have key (p q : Vel) : |R^2*(cap*(‖p‖/R)^2 - rise ((‖p‖/R)^2)) - R^2*(cap*(‖q‖/R)^2 - rise ((‖q‖/R)^2))| ≤ 4*R*‖p-q‖ := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < R^2)]
    have h₁ := low_lip (by positivity : 0 ≤ ‖p‖/R) (by positivity : 0 ≤ ‖q‖/R)
    rw [← sub_div,abs_div,abs_of_pos hR] at h₁
    calc _ ≤ R^2*(4*(|‖p‖-‖q‖|/R)) := by gcongr
      _ = 4*R*|‖p‖-‖q‖| := by field_simp
      _ ≤ _ := by gcongr; exact abs_norm_sub_norm_le p q
  have k₁ := abs_le.mp (key v' v)
  have k₂ := abs_le.mp (key w' w)
  rw [d₁] at k₁
  rw [d₂] at k₂
  unfold change
  rw [← hv',← hw',phi_low R hR v',phi_low R hR w',phi_low R hR v,phi_low R hR w]
  have hc : cap*‖v'‖^2 + cap*‖w'‖^2 = cap*‖v‖^2 + cap*‖w‖^2 := by rw [← mul_add,hsum,mul_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem turned_step {k m : Vel} (hm : ‖m‖ = ‖k‖) (hkm : inner ℝ k m = 0) (h0 : 0 ≤ θ) :
    ‖Real.cos θ • k + Real.sin θ • m - k‖ ≤ θ*‖k‖ ∧ ‖Real.cos θ • k - Real.sin θ • m - k‖ ≤ θ*‖k‖ := by
  have hm2 : ‖m‖^2 = ‖k‖^2 := by rw [hm]
  have key (b : ℝ) (hb : b^2 = Real.sin θ^2) : ‖(Real.cos θ - 1) • k + b • m‖ ≤ θ*‖k‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,real_inner_smul_left,real_inner_smul_right,hkm,hm2,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,hb]
    have h₁ := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h₂ := Real.sin_sq_add_cos_sq θ
    have h₃ : (Real.cos θ-1)^2 + Real.sin θ^2 ≤ θ^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖k‖)]
  constructor
  · have e : Real.cos θ • k + Real.sin θ • m - k = (Real.cos θ - 1) • k + Real.sin θ • m := by module
    rw [e]; exact key _ rfl
  · have e : Real.cos θ • k - Real.sin θ • m - k = (Real.cos θ - 1) • k + (-Real.sin θ) • m := by module
    rw [e]; exact key _ (neg_sq _)

theorem center_le (hwv : ‖w‖ ≤ ‖v‖) : ‖(1/2:ℝ) • (v+w)‖ ≤ ‖v‖ ∧ ‖v-w‖ ≤ 2*‖v‖ := by
  constructor
  · rw [norm_smul]
    have := norm_add_le v w
    norm_num
    linarith
  · have := norm_sub_le v w
    linarith

theorem pair_upper (hT : Turn v w m R θ h) (hm : ‖m‖ = ‖v-w‖) (hkm : inner ℝ (v-w) m = 0) (hwv : ‖w‖ ≤ ‖v‖) (hR : 0 < R)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2) :
    change R v w (Real.cos θ • (v-w) + Real.sin θ • m) + change R v w (Real.cos θ • (v-w) - Real.sin θ • m) ≤ 2^15 * lossR R v θ := by
  obtain ⟨t₁,t₂,t₃,t₄,-⟩ := angle_share h0 h1
  have hR2 : 0 < R^2 := by positivity
  have hθ2 : θ ≤ 2 := h1.trans (by linarith [Real.pi_lt_four])
  have ha : 0 ≤ ‖v‖^2/R^2 := by positivity
  have hsa : ‖w‖^2/R^2 ≤ ‖v‖^2/R^2 := by gcongr
  have es : Real.sqrt (‖v‖^2/R^2) = ‖v‖/R := by rw [← div_pow,Real.sqrt_sq (by positivity)]
  unfold lossR
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  rcases le_total (‖v‖^2/R^2) 1 with h | h
  · have h₁ := mul_le_mul_of_nonneg_left (upper_small ha (by positivity) hsa t₁ t₂ hT.small hT.in₁ hT.in₂) hR2.le
    rw [hT.plus,hT.minus,← mul_add]
    set a := ‖v‖^2/R^2 with ha'
    have ev : ‖v‖^2 = R^2*a := by rw [ha']; field_simp
    have hl := rise1_low ha
    rw [min_eq_left h] at hl
    have hp := pow_nonneg ha 5
    have h₂ : (1-Real.cos θ)/2*a^6 ≤ θ^2/4*a^6 := by gcongr
    refine le_min (h₁.trans ?_) (h₁.trans ?_)
    · rw [ev]
      calc R^2*(256*((1-Real.cos θ)/2*a^6)) ≤ R^2*(256*(θ^2/4*a^6)) := by gcongr
        _ = 64*(θ^2*(R^2*a))*a^5 := by ring
        _ ≤ 64*(θ^2*(R^2*a))*(320*rise1 a) := by gcongr; linarith
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg θ) (mul_nonneg hR2.le ha)) (rise1_nn ha)]
    · have hv : ‖v‖ = R*Real.sqrt a := by rw [es]; field_simp
      have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr h
      have hs0 := Real.sqrt_nonneg a
      have h6 : a^6 ≤ Real.sqrt a := by
        have b₁ : a ≤ Real.sqrt a := by nlinarith [Real.sq_sqrt ha]
        calc a^6 = a^5*a := by ring
          _ ≤ 1*a := by gcongr; exact pow_le_one₀ ha h
          _ ≤ _ := by linarith
      rw [hv]
      calc R^2*(256*((1-Real.cos θ)/2*a^6)) ≤ R^2*(256*(θ^2/4*a^6)) := by gcongr
        _ = 64*(θ*θ)*(R^2*a^6) := by ring
        _ ≤ 64*(θ*2)*(R^2*Real.sqrt a) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg h0 hR2.le) hs0]
  · have hl := unit_low ha h
    obtain ⟨c₁,c₂⟩ := center_le hwv
    refine le_min ?_ ?_
    · have h₁ := turn_second ((1/2:ℝ) • (v+w)) (v-w) m hm hkm hR h0
      simp only [Real.cos_neg,Real.sin_neg,neg_smul,← sub_eq_add_neg,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] at h₁
      have e₁ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
      have e₂ : (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by module
      rw [e₁,e₂] at h₁
      have h₂ := mul_le_mul_of_nonneg_left h₁ hR2.le
      have h₃ : R^2*((2*‖v-w‖^2 + 2*(‖(1/2:ℝ) • (v+w)‖*‖v-w‖))/R^2*θ^2) ≤ 12*‖v‖^2*θ^2 := by
        have b₁ : ‖v-w‖^2 ≤ (2*‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) c₂ 2
        have b₂ : ‖(1/2:ℝ) • (v+w)‖*‖v-w‖ ≤ ‖v‖*(2*‖v‖) := mul_le_mul c₁ c₂ (norm_nonneg _) (norm_nonneg _)
        have b₃ : R^2*((2*‖v-w‖^2 + 2*(‖(1/2:ℝ) • (v+w)‖*‖v-w‖))/R^2*θ^2) = (2*‖v-w‖^2 + 2*(‖(1/2:ℝ) • (v+w)‖*‖v-w‖))*θ^2 := by field_simp
        rw [b₃]
        gcongr
        nlinarith
      have h₄ : 12*‖v‖^2*θ^2 ≤ 2^15*(θ^2*‖v‖^2*rise1 (‖v‖^2/R^2)) := by
        have b₁ : 0 ≤ θ^2*‖v‖^2 := by positivity
        nlinarith
      refine le_trans (le_of_eq ?_) (h₂.trans (h₃.trans h₄))
      unfold change phiR
      ring
    · obtain ⟨n₁,n₂⟩ := turned_norm hm hkm θ
      obtain ⟨s₁,s₂⟩ := turned_step hm hkm h0
      have k₁ := (le_abs_self _).trans (change_first (v := v) (w := w) hR n₁)
      have k₂ := (le_abs_self _).trans (change_first (v := v) (w := w) hR n₂)
      have h₂ : θ*‖v-w‖ ≤ θ*(2*‖v‖) := by gcongr
      have h₃ : 4*R*(θ*‖v-w‖) ≤ 4*R*(θ*(2*‖v‖)) := by gcongr
      have h₄ := mul_le_mul_of_nonneg_left s₁ (by positivity : 0 ≤ 4*R)
      have h₅ := mul_le_mul_of_nonneg_left s₂ (by positivity : 0 ≤ 4*R)
      have h₆ : 0 ≤ θ*R*‖v‖ := by positivity
      nlinarith

/-! ### Close velocities -/

/-- The range of the energies for close velocities. -/
theorem near_range (hk : ‖v-w‖ ≤ ‖v‖/2) (hR : 0 < R) {p : Vel} (hp : ‖p-v‖ ≤ ‖v-w‖) :
    ‖p‖^2/R^2 ∈ Icc (‖v‖^2/R^2/4) (4*(‖v‖^2/R^2)) := by
  have h₁ : ‖v‖/2 ≤ ‖p‖ := by have := norm_sub_norm_le v p; rw [norm_sub_rev] at this; linarith
  have h₂ : ‖p‖ ≤ 2*‖v‖ := by have := norm_sub_norm_le p v; linarith [norm_nonneg v]
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have hR2 : 0 < R^2 := by positivity
  constructor
  · rw [div_div,div_le_div_iff₀ (by positivity) hR2]; nlinarith
  · rw [← mul_div_assoc]; gcongr; nlinarith

theorem near_taylor (hwv : ‖w‖ ≤ ‖v‖) (hk : ‖v-w‖ ≤ ‖v‖/2) (hR : 0 < R) (hy : ‖y‖ = ‖v-w‖) (hg : g = inner ℝ ((1/2:ℝ) • (v+w)) ((v-w)-y)) :
    |change R v w y + g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2))| ≤ 2*(4^10*rise2 (‖v‖^2/R^2))*(g^2/R^2) ∧
    |rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2)| ≤ 4^10*rise2 (‖v‖^2/R^2)*(2*‖v-w‖*‖v‖/R^2) := by
  obtain ⟨a₁,a₂,-⟩ := center_energy v w hy
  rw [← hg] at a₁ a₂
  have hR2 : 0 < R^2 := by positivity
  have ha : 0 ≤ ‖v‖^2/R^2 := by positivity
  have hN (z : ℝ) (hz : z ∈ Icc (‖v‖^2/R^2/4) (4*(‖v‖^2/R^2))) : rise2 z ≤ 4^10*rise2 (‖v‖^2/R^2) :=
    rise2_compare (by norm_num) ha hz.1 hz.2
  have hh (x : Vel) : ‖(1/2:ℝ) • x‖ = ‖x‖/2 := by rw [norm_smul]; norm_num; ring
  have r₀ := near_range hk hR (p := v) (by simp)
  have r₁ := near_range hk hR (p := w) (by rw [norm_sub_rev])
  have r₂ := near_range hk hR (p := (1/2:ℝ) • (v+w) + (1/2:ℝ) • y) (by
    have : (1/2:ℝ) • (v+w) + (1/2:ℝ) • y - v = (1/2:ℝ) • (y-(v-w)) := by module
    rw [this,hh]; have := norm_sub_le y (v-w); linarith)
  have r₃ := near_range hk hR (p := (1/2:ℝ) • (v+w) - (1/2:ℝ) • y) (by
    have : (1/2:ℝ) • (v+w) - (1/2:ℝ) • y - v = -((1/2:ℝ) • (y+(v-w))) := by module
    rw [this,norm_neg,hh]; have := norm_add_le y (v-w); linarith)
  have t₁ := abs_le.mp (rise_taylor (by positivity) hN r₀ r₂)
  have t₂ := abs_le.mp (rise_taylor (by positivity) hN r₁ r₃)
  have q₁ : ‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2/R^2 - ‖v‖^2/R^2 = -(g/R^2) := by rw [a₁]; ring
  have q₂ : ‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2/R^2 - ‖w‖^2/R^2 = g/R^2 := by rw [a₂]; ring
  rw [q₁] at t₁
  rw [q₂] at t₂
  constructor
  · have e : change R v w y + g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2)) = R^2*
        ((rise (‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2/R^2) - rise (‖v‖^2/R^2) - rise1 (‖v‖^2/R^2)*(-(g/R^2))) +
         (rise (‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2/R^2) - rise (‖w‖^2/R^2) - rise1 (‖w‖^2/R^2)*(g/R^2))) := by
      unfold change phiR
      field_simp
      ring
    have e' : 2*(4^10*rise2 (‖v‖^2/R^2))*(g^2/R^2) = R^2*(4^10*rise2 (‖v‖^2/R^2)*(-(g/R^2))^2 + 4^10*rise2 (‖v‖^2/R^2)*(g/R^2)^2) := by
      field_simp
      ring
    rw [e,e',abs_mul,abs_of_pos hR2]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hR2.le
  · refine (rise1_lip (by positivity) hN r₁ r₀).trans ?_
    have hr2 := rise2_nn ha
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sub_div,abs_div,abs_of_pos hR2]
    gcongr
    have h₁ := abs_norm_sub_norm_le v w
    have h₃ : ‖v‖^2 - ‖w‖^2 = (‖v‖-‖w‖)*(‖v‖+‖w‖) := by ring
    rw [h₃,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖+‖w‖)]
    calc |‖v‖-‖w‖| * (‖v‖+‖w‖) ≤ ‖v-w‖*(2*‖v‖) := mul_le_mul h₁ (by linarith) (by positivity) (norm_nonneg _)
      _ = _ := by ring

theorem kappa_nn (R : ℝ) (v : Vel) : 0 ≤ kappaR R v :=
  mul_nonneg (sq_nonneg _) (div_nonneg (rise2_nn (by positivity)) (sq_nonneg _))

theorem energy_step (hwv : ‖w‖ ≤ ‖v‖) (y : Vel) : |inner ℝ ((1/2:ℝ) • (v+w)) ((v-w)-y)| ≤ ‖v‖*‖y-(v-w)‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_sub_rev (v-w) y]
  exact mul_le_mul_of_nonneg_right (center_le hwv).1 (norm_nonneg _)

/-- One collision of close velocities. -/
theorem single_near (hwv : ‖w‖ ≤ ‖v‖) (hk : ‖v-w‖ ≤ ‖v‖/2) (hR : 0 < R) (hy : ‖y‖ = ‖v-w‖) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2)
    (hs : ‖y-(v-w)‖ ≤ θ*‖v-w‖) : |change R v w y| ≤ 2^23*θ*‖v-w‖^2*kappaR R v := by
  obtain ⟨t₁,t₂⟩ := near_taylor hwv hk hR hy rfl
  have hg := (energy_step hwv y).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg v))
  set g := inner ℝ ((1/2:ℝ) • (v+w)) ((v-w)-y)
  have hR2 : 0 < R^2 := by positivity
  have hθ2 : θ ≤ 2 := h1.trans (by linarith [Real.pi_lt_four])
  have hr2 : 0 ≤ rise2 (‖v‖^2/R^2) := rise2_nn (by positivity)
  have h₁ : |g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2))| ≤ (‖v‖*(θ*‖v-w‖))*(4^10*rise2 (‖v‖^2/R^2)*(2*‖v-w‖*‖v‖/R^2)) := by
    rw [abs_mul]; exact mul_le_mul hg t₂ (abs_nonneg _) (by positivity)
  have h₂ : g^2 ≤ (‖v‖*(θ*‖v-w‖))^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have h₃ : 2*(4^10*rise2 (‖v‖^2/R^2))*(g^2/R^2) ≤ 2*(4^10*rise2 (‖v‖^2/R^2))*((‖v‖*(θ*‖v-w‖))^2/R^2) := by gcongr
  have h₄ : |change R v w y| ≤ |change R v w y + g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2))| + |g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2))| := by
    have := abs_sub (change R v w y + g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2))) (g*(rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2)))
    rwa [add_sub_cancel_right] at this
  have hκ : kappaR R v = ‖v‖^2*rise2 (‖v‖^2/R^2)/R^2 := by unfold kappaR; ring
  have e₁ : (‖v‖*(θ*‖v-w‖))*(4^10*rise2 (‖v‖^2/R^2)*(2*‖v-w‖*‖v‖/R^2)) = 2*4^10*(θ*‖v-w‖^2*kappaR R v) := by rw [hκ]; ring
  have e₂ : 2*(4^10*rise2 (‖v‖^2/R^2))*((‖v‖*(θ*‖v-w‖))^2/R^2) = 2*4^10*θ*(θ*‖v-w‖^2*kappaR R v) := by rw [hκ]; ring
  rw [e₁] at h₁
  rw [e₂] at h₃
  have hn : 0 ≤ θ*‖v-w‖^2*kappaR R v := mul_nonneg (by positivity) (kappa_nn R v)
  have h₅ : 2*4^10*θ*(θ*‖v-w‖^2*kappaR R v) ≤ 2*4^10*2*(θ*‖v-w‖^2*kappaR R v) := by gcongr
  nlinarith

/-- Two opposite collisions of close velocities. -/
theorem pair_near (hm : ‖m‖ = ‖v-w‖) (hkm : inner ℝ (v-w) m = 0) (hwv : ‖w‖ ≤ ‖v‖) (hk : ‖v-w‖ ≤ ‖v‖/2) (hR : 0 < R)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2) :
    |change R v w (Real.cos θ • (v-w) + Real.sin θ • m) + change R v w (Real.cos θ • (v-w) - Real.sin θ • m)| ≤
      2^24*θ^2*‖v-w‖^2*kappaR R v := by
  obtain ⟨n₁,n₂⟩ := turned_norm hm hkm θ
  obtain ⟨s₁,s₂⟩ := turned_step hm hkm h0
  obtain ⟨a₁,a₂⟩ := near_taylor hwv hk hR n₁ rfl
  obtain ⟨b₁,-⟩ := near_taylor hwv hk hR n₂ rfl
  have g₁ := (energy_step hwv _).trans (mul_le_mul_of_nonneg_left s₁ (norm_nonneg v))
  have g₂ := (energy_step hwv _).trans (mul_le_mul_of_nonneg_left s₂ (norm_nonneg v))
  have hc := (center_energy v w (y := v-w) rfl).2.2
  have hsum : inner ℝ ((1/2:ℝ) • (v+w)) ((v-w) - (Real.cos θ • (v-w) + Real.sin θ • m)) +
      inner ℝ ((1/2:ℝ) • (v+w)) ((v-w) - (Real.cos θ • (v-w) - Real.sin θ • m)) = (1-Real.cos θ)*(‖v‖^2-‖w‖^2) := by
    rw [← inner_add_right]
    have : (v-w) - (Real.cos θ • (v-w) + Real.sin θ • m) + ((v-w) - (Real.cos θ • (v-w) - Real.sin θ • m)) = (2*(1-Real.cos θ)) • (v-w) := by module
    rw [this,real_inner_smul_right,hc]; ring
  set p := inner ℝ ((1/2:ℝ) • (v+w)) ((v-w) - (Real.cos θ • (v-w) + Real.sin θ • m))
  set q := inner ℝ ((1/2:ℝ) • (v+w)) ((v-w) - (Real.cos θ • (v-w) - Real.sin θ • m))
  set d := rise1 (‖v‖^2/R^2) - rise1 (‖w‖^2/R^2)
  set D₁ := change R v w (Real.cos θ • (v-w) + Real.sin θ • m)
  set D₂ := change R v w (Real.cos θ • (v-w) - Real.sin θ • m)
  have hR2 : 0 < R^2 := by positivity
  have hr2 : 0 ≤ rise2 (‖v‖^2/R^2) := rise2_nn (by positivity)
  have hκ : kappaR R v = ‖v‖^2*rise2 (‖v‖^2/R^2)/R^2 := by unfold kappaR; ring
  have sq (x : ℝ) (hx : |x| ≤ ‖v‖*(θ*‖v-w‖)) : 2*(4^10*rise2 (‖v‖^2/R^2))*(x^2/R^2) ≤ 2*4^10*(θ^2*‖v-w‖^2*kappaR R v) := by
    have h₂ : x^2 ≤ (‖v‖*(θ*‖v-w‖))^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc _ ≤ 2*(4^10*rise2 (‖v‖^2/R^2))*((‖v‖*(θ*‖v-w‖))^2/R^2) := by gcongr
      _ = _ := by rw [hκ]; ring
  have h₁ := a₁.trans (sq p g₁)
  have h₂ := b₁.trans (sq q g₂)
  have h₃ : |(p+q)*d| ≤ 2*4^10*(θ^2*‖v-w‖^2*kappaR R v) := by
    have b₃ : |p+q| ≤ θ^2/2*(2*‖v-w‖*‖v‖) := by
      rw [hsum,abs_mul,abs_of_nonneg (by linarith [Real.cos_le_one θ])]
      have b₄ : 1-Real.cos θ ≤ θ^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
      have b₅ : |‖v‖^2-‖w‖^2| ≤ 2*‖v-w‖*‖v‖ := by
        have e : ‖v‖^2 - ‖w‖^2 = (‖v‖-‖w‖)*(‖v‖+‖w‖) := by ring
        rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖+‖w‖)]
        calc |‖v‖-‖w‖| * (‖v‖+‖w‖) ≤ ‖v-w‖*(2*‖v‖) := mul_le_mul (abs_norm_sub_norm_le v w) (by linarith) (by positivity) (norm_nonneg _)
          _ = _ := by ring
      exact mul_le_mul b₄ b₅ (abs_nonneg _) (by positivity)
    rw [abs_mul]
    calc |p+q| * |d| ≤ (θ^2/2*(2*‖v-w‖*‖v‖))*(4^10*rise2 (‖v‖^2/R^2)*(2*‖v-w‖*‖v‖/R^2)) := mul_le_mul b₃ a₂ (abs_nonneg _) (by positivity)
      _ = _ := by rw [hκ]; ring
  have hn : 0 ≤ θ^2*‖v-w‖^2*kappaR R v := mul_nonneg (by positivity) (kappa_nn R v)
  have k₁ := abs_le.mp h₁
  have k₂ := abs_le.mp h₂
  have k₃ := abs_le.mp h₃
  have e : (p+q)*d = p*d+q*d := by ring
  rw [e] at k₃
  have e' : 2^24*θ^2*‖v-w‖^2*kappaR R v = 2^24*(θ^2*‖v-w‖^2*kappaR R v) := by ring
  rw [e']
  norm_num at k₁ k₂ k₃ ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! ### The means over the circle -/

theorem frame_turn {k e₁ e₂ : Vel} (hF : Frame k e₁ e₂) (α : ℝ) :
    ‖‖k‖ • (Real.cos α • e₁ + Real.sin α • e₂)‖ = ‖k‖ ∧ inner ℝ k (‖k‖ • (Real.cos α • e₁ + Real.sin α • e₂)) = 0 := by
  have h₁ : ‖Real.cos α • e₁ + Real.sin α • e₂‖ = 1 := by
    have : ‖Real.cos α • e₁ + Real.sin α • e₂‖^2 = 1^2 := by
      rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,real_inner_smul_left,real_inner_smul_right,hF.cross,hF.one,hF.two,
        Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
      linear_combination Real.sin_sq_add_cos_sq α
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp this
  refine ⟨by rw [norm_smul,h₁,norm_norm,mul_one],?_⟩
  simp only [real_inner_smul_right,inner_add_right,hF.axis₁,hF.axis₂,mul_zero,add_zero]

theorem turned_split (k e₁ e₂ : Vel) (θ α : ℝ) :
    turned k e₁ e₂ θ α = Real.cos θ • k + Real.sin θ • (‖k‖ • (Real.cos α • e₁ + Real.sin α • e₂)) ∧
    turned k e₁ e₂ θ (α+Real.pi) = Real.cos θ • k - Real.sin θ • (‖k‖ • (Real.cos α • e₁ + Real.sin α • e₂)) := by
  unfold turned
  rw [Real.cos_add_pi,Real.sin_add_pi]
  constructor <;> module

theorem turned_cont (k e₁ e₂ : Vel) (θ : ℝ) : Continuous (turned k e₁ e₂ θ) := by unfold turned; fun_prop

theorem rise_comp' {X : Type*} [TopologicalSpace X] {w : X → ℝ} (hw : Continuous w) (h0 : ∀ α, 0 ≤ w α) : Continuous fun α => rise (w α) :=
  rise_cont.comp_continuous hw h0

theorem phi_cont (R : ℝ) : Continuous (phiR R) := by
  unfold phiR
  exact continuous_const.mul (rise_comp' (by fun_prop) fun v => by positivity)

/-- The mean over the circle from the means over opposite points. -/
theorem circle_pairs {F : ℝ → ℝ} (hF : Continuous F) (hp : Function.Periodic F (2*Real.pi)) :
    2*circleMean F = circleMean fun α => F α + F (α+Real.pi) := by
  rw [circle_add (G := fun α => F (α+Real.pi)) hF (by fun_prop)]
  have : circleMean (fun α => F (α+Real.pi)) = circleMean F := by
    unfold circleMean
    rw [intervalIntegral.integral_comp_add_right (fun α => F α) Real.pi]
    congr 1
    have := hp.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at this
    rw [zero_add,← this,add_comm]
  rw [this]
  ring

/-- Lemma 6.3. -/
theorem lem_one : lemOne := by
  refine ⟨1/2^33,by norm_num,1/2^28,by norm_num,2^24,by norm_num,fun R hR v w hwv θ h0 h1 e₁ e₂ hF => ?_⟩
  have hR0 : 0 < R := by linarith
  let F (α : ℝ) := change R v w (turned (v-w) e₁ e₂ θ α)
  have hFc : Continuous F := by
    have hc := turned_cont (v-w) e₁ e₂ θ
    have hφ := phi_cont R
    simp only [F,change]
    have hh : Continuous fun α => (1/2:ℝ) • turned (v-w) e₁ e₂ θ α :=
      Continuous.comp (g := fun x : Vel => (1/2:ℝ) • x) (by fun_prop) hc
    have h₁ : Continuous fun α => phiR R ((1/2:ℝ) • (v+w) + (1/2:ℝ) • turned (v-w) e₁ e₂ θ α) :=
      hφ.comp (continuous_const.add hh)
    have h₂ : Continuous fun α => phiR R ((1/2:ℝ) • (v+w) - (1/2:ℝ) • turned (v-w) e₁ e₂ θ α) :=
      hφ.comp (continuous_const.sub hh)
    exact ((h₁.add h₂).sub continuous_const).sub continuous_const
  have hFp : Function.Periodic F (2*Real.pi) := fun α => by
    simp only [F,turned,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hpair := circle_pairs hFc hFp
  have hpc : Continuous fun α => F α + F (α+Real.pi) := by fun_prop
  have hT (α : ℝ) := turn_exists v w (frame_turn hF α).1 (frame_turn hF α).2 hR0 h0.le h1
  have eF (α : ℝ) : F α + F (α+Real.pi) =
      change R v w (Real.cos θ • (v-w) + Real.sin θ • (‖v-w‖ • (Real.cos α • e₁ + Real.sin α • e₂))) +
      change R v w (Real.cos θ • (v-w) - Real.sin θ • (‖v-w‖ • (Real.cos α • e₁ + Real.sin α • e₂))) := by
    obtain ⟨s₁,s₂⟩ := turned_split (v-w) e₁ e₂ θ α
    simp only [F,s₁,s₂]
  have hL := lossR_nn hR0 v h0.le
  change (_ → circleMean F ≤ _) ∧ circleMean F ≤ _ ∧ (_ → (∀ α, |F α| ≤ _) ∧ |circleMean F| ≤ _)
  refine ⟨fun hw => ?_,?_,fun hk => ⟨fun α => ?_,?_⟩⟩
  · have h₁ := circle_mono hpc (continuous_const (y := -(lossR R v θ/2^27))) fun α => by
      rw [eF]; exact pair_slow (hT α) hR0 h0.le h1 hw
    rw [circle_const,← hpair] at h₁
    linarith
  · have h₁ := circle_mono hpc (continuous_const (y := 2^15*lossR R v θ)) fun α => by
      rw [eF]; exact pair_upper (hT α) (frame_turn hF α).1 (frame_turn hF α).2 hwv hR0 h0.le h1
    rw [circle_const,← hpair] at h₁
    linarith
  · have hm := frame_turn hF α
    have h₁ : |F α| ≤ 2^23*θ*‖v-w‖^2*kappaR R v := by
      simp only [F,(turned_split (v-w) e₁ e₂ θ α).1]
      exact single_near hwv hk hR0 (turned_norm hm.1 hm.2 θ).1 h0.le h1 (turned_step hm.1 hm.2 h0.le).1
    have h₂ : 0 ≤ θ*‖v-w‖^2*kappaR R v := mul_nonneg (by positivity) (kappa_nn R v)
    nlinarith
  · have h₁ := circle_abs hpc (continuous_const (y := 2^24*θ^2*‖v-w‖^2*kappaR R v)) fun α => by
      rw [eF]; exact pair_near (frame_turn hF α).1 (frame_turn hF α).2 hwv hk hR0 h0.le h1
    rw [circle_const,← hpair,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
    have h₂ : 0 ≤ θ^2*‖v-w‖^2*kappaR R v := mul_nonneg (by positivity) (kappa_nn R v)
    nlinarith [abs_nonneg (circleMean F)]

end Kinetic.Printed
end
