module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMomentB
public import Kinetic.NoCutMomentAngle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Kac Kac.Flow Kac.Hard

variable {n m : ℕ} {γ R E : ℝ} {b : ℝ → ℝ} {Q : Law (n+2)}

/-- One collision of the first two particles, before the exchange. -/
def beat (K : Kernel) (Q : Law (n+2)) (m : ℕ) (R : ℝ) (q : Collision × State n) : ℝ :=
  rateAt K q.1 * before Q q * (after (pile m R) q - before (pile m R) q)

theorem beat_int {K : Kernel} (hK : Kac.Mild K) (hQ : SymmetricProb Q) (hR : 0 ≤ R) : Integrable (beat K Q m R) (fullLaw n) := by
  obtain ⟨C,hC⟩ := hK.bdd
  have hj : Measurable (fun q : Collision × State n => rateAt K q.1 * (after (pile m R) q - before (pile m R) q)) :=
    (rate_full_meas hK).mul ((after_meas pile_meas).sub (before_meas pile_meas))
  have h : Integrable (fun q : Collision × State n => (rateAt K q.1 * (after (pile m R) q - before (pile m R) q)) * before Q q)
      (fullLaw n) := by
    refine (Flow.before_int hQ.2.2.1).bdd_mul (c := C * (2*(((n+2 : ℕ) : ℝ) * R^(m+2)))) hj.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have h₁ : |after (pile m R) q| ≤ ((n+2 : ℕ) : ℝ) * R^(m+2) := pile_bound hR _
    have h₂ : |before (pile m R) q| ≤ ((n+2 : ℕ) : ℝ) * R^(m+2) := pile_bound hR _
    have h₃ : 0 ≤ rateAt K q.1 := hK.nonneg _ _
    have h₄ : rateAt K q.1 ≤ C := hC _ _
    rw [norm_mul,Real.norm_of_nonneg h₃]
    refine mul_le_mul h₄ ?_ (norm_nonneg _) (h₃.trans h₄)
    exact (abs_sub _ _).trans (by linarith)
  exact h.congr (ae_of_all _ fun q => by simp only [beat]; ring)

/-- Both sides of the exchange give the same. -/
theorem beat_double {K : Kernel} (hK : Kac.Mild K) (hQ : SymmetricProb Q) (hR : 0 ≤ R) :
    (∫ q, rateAt K q.1 * (before Q q - after Q q) * (after (pile m R) q - before (pile m R) q) ∂fullLaw n) =
      ∫ q, (beat K Q m R q + beat K Q m R (mirrored q)) ∂fullLaw n := by
  have hi := beat_int (m := m) hK hQ hR
  obtain ⟨i₁,e₁⟩ := full_mean exchange_preserving hi
  obtain ⟨i₂,e₂⟩ := full_mean mirrored_preserving hi
  rw [integral_add hi i₂,e₂]
  have h₁ : (∫ q, beat K Q m R q ∂fullLaw n) + (∫ q, beat K Q m R q ∂fullLaw n) =
      ∫ q, (beat K Q m R q + beat K Q m R (reverseCollision q.1,q.2)) ∂fullLaw n := by
    rw [integral_add hi i₁,e₁]
  rw [h₁]
  refine integral_congr_ae ?_
  filter_upwards [after_reverse (pile m R : State (n+2) → ℝ)] with q hq
  simp only [beat,hq,before_reverse,hK.reverse q.1]
  ring

/-- The loss and the gain of two particles. -/
def duel (m : ℕ) (V : State (n+2)) : ℝ :=
  -((‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2)) + mixConst m * mixed m (‖V 0‖^2) (‖V 1‖^2)

theorem beat_pair (hγ : 0 < γ) {K : Kernel} {a : ℝ → ℝ} (ha : ∀ θ, 0 ≤ a θ) (hQ : SymmetricProb Q)
    (hK : ∀ q : Collision × State n, before (cool R) q ≠ 0 → rateAt K q.1 = ‖q.1.1.2‖^γ * a (angle q.1.1.2 q.1.2))
    (q : Collision × State n) : beat K Q m R q + beat K Q m R (mirrored q) ≤
      spinRate γ a (q.1.1.2,q.1.2) * before (fun V => Q V * (cool R V * duel m V)) q := by
  have hs : spinRate γ a (q.1.1.2,q.1.2) * before (fun V => Q V * (cool R V * duel m V)) q =
    ‖q.1.1.2‖^γ * (a (angle q.1.1.2 q.1.2) * turnover q.1.1.2 q.1.2) * (before Q q * (before (cool R) q * before (duel m) q)) := rfl
  rw [hs]
  have hc : before (cool R) (mirrored q) = before (cool R) q := rfl
  have hqq : before Q (mirrored q) = before Q q := rfl
  have h₁ : beat K Q m R q = rateAt K q.1 * before Q q * (before (cool R) q * leapPow m q.1.1.1 q.1.1.2 q.1.2) := by
    rw [beat,pile_leap]
  have h₂ : beat K Q m R (mirrored q) = rateAt K (mirrored q).1 * before Q q *
      (before (cool R) q * leapPow m q.1.1.1 q.1.1.2 (dirMap (axialTurn q.1.1.2) q.1.2)) := by
    rw [beat,pile_leap,hc,hqq]
    rfl
  rw [h₁,h₂]
  by_cases h0 : before (cool R) q = 0
  · simp only [h0,zero_mul,mul_zero,add_zero,le_refl]
  have h₃ := hK q h0
  have h₄ : rateAt K (mirrored q).1 = ‖q.1.1.2‖^γ * a (angle q.1.1.2 q.1.2) := by
    have := hK (mirrored q) h0
    rw [this]
    change ‖q.1.1.2‖^γ * a (angle q.1.1.2 (dirMap (axialTurn q.1.1.2) q.1.2)) = _
    rw [axialTurn_angle]
  rw [h₃,h₄]
  by_cases hk : q.1.1.2 = 0
  · rw [hk,norm_zero,Real.zero_rpow hγ.ne']
    simp only [zero_mul,add_zero,le_refl]
  have h₅ := leap_pair m q.1.1.1 hk q.1.2
  have h₆ : 0 ≤ ‖q.1.1.2‖^γ * a (angle q.1.1.2 q.1.2) * (before Q q * before (cool R) q) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (ha _)) (mul_nonneg (hQ.2.1 _) (cool_nn R _))
  have h₇ := mul_le_mul_of_nonneg_left h₅ h₆
  have e : before (duel m) q = -((‖q.1.1.1 + (1/2:ℝ) • q.1.1.2‖^2)^(m+2) + (‖q.1.1.1 - (1/2:ℝ) • q.1.1.2‖^2)^(m+2)) +
      mixConst m * mixed m (‖q.1.1.1 + (1/2:ℝ) • q.1.1.2‖^2) (‖q.1.1.1 - (1/2:ℝ) • q.1.1.2‖^2) := rfl
  rw [e]
  refine le_trans (le_of_eq ?_) (h₇.trans (le_of_eq ?_))
  · ring
  · ring

/-- The one-collision estimate for all states that live where the energy is bounded. -/
theorem drifts_hard (h : Steep γ b) (hγ : 0 < γ) : Drifts γ b := by
  obtain ⟨r₀,hr₀,c₀,hc₀,c₁,hβ⟩ := turnover_bounds h
  refine ⟨r₀,hr₀,c₀,hc₀,max c₁ 0,le_max_right _ _,fun n m E r hE hr K hM Q hQ _ hK => ?_⟩
  have hr0 : 0 ≤ r := hr₀.le.trans hr
  set R := ((n+2 : ℕ) : ℝ)*E with hRdef
  have hR : 0 ≤ R := by positivity
  let a := cap b r
  have ham : Measurable a := cap_meas h.ang.1 r
  have haA (θ : ℝ) : 0 ≤ a θ ∧ a θ ≤ r := ⟨cap_nn hr0 θ,min_le_right _ _⟩
  have hK' (q : Collision × State n) (hq : before (cool R) q ≠ 0) : rateAt K q.1 = ‖q.1.1.2‖^γ * a (angle q.1.1.2 q.1.2) := by
    rw [hK q hq,hardCut_cap ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr0]
    change ‖q.1.1.2‖^γ * max 0 (cap b r (angle q.1.1.2 q.1.2)) = _
    rw [cap_same hr0]
  have hgm : Measurable (duel m : State (n+2) → ℝ) := by
    unfold duel mixed
    fun_prop
  have hgC (V : State (n+2)) (hV : cool R V ≠ 0) : |duel m V| ≤ 2*R^(m+2) + mixConst m*(2*(R^(m+1)*R)) := by
    have p₀ := calm_pow hV 0 (m+2)
    have p₁ := calm_pow hV 1 (m+2)
    have q₁ : mixed m (‖V 0‖^2) (‖V 1‖^2) ≤ 2*(R^(m+1)*R) := by
      unfold mixed
      have s₁ := mul_le_mul (calm_pow hV 0 (m+1)) (calm_one hV 1) (sq_nonneg _) (by positivity)
      have s₂ := mul_le_mul (calm_one hV 0) (calm_pow hV 1 (m+1)) (by positivity) hR
      linarith
    have q₀ : 0 ≤ mixed m (‖V 0‖^2) (‖V 1‖^2) := by unfold mixed; positivity
    have hD := mixConst_nn m
    have t₁ := mul_le_mul_of_nonneg_left q₁ hD
    have t₂ := mul_nonneg hD q₀
    have t₃ : 0 ≤ (‖V 0‖^2)^(m+2) := by positivity
    have t₄ : 0 ≤ (‖V 1‖^2)^(m+2) := by positivity
    have t₅ : 0 ≤ mixConst m*(2*(R^(m+1)*R)) := by positivity
    have t₆ : 0 ≤ R^(m+2) := by positivity
    unfold duel
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hLm : Measurable (fun V => Q V * (cool R V * duel m V)) := hQ.1.mul ((cool_meas R).mul hgm)
  obtain ⟨i₁,i₂,e₁⟩ := spin_mean (R := R) h.lo h.hi ham haA hLm (calm_int hQ hgm _ hgC)
    (fun V hV => by simp only [hV,zero_mul,mul_zero])
  rw [beat_double hM hQ hR]
  have hb := beat_int (m := m) hM hQ hR
  refine (integral_mono (hb.add (full_mean mirrored_preserving hb).1) i₁
    (beat_pair hγ (fun θ => (haA θ).1) hQ hK')).trans ?_
  rw [e₁]
  refine le_trans ?_ (partner_drift h.lo h.hi hE hc₀.le (le_max_right c₁ 0) hQ m)
  have hpm : Measurable (fun V : State (n+2) => -(c₀*(‖V 0 - V 1‖^γ*((‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2)))) +
      max c₁ 0*mixConst m*(3*(‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 + ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2))) := by fun_prop
  have hD := mixConst_nn m
  have hc₁ : 0 ≤ max c₁ 0 := le_max_right _ _
  have i₃ := calm_int (R := R) hQ hpm (c₀*(2*(1+R)*(2*R^(m+2))) + max c₁ 0*mixConst m*(3*(2*((1+R)*R^(m+1)*R)))) fun V hV => by
    have p₀ := calm_pow hV 0 (m+2)
    have p₁ := calm_pow hV 1 (m+2)
    have g₁ := calm_gap h.lo h.hi hV 0 1
    have g₀ := Real.rpow_nonneg (norm_nonneg (V 0 - V 1)) γ
    have s₀ : 0 ≤ (‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2) := by positivity
    have s₁ := mul_le_mul g₁ (add_le_add p₀ p₁) s₀ (by positivity)
    have s₂ := mul_le_mul_of_nonneg_left s₁ hc₀.le
    have s₃ : 0 ≤ c₀*(‖V 0 - V 1‖^γ*((‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2))) := by positivity
    have u (i j : Fin (n+2)) : ‖V i‖^γ*(‖V i‖^2)^(m+1)*‖V j‖^2 ≤ (1+R)*R^(m+1)*R :=
      mul_le_mul (mul_le_mul (calm_speed h.lo h.hi hV i) (calm_pow hV i _) (by positivity) (by positivity))
        (calm_one hV j) (by positivity) (by positivity)
    have v₀ : 0 ≤ ‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 := by positivity
    have v₁ : 0 ≤ ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2 := by positivity
    have w : 0 ≤ max c₁ 0*mixConst m := mul_nonneg hc₁ hD
    have w₁ := mul_le_mul_of_nonneg_left (show 3*(‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 + ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2) ≤
      3*(2*((1+R)*R^(m+1)*R)) by linarith [u 0 1,u 1 0]) w
    have w₂ : 0 ≤ max c₁ 0*mixConst m*(3*(‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 + ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2)) :=
      mul_nonneg w (by linarith)
    have e : R^(m+2)+R^(m+2) = 2*R^(m+2) := by ring
    rw [e] at s₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine integral_mono i₂ i₃ fun V => ?_
  by_cases hV : cool R V = 0
  · have hV' : cool (((n+2 : ℕ) : ℝ)*E) V = 0 := hV
    simp only [hV,hV',zero_mul,mul_zero,le_refl]
  rw [spin_total]
  have e₂ : (‖V 0 - V 1‖^γ * ∫ σ, a (angle (V 0 - V 1) σ) * turnover (V 0 - V 1) σ ∂sphereLaw) * (Q V * (cool R V * duel m V)) =
      Q V * (cool R V * (‖V 0 - V 1‖^γ * (∫ σ, a (angle (V 0 - V 1) σ) * turnover (V 0 - V 1) σ ∂sphereLaw) * duel m V)) := by ring
  rw [e₂]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (cool_nn R V)) (hQ.2.1 V)
  have hx := mixed_rate h.lo h.hi m (V 0) (V 1)
  have w : 0 ≤ max c₁ 0*mixConst m := mul_nonneg hc₁ hD
  have w₁ := mul_le_mul_of_nonneg_left hx w
  by_cases hk : V 0 - V 1 = 0
  · have h0 : ‖V 0 - V 1‖^γ = 0 := by rw [hk,norm_zero,Real.zero_rpow hγ.ne']
    rw [h0] at w₁ ⊢
    simp only [zero_mul,mul_zero,neg_zero,zero_add] at w₁ ⊢
    exact w₁
  obtain ⟨β₀,β₁⟩ := hβ r hr (V 0 - V 1) hk
  set β := ∫ σ, a (angle (V 0 - V 1) σ) * turnover (V 0 - V 1) σ ∂sphereLaw
  have β₂ : β ≤ max c₁ 0 := β₁.trans (le_max_left _ _)
  have g₀ := Real.rpow_nonneg (norm_nonneg (V 0 - V 1)) γ
  have s₀ : 0 ≤ (‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2) := by positivity
  have q₀ : 0 ≤ mixed m (‖V 0‖^2) (‖V 1‖^2) := by unfold mixed; positivity
  have z₁ := mul_le_mul_of_nonneg_right β₀ (mul_nonneg g₀ s₀)
  have z₂ := mul_le_mul_of_nonneg_right β₂ (mul_nonneg hD (mul_nonneg g₀ q₀))
  unfold duel
  nlinarith

end Kinetic.NoCut
end
