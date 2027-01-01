module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailCollision
public import Kinetic.TailSmooth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

open Graze

section Scalar

variable {lo hi N a s d d' D G t : ℝ}

theorem shift_abs (h0 : 0 ≤ lo) (hN : ∀ x ∈ Icc lo hi, curv x ≤ N) (hN0 : 0 ≤ N) (ha : a ∈ Icc lo hi)
    (hs : s ∈ Icc lo hi) (ha' : a-d ∈ Icc lo hi) (hs' : s+d ∈ Icc lo hi) (hD : |d| ≤ D)
    (hG : |a-s| ≤ G) : |shift a s d| ≤ N*(G*D) + 2*N*D^2 := by
  have h₁ := shift_taylor h0 hN ha hs ha' hs'
  have h₂ := (slope_lip h0 hN hs ha).trans (mul_le_mul_of_nonneg_left hG hN0)
  have h₃ : |(slope a - slope s) * d| ≤ N*G*D := by
    rw [abs_mul]
    exact mul_le_mul h₂ hD (abs_nonneg _) ((abs_nonneg _).trans h₂)
  have h₄ : d^2 ≤ D^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hD 2
    rwa [sq_abs] at this
  have h₅ : 2*N*d^2 ≤ 2*N*D^2 := mul_le_mul_of_nonneg_left h₄ (by positivity)
  have e : shift a s d = (shift a s d + (slope a - slope s) * d) - (slope a - slope s) * d := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

theorem shift_two (h0 : 0 ≤ lo) (hN : ∀ x ∈ Icc lo hi, curv x ≤ N) (hN0 : 0 ≤ N) (ha : a ∈ Icc lo hi)
    (hs : s ∈ Icc lo hi) (ha' : a-d ∈ Icc lo hi) (hs' : s+d ∈ Icc lo hi) (ha₂ : a-d' ∈ Icc lo hi)
    (hs₂ : s+d' ∈ Icc lo hi) (hD : |d| ≤ D) (hD' : |d'| ≤ D) (hG : |a-s| ≤ G) (ht : 0 ≤ t)
    (hp : d+d' = 2*t*(a-s)) : |shift a s d + shift a s d'| ≤ 2*N*t*G^2 + 4*N*D^2 := by
  have h₁ := shift_taylor h0 hN ha hs ha' hs'
  have h₂ := shift_taylor h0 hN ha hs ha₂ hs₂
  have h₃ := (slope_lip h0 hN hs ha).trans (mul_le_mul_of_nonneg_left hG hN0)
  have h₄ (x : ℝ) (hx : |x| ≤ D) : 2*N*x^2 ≤ 2*N*D^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h₅ : |(slope a - slope s) * (d+d')| ≤ N*G*(2*t*G) := by
    rw [abs_mul,hp,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    exact mul_le_mul h₃ (mul_le_mul_of_nonneg_left hG (by positivity)) (by positivity)
      ((abs_nonneg _).trans h₃)
  have e : shift a s d + shift a s d' = (shift a s d + (slope a - slope s) * d) +
      (shift a s d' + (slope a - slope s) * d') - (slope a - slope s) * (d+d') := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have k₁ := h₄ d hD
  have k₂ := h₄ d' hD'
  have k₃ : N*G*(2*t*G) = 2*N*t*G^2 := by ring
  linarith

theorem shift_upper (h0 : 0 ≤ lo) (hN : ∀ x ∈ Icc lo hi, curv x ≤ N) (hN0 : 0 ≤ N) (ha : a ∈ Icc lo hi)
    (hs : s ∈ Icc lo hi) (ha' : a-d ∈ Icc lo hi) (hs' : s+d ∈ Icc lo hi) (ha₂ : a-d' ∈ Icc lo hi)
    (hs₂ : s+d' ∈ Icc lo hi) (hD : |d| ≤ D) (hD' : |d'| ≤ D) (hsa : s ≤ a) (ht : 0 ≤ t)
    (hp : d+d' = 2*t*(a-s)) : shift a s d + shift a s d' ≤ 4*N*D^2 := by
  have h₁ := (abs_le.mp (shift_taylor h0 hN ha hs ha' hs')).2
  have h₂ := (abs_le.mp (shift_taylor h0 hN ha hs ha₂ hs₂)).2
  have h₃ := slope_mono (h0.trans hs.1) hsa
  have h₄ (x : ℝ) (hx : |x| ≤ D) : 2*N*x^2 ≤ 2*N*D^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h₅ : 0 ≤ (slope a - slope s) * (d+d') := by
    rw [hp]
    exact mul_nonneg (sub_nonneg.mpr h₃) (mul_nonneg (by positivity) (sub_nonneg.mpr hsa))
  have k₁ := h₄ d hD
  have k₂ := h₄ d' hD'
  linarith

theorem curv_near {e : ℝ} (he : 0 ≤ e) : ∀ x ∈ Icc (e/16) (4*e), curv x ≤ 12*16^6*(e^2/(1+e)^5) := by
  intro x hx
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ e/16).trans hx.1
  have h₁ : x^2 ≤ (4*e)^2 := pow_le_pow_left₀ hx0 hx.2 2
  have h₂ : ((1+e)/16)^5 ≤ (1+x)^5 := pow_le_pow_left₀ (by positivity) (by linarith [hx.1]) 5
  unfold curv
  calc 12*x^2/(1+x)^5 ≤ 12*(4*e)^2/((1+e)/16)^5 := by gcongr
    _ = _ := by field_simp; ring

theorem curv_small {e : ℝ} (he : 0 ≤ e) (h1 : e ≤ 1) :
    ∀ x ∈ Icc 0 (2*e), curv x ≤ 12*16^6*(e^2/(1+e)^5) := by
  intro x hx
  refine (curv_double he x hx).trans ?_
  rw [min_eq_left h1,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₂ : (1+e)^5 ≤ 2^5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 48*e^2)
  nlinarith [sq_nonneg e]

theorem bend_double {x y : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ y) (h₂ : y ≤ 2*x) : bend x ≤ 32 * bend y := by
  unfold bend
  have h₃ : (1+y)^5 ≤ (2*(1+x))^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h₄ : x^3 ≤ y^3 := pow_le_pow_left₀ hx h₁ 3
  have hy : 0 ≤ y := hx.trans h₁
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc x^3*(1+y)^5 ≤ y^3*(2*(1+x))^5 := by gcongr
    _ = _ := by ring

theorem bend_le_self {x : ℝ} (hx : 0 ≤ x) : bend x ≤ min 1 x := by
  unfold bend
  have h₁ : x^3 ≤ (1+x)^3 := pow_le_pow_left₀ hx (by linarith) 3
  have h₂ : (1+x)^3 ≤ (1+x)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : x^2 ≤ (1+x)^2 := pow_le_pow_left₀ hx (by linarith) 2
  have h₄ : (1+x)^2 ≤ (1+x)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine le_min ?_ ?_ <;> rw [div_le_iff₀ (by positivity)]
  · linarith
  · nlinarith

theorem bend_sat {x : ℝ} (hx : 0 ≤ x) : x * bend x ≤ sat x^4 := by
  unfold bend sat
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : (1+x)^4 ≤ (1+x)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hx 4)
  linarith

end Scalar

variable {c k : Vel} {σ : Direction}

/-- Bounds that hold after each collision if the first particle is the faster one. -/
theorem after_bounds (h : ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • k‖) (σ : Direction) :
    |gain c k σ| ≤ 3 * (‖step k σ‖/2) * ‖c + (1/2:ℝ) • k‖ ∧
    ‖c + (1/2:ℝ) • k‖^2 - gain c k σ ∈ Icc 0 (2*‖c + (1/2:ℝ) • k‖^2) ∧
    ‖c - (1/2:ℝ) • k‖^2 + gain c k σ ∈ Icc 0 (2*‖c + (1/2:ℝ) • k‖^2) := by
  have h₁ := gain_bound c k σ
  have e₁ := post_first c k σ
  have e₂ := post_second c k σ
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have p₁ : 0 ≤ ‖c + (1/2:ℝ) • k‖^2 - gain c k σ := by rw [← e₁]; positivity
  have p₂ : 0 ≤ ‖c - (1/2:ℝ) • k‖^2 + gain c k σ := by rw [← e₂]; positivity
  refine ⟨?_,⟨p₁,by linarith⟩,⟨p₂,by linarith⟩⟩
  have h₂ : ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖ ≤ 2 * ‖c + (1/2:ℝ) • k‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e₂]
    nlinarith [sq_nonneg ‖c + (1/2:ℝ) • k‖]
  refine h₁.trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add h h₂) (by positivity : 0 ≤ ‖step k σ‖/2)
  linarith

theorem gap_bound (h : ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • k‖) :
    |‖c + (1/2:ℝ) • k‖^2 - ‖c - (1/2:ℝ) • k‖^2| ≤ 2 * ‖k‖ * ‖c + (1/2:ℝ) • k‖ := by
  have h₁ := norm_sub_norm_le (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
  rw [← relative_eq] at h₁
  have h₂ := norm_nonneg (c - (1/2:ℝ) • k)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₂ h 2))]
  nlinarith [norm_nonneg k,mul_nonneg (norm_nonneg k) (sub_nonneg.mpr h)]

theorem step_flip_norm (hk : k ≠ 0) (σ : Direction) : ‖step k (dirMap (axialTurn k) σ)‖ = ‖step k σ‖ := by
  have hsq' := step_half hk (dirMap (axialTurn k) σ)
  rw [half_flip,← step_half hk σ] at hsq'
  rw [← abs_of_nonneg (norm_nonneg (step k σ)),← abs_of_nonneg (norm_nonneg (step k (dirMap _ σ)))]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq'

theorem step_speed (hk : k ≠ 0) (σ : Direction) : (‖step k σ‖/2)^2 = half k σ * ‖k‖^2 ∧
    ‖step k σ‖/2 ≤ ‖k‖ := by
  have h := step_half hk σ
  have e : (‖step k σ‖/2)^2 = half k σ * ‖k‖^2 := by rw [div_pow,h]; ring
  refine ⟨e,le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [e]
  exact mul_le_of_le_one_left (sq_nonneg _) (half_le k σ)

/-- Velocities that are close to each other stay in one interval of energies. -/
theorem near_interval (h : ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • k‖)
    (hn : ‖k‖ ≤ ‖c + (1/2:ℝ) • k‖/2 ∨ ‖c + (1/2:ℝ) • k‖^2 ≤ 1) :
    ∃ lo hi, 0 ≤ lo ∧ (∀ x ∈ Icc lo hi, curv x ≤
        12*16^6*((‖c + (1/2:ℝ) • k‖^2)^2/(1+‖c + (1/2:ℝ) • k‖^2)^5)) ∧
      ‖c + (1/2:ℝ) • k‖^2 ∈ Icc lo hi ∧ ‖c - (1/2:ℝ) • k‖^2 ∈ Icc lo hi ∧
      ∀ σ, ‖c + (1/2:ℝ) • k‖^2 - gain c k σ ∈ Icc lo hi ∧ ‖c - (1/2:ℝ) • k‖^2 + gain c k σ ∈ Icc lo hi := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rcases hn with hn|hn
  · refine ⟨‖c + (1/2:ℝ) • k‖^2/16,4*‖c + (1/2:ℝ) • k‖^2,by positivity,curv_near (sq_nonneg _),?_,?_,
      fun σ => ?_⟩
    · constructor <;> linarith [sq_nonneg ‖c + (1/2:ℝ) • k‖]
    · have h₁ := norm_sub_norm_le (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
      rw [← relative_eq] at h₁
      have h₂ : ‖c + (1/2:ℝ) • k‖/4 ≤ ‖c - (1/2:ℝ) • k‖ := by linarith [norm_nonneg (c + (1/2:ℝ) • k)]
      have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
      constructor
      · linarith
      · linarith [sq_nonneg ‖c + (1/2:ℝ) • k‖]
    · obtain ⟨_,b₁,b₂⟩ := after_bounds h σ
      have hc : ‖c + (1/2:ℝ) • k‖ ≤ ‖c‖ + ‖k‖/2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_half]
      have hl := norm_direction_scaled k σ
      have h₁ : ‖c + (1/2:ℝ) • k‖/4 ≤ ‖c + (1/2:ℝ) • (‖k‖ • σ.val)‖ := by
        have := norm_sub_norm_le c (-((1/2:ℝ) • (‖k‖ • σ.val)))
        rw [sub_neg_eq_add,norm_neg,norm_half,hl] at this
        linarith [norm_nonneg (c + (1/2:ℝ) • k)]
      have h₂ : ‖c + (1/2:ℝ) • k‖/4 ≤ ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖ := by
        have := norm_sub_norm_le c ((1/2:ℝ) • (‖k‖ • σ.val))
        rw [norm_half,hl] at this
        linarith [norm_nonneg (c + (1/2:ℝ) • k)]
      have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
      have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
      rw [post_first] at h₃
      rw [post_second] at h₄
      have := sq_nonneg ‖c + (1/2:ℝ) • k‖
      exact ⟨⟨by linarith,by linarith [b₁.2]⟩,⟨by linarith,by linarith [b₂.2]⟩⟩
  · refine ⟨0,2*‖c + (1/2:ℝ) • k‖^2,le_rfl,curv_small (sq_nonneg _) hn,?_,?_,fun σ => (after_bounds h σ).2⟩
    · constructor <;> linarith [sq_nonneg ‖c + (1/2:ℝ) • k‖]
    · constructor <;> linarith [sq_nonneg ‖c + (1/2:ℝ) • k‖,sq_nonneg ‖c - (1/2:ℝ) • k‖]

/-- First and second order bounds for velocities that are close to each other. -/
theorem near_collision (hk : k ≠ 0) (h : ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • k‖)
    (hn : ‖k‖ ≤ ‖c + (1/2:ℝ) • k‖/2 ∨ ‖c + (1/2:ℝ) • k‖^2 ≤ 1) :
    |jump energyTest ((c,k),σ)| ≤ 24*(12*16^6)*bend (‖c + (1/2:ℝ) • k‖^2) * (‖k‖ * (‖step k σ‖/2)) ∧
    |axialJump energyTest ((c,k),σ)| ≤
      44*(12*16^6)*bend (‖c + (1/2:ℝ) • k‖^2) * (half k σ * ‖k‖^2) := by
  obtain ⟨lo,hi,h0,hN,i₁,i₂,hall⟩ := near_interval h hn
  obtain ⟨i₃,i₄⟩ := hall σ
  obtain ⟨i₅,i₆⟩ := hall (dirMap (axialTurn k) σ)
  have hG := gap_bound h
  have hD := (after_bounds h σ).1
  have hD' := (after_bounds h (dirMap (axialTurn k) σ)).1
  rw [step_flip_norm hk] at hD'
  obtain ⟨s₁,s₂⟩ := step_speed hk σ
  have hp := gain_pair hk c σ
  have ht := half_nn k σ
  have hN0 : 0 ≤ 12*16^6*((‖c + (1/2:ℝ) • k‖^2)^2/(1+‖c + (1/2:ℝ) • k‖^2)^5) := by positivity
  have a₁ := shift_abs h0 hN hN0 i₁ i₂ i₃ i₄ hD hG
  have a₂ := shift_two h0 hN hN0 i₁ i₂ i₃ i₄ i₅ i₆ hD hD' hG ht hp
  constructor
  · rw [tail_jump]
    refine a₁.trans ?_
    set v := ‖c + (1/2:ℝ) • k‖
    set q := ‖step k σ‖/2
    set r := ‖k‖
    have hq : 0 ≤ q := by positivity
    have e : 24*(12*16^6)*bend (v^2) * (r*q) = 12*16^6*((v^2)^2/(1+v^2)^5) * (24*(v^2*(r*q))) := by
      unfold bend
      ring
    rw [e]
    have hr : q^2 ≤ r*q := by nlinarith
    have : 2*r*v*(3*q*v) + 2*(3*q*v)^2 ≤ 24*(v^2*(r*q)) := by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg v)]
    calc _ = 12*16^6*((v^2)^2/(1+v^2)^5) * (2*r*v*(3*q*v) + 2*(3*q*v)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hN0
  · change |jump energyTest ((c,k),σ) + jump energyTest ((c,k),dirMap (axialTurn k) σ)| ≤ _
    rw [tail_jump,tail_jump]
    refine a₂.trans (le_of_eq ?_)
    rw [← s₁]
    unfold bend
    linear_combination (-(8*(12*16^6)*((‖c + (1/2:ℝ) • k‖^2)^2/(1+‖c + (1/2:ℝ) • k‖^2)^5)
      * ‖c + (1/2:ℝ) • k‖^2)) * s₁

theorem low_jump (z : Collision) : jump lowEnergy z = -jump energyTest z := by
  obtain ⟨⟨c,k⟩,σ⟩ := z
  have e : ∀ x y : Vel, pairTest lowEnergy x y = ‖x + (1/2:ℝ) • y‖^2 + ‖x - (1/2:ℝ) • y‖^2 -
      pairTest energyTest x y := by
    intro x y
    simp only [pairTest,lowEnergy,energyTest]
    ring
  simp only [jump,e,post_first,post_second]
  ring

/-- The gain is of second order in the angle. -/
theorem upper_collision (hk : k ≠ 0) (h : ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • k‖) :
    axialJump energyTest ((c,k),σ) ≤ 2^17 * (half k σ * (‖c + (1/2:ℝ) • k‖^2 * sat (‖c + (1/2:ℝ) • k‖^2)^3)) := by
  obtain ⟨s₁,s₂⟩ := step_speed hk σ
  have ht := half_nn k σ
  have hku := norm_sub_le (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
  rw [← relative_eq] at hku
  have hr : ‖k‖^2 ≤ 4*‖c + (1/2:ℝ) • k‖^2 := by
    have := pow_le_pow_left₀ (norm_nonneg k) (hku.trans (add_le_add le_rfl h)) 2
    linarith
  have he := sq_nonneg ‖c + (1/2:ℝ) • k‖
  have hS := sat_nn he
  have hm := min_le_sat he
  rcases le_total (‖c + (1/2:ℝ) • k‖^2) 1 with h1|h1
  · obtain ⟨hD,i₃,i₄⟩ := after_bounds h σ
    obtain ⟨hD',i₅,i₆⟩ := after_bounds h (dirMap (axialTurn k) σ)
    rw [step_flip_norm hk] at hD'
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    have i₁ : ‖c + (1/2:ℝ) • k‖^2 ∈ Icc 0 (2*‖c + (1/2:ℝ) • k‖^2) := ⟨he,by linarith⟩
    have i₂ : ‖c - (1/2:ℝ) • k‖^2 ∈ Icc 0 (2*‖c + (1/2:ℝ) • k‖^2) := ⟨sq_nonneg _,by linarith⟩
    have a₁ := shift_upper le_rfl (curv_double he) (by positivity) i₁ i₂ i₃ i₄ i₅ i₆ hD hD' hs ht
      (gain_pair hk c σ)
    change jump energyTest ((c,k),σ) + jump energyTest ((c,k),dirMap (axialTurn k) σ) ≤ _
    rw [tail_jump,tail_jump]
    refine a₁.trans ?_
    rw [min_eq_left h1] at hm ⊢
    set e := ‖c + (1/2:ℝ) • k‖^2
    have e₁ : (3*(‖step k σ‖/2)*‖c + (1/2:ℝ) • k‖)^2 = 9*(half k σ * ‖k‖^2)*e := by
      rw [mul_pow,mul_pow,s₁]
      ring
    rw [e₁]
    have h₂ : half k σ * ‖k‖^2 ≤ half k σ * (4*e) := mul_le_mul_of_nonneg_left hr ht
    have h₃ : e^3 ≤ (2*sat e)^3 := pow_le_pow_left₀ he hm 3
    calc 4*(48*e^2)*(9*(half k σ * ‖k‖^2)*e) ≤ 4*(48*e^2)*(9*(half k σ * (4*e))*e) := by gcongr
      _ = 6912*(half k σ * e)*e^3 := by ring
      _ ≤ 6912*(half k σ * e)*(2*sat e)^3 := by gcongr
      _ = 55296*(half k σ * (e*sat e^3)) := by ring
      _ ≤ _ := by
        have : 0 ≤ half k σ * (e*sat e^3) := by positivity
        nlinarith
  · have a₁ := low_mild.axial ((c,k),σ)
    have e : axialJump energyTest ((c,k),σ) = -axialJump lowEnergy ((c,k),σ) := by
      simp only [axialJump,low_jump]
      ring
    rw [e]
    have a₂ := (neg_le_abs _).trans a₁
    refine a₂.trans ?_
    change 3*50*‖step k σ‖^2 ≤ _
    rw [step_half hk]
    rw [min_eq_right h1] at hm
    set e := ‖c + (1/2:ℝ) • k‖^2
    have h₃ : (1/2)^3 ≤ sat e^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h₂ : half k σ * ‖k‖^2 ≤ half k σ * (4*e) := mul_le_mul_of_nonneg_left hr ht
    have h₄ : 0 ≤ half k σ * e := by positivity
    have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
    norm_num at h₅ ⊢
    nlinarith

end Tail

end Kinetic
end
