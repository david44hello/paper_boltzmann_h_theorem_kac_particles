module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailScalar
public import Kinetic.GrazeSphere
public import Kinetic.AxialCancellation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

open Graze

/-- The test function of the energy at large velocities, at the level one. -/
def energyTest (v : Vel) : ℝ := lev (‖v‖^2)

/-- The part of the energy that is exchanged at the angle between k and σ. -/
def half (k : Vel) (σ : Direction) : ℝ := (1 - Real.cos (angle k σ)) / 2

theorem half_nn (k : Vel) (σ : Direction) : 0 ≤ half k σ := div_nonneg (drop_nn _) (by norm_num)
theorem half_le (k : Vel) (σ : Direction) : half k σ ≤ 1 := by
  unfold half
  linarith [drop_two (angle k σ)]

variable {c k : Vel} {σ : Direction}

/-- The energy that the second particle receives. -/
def gain (c k : Vel) (σ : Direction) : ℝ := -inner ℝ c (step k σ)

theorem post_first (c k : Vel) (σ : Direction) :
    ‖c + (1/2:ℝ) • (‖k‖ • σ.val)‖^2 = ‖c + (1/2:ℝ) • k‖^2 - gain c k σ := by
  have hn := norm_direction_scaled k σ
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul (1/2:ℝ) (‖k‖ • σ.val),norm_smul (1/2:ℝ) k,hn,
    real_inner_smul_right c (‖k‖ • σ.val),real_inner_smul_right c k,gain,step,inner_sub_right]
  ring

theorem post_second (c k : Vel) (σ : Direction) :
    ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖^2 = ‖c - (1/2:ℝ) • k‖^2 + gain c k σ := by
  have hn := norm_direction_scaled k σ
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul (1/2:ℝ) (‖k‖ • σ.val),norm_smul (1/2:ℝ) k,hn,
    real_inner_smul_right c (‖k‖ • σ.val),real_inner_smul_right c k,gain,step,inner_sub_right]
  ring

theorem tail_jump (c k : Vel) (σ : Direction) : jump energyTest ((c,k),σ) =
    shift (‖c + (1/2:ℝ) • k‖^2) (‖c - (1/2:ℝ) • k‖^2) (gain c k σ) := by
  simp only [jump,pairTest,energyTest,post_first,post_second,shift]
  ring

theorem step_half (hk : k ≠ 0) (σ : Direction) : ‖step k σ‖^2 = 4 * half k σ * ‖k‖^2 := by
  rw [step_square hk,half]
  ring

theorem energy_gap (c k : Vel) : ‖c + (1/2:ℝ) • k‖^2 - ‖c - (1/2:ℝ) • k‖^2 = 2 * inner ℝ c k := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right]
  ring

theorem gain_pair (hk : k ≠ 0) (c : Vel) (σ : Direction) :
    gain c k σ + gain c k (dirMap (axialTurn k) σ) =
      2 * half k σ * (‖c + (1/2:ℝ) • k‖^2 - ‖c - (1/2:ℝ) • k‖^2) := by
  have h := congrArg (fun x => inner ℝ c x) (step_flip hk σ)
  simp only [inner_add_right,real_inner_smul_right] at h
  rw [energy_gap,gain,gain,half]
  linarith

theorem half_flip (k : Vel) (σ : Direction) : half k (dirMap (axialTurn k) σ) = half k σ := by
  unfold half
  rw [axialTurn_angle]

theorem inner_difference (x y : Vel) : inner ℝ (x-y) (x+y) = ‖x‖^2 - ‖y‖^2 := by
  rw [inner_add_right,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm y x]
  ring

theorem norm_half (x : Vel) : ‖(1/2:ℝ) • x‖ = ‖x‖/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  ring

/-- Bounds for the velocities after a collision. -/
theorem gain_bound (c k : Vel) (σ : Direction) :
    |gain c k σ| ≤ ‖step k σ‖/2 * (‖c - (1/2:ℝ) • k‖ + ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖) := by
  set w := c - (1/2:ℝ) • k with hw
  set w' := c - (1/2:ℝ) • (‖k‖ • σ.val) with hw'
  have h₁ : gain c k σ = inner ℝ (w' - w) (w' + w) := by
    have := post_second c k σ
    rw [← hw,← hw'] at this
    rw [inner_difference]
    linarith
  have h₂ : w' - w = (-(1/2:ℝ)) • step k σ := by
    rw [hw,hw',step]
    module
  rw [h₁]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [h₂,norm_smul,Real.norm_eq_abs]
  have h₃ : |-(1/2:ℝ)| = 1/2 := by norm_num
  rw [h₃]
  have h₄ := norm_add_le w' w
  have := norm_nonneg (step k σ)
  calc 1/2 * ‖step k σ‖ * ‖w'+w‖ ≤ 1/2 * ‖step k σ‖ * (‖w'‖+‖w‖) := by gcongr
    _ = _ := by ring

theorem second_near (c k : Vel) (σ : Direction) :
    ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖ ≤ ‖c - (1/2:ℝ) • k‖ + ‖step k σ‖/2 ∧
    ‖step k σ‖/2 - ‖c - (1/2:ℝ) • k‖ ≤ ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖ := by
  have h : c - (1/2:ℝ) • (‖k‖ • σ.val) = (c - (1/2:ℝ) • k) - (1/2:ℝ) • step k σ := by
    rw [step]
    module
  have hn := norm_half (step k σ)
  rw [h]
  constructor
  · refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [hn]
  · have := norm_sub_norm_le ((1/2:ℝ) • step k σ) (c - (1/2:ℝ) • k)
    rw [hn,norm_sub_rev ((1/2:ℝ) • step k σ)] at this
    exact this

/-- The fast particle keeps a part of its speed, for angles up to a right angle. -/
theorem first_far (hk : k ≠ 0) (hh : half k σ ≤ 1/2) :
    7/10 * ‖k‖ - ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • (‖k‖ • σ.val)‖ := by
  have h : c + (1/2:ℝ) • (‖k‖ • σ.val) = (1/2:ℝ) • (k + ‖k‖ • σ.val) - -(c - (1/2:ℝ) • k) := by module
  have h₁ : ‖k + ‖k‖ • σ.val‖^2 = 4 * ‖k‖^2 * (1 - half k σ) := by
    rw [norm_add_sq_real,norm_direction_scaled,cos_eq hk,half]
    ring
  have h₂ : (7/10 * ‖k‖)^2 ≤ ‖(1/2:ℝ) • (k + ‖k‖ • σ.val)‖^2 := by
    rw [norm_half,div_pow,h₁]
    nlinarith [sq_nonneg ‖k‖,mul_nonneg (sq_nonneg ‖k‖) (sub_nonneg.mpr hh)]
  have h₃ : 7/10 * ‖k‖ ≤ ‖(1/2:ℝ) • (k + ‖k‖ • σ.val)‖ :=
    le_of_sq_le_sq h₂ (norm_nonneg _)
  rw [h]
  have := norm_sub_norm_le ((1/2:ℝ) • (k + ‖k‖ • σ.val)) (-(c - (1/2:ℝ) • k))
  rw [norm_neg] at this
  linarith

theorem relative_eq (c k : Vel) : k = (c + (1/2:ℝ) • k) - (c - (1/2:ℝ) • k) := by module

/-- The regime in which the slow particle receives an energy that is large compared to its own. -/
theorem slow_first (hk : k ≠ 0) (hh : half k σ ≤ 1/2)
    (h₁ : ‖c - (1/2:ℝ) • k‖ ≤ 1/2^14 * ‖c + (1/2:ℝ) • k‖) (h₂ : ‖c - (1/2:ℝ) • k‖ ≤ 1/2^14)
    (h₃ : 128 * ‖c - (1/2:ℝ) • k‖ ≤ ‖step k σ‖/2) :
    shift (‖c + (1/2:ℝ) • k‖^2) (‖c - (1/2:ℝ) • k‖^2) (gain c k σ) ≤
      -(sat (‖c + (1/2:ℝ) • k‖^2)^3 * sat (half k σ * ‖c + (1/2:ℝ) • k‖^2))/256 := by
  have hf := first_far (c := c) hk hh
  have hs := second_near c k σ
  have hsq := step_half hk σ
  have ht := half_nn k σ
  have e₁ := post_first c k σ
  have e₂ := post_second c k σ
  have hku := norm_sub_le (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
  have hkl := norm_sub_norm_le (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
  rw [← relative_eq] at hku hkl
  set v := ‖c + (1/2:ℝ) • k‖
  set w := ‖c - (1/2:ℝ) • k‖
  set v' := ‖c + (1/2:ℝ) • (‖k‖ • σ.val)‖
  set w' := ‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖
  set h := ‖step k σ‖
  set t := half k σ
  set r := ‖k‖
  have hv : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hh0 : 0 ≤ h := norm_nonneg _
  have hr1 : 9/10 * v ≤ r := by linarith
  have hr2 : r ≤ 11/10 * v := by linarith
  have q₁ : (9/10*v)^2 ≤ r^2 := pow_le_pow_left₀ (by positivity) hr1 2
  have q₂ : r^2 ≤ (11/10*v)^2 := pow_le_pow_left₀ hr hr2 2
  refine shift_loss (sq_nonneg v) (sq_nonneg w) (pow_le_pow_left₀ hw (by linarith) 2)
    (mul_nonneg ht (sq_nonneg v)) ?_ ?_ ?_
  · rw [← e₁]
    have : v/4 ≤ v' := by linarith
    have := pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  · rw [← e₂]
    have k₁ : h*(127/256) ≤ w' := by linarith [hs.2]
    have k₂ := pow_le_pow_left₀ (by positivity) k₁ 2
    have k₃ : t*(9/10*v)^2 ≤ t*r^2 := mul_le_mul_of_nonneg_left q₁ ht
    nlinarith
  · have k₁ : w^2 ≤ (h/256)^2 := pow_le_pow_left₀ hw (by linarith) 2
    have k₂ : t*r^2 ≤ t*(11/10*v)^2 := mul_le_mul_of_nonneg_left q₂ ht
    have k₃ : w^2 ≤ (1/2^14)^2 := pow_le_pow_left₀ hw h₂ 2
    have hY : 0 ≤ t*v^2 := mul_nonneg ht (sq_nonneg v)
    have k₄ : w^2 ≤ 1/2^13 * min (t*v^2) 1 := by
      rcases le_total (t*v^2) 1 with hy|hy
      · rw [min_eq_left hy]
        norm_num at k₁ ⊢
        nlinarith
      · rw [min_eq_right hy]
        norm_num at k₃ ⊢
        linarith
    have k₅ := min_le_sat hY
    have k₆ := sat_le_self (sq_nonneg w)
    norm_num at k₄ ⊢
    linarith

/-- The regime in which the energy of the slow particle changes little. -/
theorem slow_second (hk : k ≠ 0)
    (h₁ : ‖c - (1/2:ℝ) • k‖ ≤ 1/2^14 * ‖c + (1/2:ℝ) • k‖) (h₂ : ‖c - (1/2:ℝ) • k‖ ≤ 1/2^14)
    (h₃ : ‖step k σ‖/2 ≤ 128 * ‖c - (1/2:ℝ) • k‖) :
    shift (‖c + (1/2:ℝ) • k‖^2) (‖c - (1/2:ℝ) • k‖^2) (gain c k σ) +
      shift (‖c + (1/2:ℝ) • k‖^2) (‖c - (1/2:ℝ) • k‖^2) (gain c k (dirMap (axialTurn k) σ)) ≤
      -(sat (‖c + (1/2:ℝ) • k‖^2)^3 * sat (half k σ * ‖c + (1/2:ℝ) • k‖^2))/128 := by
  have hp := gain_pair hk c σ
  have hsq := step_half hk σ
  have hsq' := step_half hk (dirMap (axialTurn k) σ)
  rw [half_flip,← hsq] at hsq'
  have hst : ‖step k (dirMap (axialTurn k) σ)‖ = ‖step k σ‖ := by
    rw [← abs_of_nonneg (norm_nonneg (step k σ)),← abs_of_nonneg (norm_nonneg (step k (dirMap _ σ)))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq'
  have ht := half_nn k σ
  have hku := norm_sub_le (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k)
  rw [← relative_eq] at hku
  have hg (τ : Direction) (hτ : ‖step k τ‖ = ‖step k σ‖) :
      |gain c k τ| ≤ ‖step k σ‖/2 * (130 * ‖c - (1/2:ℝ) • k‖) ∧
      ‖c + (1/2:ℝ) • k‖^2 - gain c k τ ∈ Icc 0 (2*‖c + (1/2:ℝ) • k‖^2) ∧
      ‖c - (1/2:ℝ) • k‖^2 + gain c k τ ∈ Icc 0 (2*‖c + (1/2:ℝ) • k‖^2) := by
    have b₁ := gain_bound c k τ
    have b₂ := (second_near c k τ).1
    rw [hτ] at b₁ b₂
    have b₃ : |gain c k τ| ≤ ‖step k σ‖/2 * (130 * ‖c - (1/2:ℝ) • k‖) :=
      b₁.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have e₁ := post_first c k τ
    have e₂ := post_second c k τ
    have p₁ : 0 ≤ ‖c + (1/2:ℝ) • k‖^2 - gain c k τ := by rw [← e₁]; positivity
    have p₂ : 0 ≤ ‖c - (1/2:ℝ) • k‖^2 + gain c k τ := by rw [← e₂]; positivity
    have p₃ : ‖c - (1/2:ℝ) • k‖^2 ≤ ‖c + (1/2:ℝ) • k‖^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) (h₁.trans ?_) 2
      norm_num
      linarith [norm_nonneg (c + (1/2:ℝ) • k)]
    exact ⟨b₃,⟨p₁,by linarith⟩,⟨p₂,by linarith⟩⟩
  obtain ⟨g₁,i₁,i₂⟩ := hg σ rfl
  obtain ⟨g₂,i₃,i₄⟩ := hg _ hst
  exact slow_scalar (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ht hku hsq h₁ h₂ hp
    g₁ g₂ i₁ i₂ i₃ i₄

/-- If one particle is slow, then the two symmetric collisions lower the test function. -/
theorem slow_collision (hk : k ≠ 0) (hh : half k σ ≤ 1/2)
    (h₁ : ‖c - (1/2:ℝ) • k‖ ≤ 1/2^14 * ‖c + (1/2:ℝ) • k‖) (h₂ : ‖c - (1/2:ℝ) • k‖ ≤ 1/2^14) :
    axialJump energyTest ((c,k),σ) ≤
      -(sat (‖c + (1/2:ℝ) • k‖^2)^3 * sat (half k σ * ‖c + (1/2:ℝ) • k‖^2))/128 := by
  change jump energyTest ((c,k),σ) + jump energyTest ((c,k),dirMap (axialTurn k) σ) ≤ _
  rw [tail_jump,tail_jump]
  rcases le_total (128 * ‖c - (1/2:ℝ) • k‖) (‖step k σ‖/2) with h|h
  · have hst : ‖step k (dirMap (axialTurn k) σ)‖ = ‖step k σ‖ := by
      have hsq' := step_half hk (dirMap (axialTurn k) σ)
      rw [half_flip,← step_half hk σ] at hsq'
      rw [← abs_of_nonneg (norm_nonneg (step k σ)),← abs_of_nonneg (norm_nonneg (step k (dirMap _ σ)))]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq'
    have a₁ := slow_first hk hh h₁ h₂ h
    have a₂ := slow_first (σ := dirMap (axialTurn k) σ) hk (by rw [half_flip]; exact hh) h₁ h₂
      (by rw [hst]; exact h)
    rw [half_flip] at a₂
    linarith
  · exact slow_second hk h₁ h₂ h

end Tail

end Kinetic
end
