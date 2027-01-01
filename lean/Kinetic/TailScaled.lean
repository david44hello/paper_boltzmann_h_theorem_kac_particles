module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailLevel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

open Graze

/-- The larger and the smaller speed of a pair. -/
def fast (p : Pair) : ℝ := max ‖p.1 + (1/2:ℝ) • p.2‖ ‖p.1 - (1/2:ℝ) • p.2‖
def slow (p : Pair) : ℝ := min ‖p.1 + (1/2:ℝ) • p.2‖ ‖p.1 - (1/2:ℝ) • p.2‖

/-- The exchanged part, if the two particles are not distinguished. -/
def mini (k : Vel) (σ : Direction) : ℝ := min (half k σ) (1 - half k σ)

theorem mini_nn (k : Vel) (σ : Direction) : 0 ≤ mini k σ :=
  le_min (half_nn k σ) (sub_nonneg.mpr (half_le k σ))

theorem fast_nn (p : Pair) : 0 ≤ fast p := (norm_nonneg _).trans (le_max_left _ _)
theorem slow_nn (p : Pair) : 0 ≤ slow p := le_min (norm_nonneg _) (norm_nonneg _)

variable {φ : Density} {c k : Vel} {σ : Direction}

theorem test_swap (φ : Density) (c k : Vel) : pairTest φ c (-k) = pairTest φ c k := by
  simp [pairTest,sub_eq_add_neg,add_comm]

theorem jump_swap (φ : Density) (c k : Vel) (σ : Direction) : jump φ ((c,-k),σ) = jump φ ((c,k),σ) := by
  simp only [jump,test_swap,norm_neg]

theorem turn_swap (k : Vel) : axialTurn (-k) = axialTurn k := by
  have : Submodule.span ℝ ({-k} : Set Vel) = Submodule.span ℝ {k} := by
    rw [← Set.neg_singleton,Submodule.span_neg]
  unfold axialTurn
  simp only [this]

theorem axial_swap (φ : Density) (c k : Vel) (σ : Direction) :
    axialJump φ ((c,-k),σ) = axialJump φ ((c,k),σ) := by
  simp only [axialJump,turn_swap,jump_swap]

def opposite (σ : Direction) : Direction := dirMap (LinearIsometryEquiv.neg ℝ) σ

theorem jump_opposite (φ : Density) (p : Pair) (σ : Direction) : jump φ (p,opposite σ) = jump φ (p,σ) :=
  jump_reverse φ (p,σ)

theorem axial_opposite (φ : Density) (p : Pair) (σ : Direction) :
    axialJump φ (p,opposite σ) = axialJump φ (p,σ) := by
  have h : dirMap (axialTurn p.2) (opposite σ) = opposite (dirMap (axialTurn p.2) σ) := by
    apply Subtype.ext
    change axialTurn p.2 (-σ.val) = -(axialTurn p.2 σ.val)
    exact map_neg _ _
  simp only [axialJump,h,jump_opposite]

theorem half_opposite (k : Vel) (σ : Direction) : half k (opposite σ) = 1 - half k σ := by
  have h : angle k (opposite σ) = Real.pi - angle k σ := impact_reverse (((0:Vel),k),σ)
  rw [half,h,Real.cos_pi_sub,half]
  ring

theorem half_swap (k : Vel) (σ : Direction) : half (-k) σ = 1 - half k σ := by
  have h : angle (-k) σ = Real.pi - angle k σ := by
    unfold angle
    rw [inner_neg_left,norm_neg,neg_div,Real.arccos_neg]
  rw [half,h,Real.cos_pi_sub,half]
  ring

/-- Each collision can be written with the faster particle first and an angle up to a right angle. -/
theorem standard_form (hk : k ≠ 0) (c : Vel) (σ : Direction) : ∃ l τ, l ≠ 0 ∧ ‖l‖ = ‖k‖ ∧
    ‖c + (1/2:ℝ) • l‖ = fast (c,k) ∧ ‖c - (1/2:ℝ) • l‖ = slow (c,k) ∧ half l τ = mini k σ ∧
    half l τ ≤ 1/2 ∧ ∀ φ, jump φ ((c,l),τ) = jump φ ((c,k),σ) ∧
      axialJump φ ((c,l),τ) = axialJump φ ((c,k),σ) := by
  have key : ∀ l : Vel, l ≠ 0 → ‖l‖ = ‖k‖ → ‖c + (1/2:ℝ) • l‖ = fast (c,k) →
      ‖c - (1/2:ℝ) • l‖ = slow (c,k) → mini l σ = mini k σ → (∀ φ, jump φ ((c,l),σ) = jump φ ((c,k),σ) ∧
      axialJump φ ((c,l),σ) = axialJump φ ((c,k),σ)) → ∃ l τ, l ≠ 0 ∧ ‖l‖ = ‖k‖ ∧
    ‖c + (1/2:ℝ) • l‖ = fast (c,k) ∧ ‖c - (1/2:ℝ) • l‖ = slow (c,k) ∧ half l τ = mini k σ ∧
    half l τ ≤ 1/2 ∧ ∀ φ, jump φ ((c,l),τ) = jump φ ((c,k),σ) ∧
      axialJump φ ((c,l),τ) = axialJump φ ((c,k),σ) := by
    intro l h₁ h₂ h₃ h₄ h₅ h₆
    rcases le_total (half l σ) (1/2) with h|h
    · refine ⟨l,σ,h₁,h₂,h₃,h₄,?_,h,h₆⟩
      rw [← h₅,mini,min_eq_left (by linarith)]
    · refine ⟨l,opposite σ,h₁,h₂,h₃,h₄,?_,by rw [half_opposite]; linarith,fun φ => ?_⟩
      · rw [← h₅,mini,half_opposite,min_eq_right (by linarith)]
      · rw [jump_opposite,axial_opposite]
        exact h₆ φ
  rcases le_total ‖c - (1/2:ℝ) • k‖ ‖c + (1/2:ℝ) • k‖ with h|h
  · exact key k hk rfl (max_eq_left h).symm (min_eq_right h).symm rfl fun φ => ⟨rfl,rfl⟩
  · refine key (-k) (neg_ne_zero.mpr hk) (norm_neg k) ?_ ?_ ?_ fun φ => ⟨jump_swap φ c k σ,axial_swap φ c k σ⟩
    · rw [fast,max_eq_right h,smul_neg,← sub_eq_add_neg]
    · rw [slow,min_eq_left h,smul_neg,sub_neg_eq_add]
    · rw [mini,mini,half_swap,sub_sub_cancel,min_comm]

/-- The energy below the level R, as a test function. -/
def below (R : ℝ) : Density := dilate R lowEnergy

variable {R : ℝ}

theorem below_mild (hR : 1 ≤ R) : Mild (below R) (50*R) := low_mild.dilate hR

theorem jump_dilate (hR : 0 < R) (φ : Density) (c k : Vel) (σ : Direction) :
    jump (dilate R φ) ((c,k),σ) = R^2 * jump φ ((R⁻¹ • c,R⁻¹ • k),σ) := by
  have e (x y : Vel) : pairTest (dilate R φ) x y = R^2 * pairTest φ (R⁻¹ • x) (R⁻¹ • y) := by
    simp only [pairTest,dilate,smul_add,smul_sub,smul_comm R⁻¹ (1/2:ℝ)]
    ring
  have h : ‖R⁻¹ • k‖ • σ.val = R⁻¹ • (‖k‖ • σ.val) := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),smul_smul]
  simp only [jump,e,h]
  ring

theorem turn_dilate (hR : 0 < R) (k : Vel) : axialTurn (R⁻¹ • k) = axialTurn k := by
  have : Submodule.span ℝ ({R⁻¹ • k} : Set Vel) = Submodule.span ℝ {k} :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hR.ne')) k
  unfold axialTurn
  simp only [this]

theorem axial_dilate (hR : 0 < R) (φ : Density) (c k : Vel) (σ : Direction) :
    axialJump (dilate R φ) ((c,k),σ) = R^2 * axialJump φ ((R⁻¹ • c,R⁻¹ • k),σ) := by
  simp only [axialJump,turn_dilate hR,jump_dilate hR]
  ring

theorem half_dilate (hR : 0 < R) (k : Vel) (σ : Direction) : half (R⁻¹ • k) σ = half k σ := by
  have : angle (R⁻¹ • k) σ = angle k σ := by
    unfold angle
    rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      mul_div_mul_left _ _ (inv_ne_zero hR.ne')]
  rw [half,half,this]

theorem speeds_dilate (hR : 0 < R) (c k : Vel) : fast (R⁻¹ • c,R⁻¹ • k) = fast (c,k)/R ∧
    slow (R⁻¹ • c,R⁻¹ • k) = slow (c,k)/R := by
  have e₁ : R⁻¹ • c + (1/2:ℝ) • (R⁻¹ • k) = R⁻¹ • (c + (1/2:ℝ) • k) := by module
  have e₂ : R⁻¹ • c - (1/2:ℝ) • (R⁻¹ • k) = R⁻¹ • (c - (1/2:ℝ) • k) := by module
  have hi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  simp only [fast,slow,e₁,e₂,norm_smul,Real.norm_of_nonneg hi]
  rw [← mul_max_of_nonneg _ _ hi,← mul_min_of_nonneg _ _ hi]
  exact ⟨(div_eq_inv_mul _ _).symm,(div_eq_inv_mul _ _).symm⟩

/-- The scaled energy of the faster particle. -/
def ratio (R : ℝ) (p : Pair) : ℝ := (fast p/R)^2

theorem ratio_nn (R : ℝ) (p : Pair) : 0 ≤ ratio R p := sq_nonneg _

/-- All bounds for one collision at the level R. -/
theorem level_bounds (hR : 1 ≤ R) (hk : k ≠ 0) (c : Vel) (σ : Direction) :
    (slow (c,k) ≤ 1/2^14 * fast (c,k) → slow (c,k) ≤ 1/2^14 * R →
      mini k σ * (R^2 * sat (ratio R (c,k))^4)/128 ≤ axialJump (below R) ((c,k),σ)) ∧
    -axialJump (below R) ((c,k),σ) ≤
      2^17 * (mini k σ * (fast (c,k)^2 * sat (ratio R (c,k))^3)) ∧
    (‖k‖ ≤ fast (c,k)/2 ∨ fast (c,k) ≤ R →
      jump (below R) ((c,k),σ)^2 ≤ (24*(12*16^6)*bend (ratio R (c,k)))^2 * (‖k‖^4 * mini k σ) ∧
      |axialJump (below R) ((c,k),σ)| ≤ 44*(12*16^6)*bend (ratio R (c,k)) * (mini k σ * ‖k‖^2)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hk' : R⁻¹ • k ≠ 0 := smul_ne_zero (inv_ne_zero hR0.ne') hk
  obtain ⟨l,τ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := standard_form hk' (R⁻¹ • c) σ
  obtain ⟨s₁,s₂⟩ := speeds_dilate hR0 c k
  have hm : mini (R⁻¹ • k) σ = mini k σ := by simp only [mini,half_dilate hR0]
  rw [hm] at h₅
  rw [s₁] at h₃
  rw [s₂] at h₄
  have hnl : ‖l‖ = ‖k‖/R := by
    rw [h₂,norm_smul,norm_inv,Real.norm_of_nonneg hR0.le,div_eq_inv_mul]
  have hord : ‖R⁻¹ • c - (1/2:ℝ) • l‖ ≤ ‖R⁻¹ • c + (1/2:ℝ) • l‖ := by
    rw [h₃,h₄]
    exact div_le_div_of_nonneg_right min_le_max hR0.le
  have eJ : jump (below R) ((c,k),σ) = -(R^2 * jump energyTest ((R⁻¹ • c,l),τ)) := by
    rw [below,jump_dilate hR0,low_jump,← (h₇ energyTest).1]
    ring
  have eA : axialJump (below R) ((c,k),σ) = -(R^2 * axialJump energyTest ((R⁻¹ • c,l),τ)) := by
    have e : ∀ z, axialJump lowEnergy z = -axialJump energyTest z := fun z => by
      simp only [axialJump,low_jump]
      ring
    rw [below,axial_dilate hR0,e,← (h₇ energyTest).2]
    ring
  have hE : ‖R⁻¹ • c + (1/2:ℝ) • l‖^2 = ratio R (c,k) := by rw [h₃,ratio]
  have hE0 := ratio_nn R (c,k)
  have hS := sat_nn hE0
  have hR2 : 0 < R^2 := by positivity
  have hmn := mini_nn k σ
  have hm1 : mini k σ ≤ 1 := by rw [← h₅]; linarith
  refine ⟨fun a₁ a₂ => ?_,?_,fun hn => ?_⟩
  · have := slow_collision (c := R⁻¹ • c) h₁ h₆ (by
      rw [h₃,h₄]
      calc slow (c,k)/R ≤ (1/2^14 * fast (c,k))/R := by gcongr
        _ = _ := by ring) (by
      rw [h₄,div_le_iff₀ hR0]
      exact a₂)
    rw [hE,h₅] at this
    rw [eA]
    have k₁ := sat_scale hE0 hmn hm1
    have k₂ := mul_le_mul_of_nonneg_left k₁ (pow_nonneg hS 3)
    have k₃ := mul_le_mul_of_nonneg_left this hR2.le
    have k₄ := mul_le_mul_of_nonneg_left k₂ hR2.le
    calc mini k σ * (R^2 * sat (ratio R (c,k))^4)/128 =
          R^2 * (sat (ratio R (c,k))^3 * (mini k σ * sat (ratio R (c,k))))/128 := by ring
      _ ≤ R^2 * (sat (ratio R (c,k))^3 * sat (mini k σ * ratio R (c,k)))/128 := by linarith
      _ ≤ _ := by linarith
  · have := upper_collision (σ := τ) h₁ hord
    rw [hE,h₅] at this
    rw [eA,neg_neg]
    refine (mul_le_mul_of_nonneg_left this hR2.le).trans (le_of_eq ?_)
    have : R^2 * ratio R (c,k) = fast (c,k)^2 := by unfold ratio; field_simp
    rw [← this]
    ring
  · have hn' : ‖l‖ ≤ ‖R⁻¹ • c + (1/2:ℝ) • l‖/2 ∨ ‖R⁻¹ • c + (1/2:ℝ) • l‖^2 ≤ 1 := by
      rcases hn with hn|hn
      · left
        rw [hnl,h₃]
        calc ‖k‖/R ≤ (fast (c,k)/2)/R := by gcongr
          _ = _ := by ring
      · right
        rw [h₃]
        exact pow_le_one₀ (div_nonneg (fast_nn _) hR0.le) ((div_le_one hR0).mpr hn)
    obtain ⟨b₁,b₂⟩ := near_collision (σ := τ) h₁ hord hn'
    rw [hE] at b₁ b₂
    have hB := bend_nn hE0
    have hs := (step_speed h₁ τ).1
    rw [h₅,hnl] at hs
    constructor
    · have k₁ := pow_le_pow_left₀ (abs_nonneg _) b₁ 2
      rw [sq_abs,hnl] at k₁
      rw [eJ]
      have k₂ := mul_le_mul_of_nonneg_left k₁ (sq_nonneg (R^2))
      calc (-(R^2 * jump energyTest ((R⁻¹ • c,l),τ)))^2 =
            (R^2)^2 * jump energyTest ((R⁻¹ • c,l),τ)^2 := by ring
        _ ≤ _ := k₂
        _ = (24*(12*16^6)*bend (ratio R (c,k)))^2 * ((R^2)^2 * ((‖k‖/R)^2 * (‖step l τ‖/2)^2)) := by ring
        _ = _ := by
          rw [hs]
          congr 1
          field_simp
    · rw [eA,abs_neg,abs_mul,abs_of_pos hR2]
      refine (mul_le_mul_of_nonneg_left b₂ hR2.le).trans (le_of_eq ?_)
      rw [h₅,hnl]
      field_simp

end Tail

end Kinetic
end
