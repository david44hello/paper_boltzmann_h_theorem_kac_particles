module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailFar

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak

/-- The error that remains at the level R. -/
def fade (γ R : ℝ) : ℝ := 1/R^6 + R ^ ((3/2)*γ)/R^2

theorem fade_nn (γ : ℝ) {R : ℝ} (hR : 0 < R) : 0 ≤ fade γ R := by unfold fade; positivity

theorem root_split {N q P I : ℝ} (hq : 0 < q) (hP : 0 ≤ P) (hI : 0 ≤ I) :
    N*(Real.sqrt P * Real.sqrt I) ≤ N^2/q*P + q*I := by
  have s₁ := Real.sq_sqrt hP
  have s₂ := Real.sq_sqrt hI
  set a := Real.sqrt P
  set b := Real.sqrt I
  have e : N^2/q*P + q*I - N*(a*b) = ((N*a)^2 - q*b*(N*a) + (q*b)^2)/q := by
    rw [← s₁,← s₂]
    field_simp
    ring
  have h₃ : 0 ≤ ((N*a)^2 - q*b*(N*a) + (q*b)^2)/q := by
    refine div_nonneg ?_ hq.le
    nlinarith [sq_nonneg (N*a - q*b),sq_nonneg (N*a),sq_nonneg (q*b)]
  linarith

set_option maxHeartbeats 1000000 in
/-- The two parts together: the constants are chosen one after the other. -/
theorem combine (γ : ℝ) {L g m M N : ℝ} (hL : 0 ≤ L) (hg : 0 < g) (hm : 0 < m) (hM : 0 < M) (hN : 0 ≤ N) :
    ∃ K ρ A c C : ℝ, 1 ≤ K ∧ 0 < ρ ∧ 2*M ≤ m*ρ^2 ∧ 4*K ≤ A ∧ 2^14*ρ ≤ A ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ R, A ≤ R → ∀ X P I Y : ℝ, 0 ≤ P → 0 ≤ Y → 0 ≤ I →
        I ≤ 8*(2*M*(4*(2*K)^4) * Y + 2*M^2*((2*K)^4*A^6/R^6)) →
        X ≤ N*(Real.sqrt P * Real.sqrt I) + ((2*M*slack L K A - g/16*m) * Y + 2*M^2*rest γ L A R) →
        X ≤ -c*Y + C*(P + fade γ R) := by
  let K := Real.sqrt (1024*M*L/(g*m)) + 1
  have hK1 : 1 ≤ K := by
    have := Real.sqrt_nonneg (1024*M*L/(g*m))
    simp only [K]
    linarith
  have hK0 : 0 < K := by linarith
  let ρ := Real.sqrt (2*M/m) + 1
  have hρ0 : 0 < ρ := by positivity
  have hρ : 2*M ≤ m*ρ^2 := by
    have h₁ := Real.sq_sqrt (by positivity : 0 ≤ 2*M/m)
    have h₂ : 2*M/m ≤ ρ^2 := by
      simp only [ρ]
      nlinarith [Real.sqrt_nonneg (2*M/m)]
    rw [div_le_iff₀ hm] at h₂
    linarith
  let A := 4*K + 2^14*ρ + 2^34*64*2*M*L/(g*m)
  have a₁ : 0 ≤ 2^14*ρ := by positivity
  have a₂ : 0 ≤ 2^34*64*2*M*L/(g*m) := by positivity
  have hA1 : 4*K ≤ A := by
    simp only [A]
    linarith
  have hA2 : 2^14*ρ ≤ A := by
    simp only [A]
    linarith
  have hA3 : 2^34*64*2*M*L/(g*m) ≤ A := by
    simp only [A]
    linarith
  have hA0 : 0 < A := by linarith
  have hsl : 2*M*slack L K A ≤ g*m/32 := by
    have h₁ : 1024*M*L/(g*m) ≤ K^2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 1024*M*L/(g*m))
      simp only [K]
      nlinarith [Real.sqrt_nonneg (1024*M*L/(g*m))]
    have h₂ : 2*M*(8*L/K^2) ≤ g*m/64 := by
      rw [div_le_iff₀ (by positivity)] at h₁
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    have h₃ : 2*M*(2^34*L/A) ≤ g*m/64 := by
      rw [div_le_iff₀ (by positivity)] at hA3
      rw [← mul_div_assoc,div_le_iff₀ hA0]
      linarith
    unfold slack
    linarith
  let T := 8*(2*M*(4*(2*K)^4))
  have hT : 0 < T := by positivity
  let q := g*m/(64*T)
  have hq : 0 < q := by positivity
  let C₁ := N^2/q
  have hC₁ : 0 ≤ C₁ := by positivity
  let C₂ := q*(8*(2*M^2*((2*K)^4*A^6))) + 2*M^2*(L*A^8 + 2^32*L)
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨K,ρ,A,g*m/64,C₁+C₂,hK1,hρ0,hρ,hA1,hA2,by positivity,by positivity,?_⟩
  intro R hR X P I Y hP hY hI h₁ h₂
  have hR0 : 0 < R := hA0.trans_le hR
  have hf := fade_nn γ hR0
  have k₁ : N*(Real.sqrt P * Real.sqrt I) ≤ C₁*P + q*I := root_split hq hP hI
  have k₂ : q*I ≤ g*m/64*Y + q*(8*(2*M^2*((2*K)^4*A^6)))*(1/R^6) := by
    have := mul_le_mul_of_nonneg_left h₁ hq.le
    have e : q*T = g*m/64 := by simp only [q]; field_simp
    calc q*I ≤ q*(8*(2*M*(4*(2*K)^4) * Y + 2*M^2*((2*K)^4*A^6/R^6))) := this
      _ = q*T*Y + q*(8*(2*M^2*((2*K)^4*A^6)))*(1/R^6) := by simp only [T]; ring
      _ = _ := by rw [e]
  have k₃ : 2*M^2*rest γ L A R = 2*M^2*(L*A^8)*(1/R^6) + 2*M^2*(2^32*L)*(R ^ ((3/2)*γ)/R^2) := by
    unfold rest
    ring
  have k₄ : (2*M*slack L K A - g/16*m)*Y ≤ -(g*m/32)*Y := by
    refine mul_le_mul_of_nonneg_right ?_ hY
    linarith
  have f₀ : 0 ≤ R ^ ((3/2)*γ)/R^2 := by positivity
  have f₀' : 0 ≤ 1/R^6 := by positivity
  have f₁ : 1/R^6 ≤ fade γ R := le_add_of_nonneg_right f₀
  have f₂ : R ^ ((3/2)*γ)/R^2 ≤ fade γ R := le_add_of_nonneg_left f₀'
  have g₁ := mul_le_mul_of_nonneg_left f₁ (by positivity : 0 ≤ q*(8*(2*M^2*((2*K)^4*A^6))))
  have g₂ := mul_le_mul_of_nonneg_left f₁ (by positivity : 0 ≤ 2*M^2*(L*A^8))
  have g₃ := mul_le_mul_of_nonneg_left f₂ (by positivity : 0 ≤ 2*M^2*(2^32*L))
  have g₄ : 0 ≤ C₂*P := by positivity
  have g₅ : 0 ≤ C₁*fade γ R := by positivity
  have e : C₂*fade γ R = q*(8*(2*M^2*((2*K)^4*A^6)))*fade γ R + 2*M^2*(L*A^8)*fade γ R +
      2*M^2*(2^32*L)*fade γ R := by simp only [C₂]; ring
  linarith

private def bumpTail (K : ℝ) (hK : 0 < K) : ContDiffBump (0 : ℝ) :=
  ⟨K^2,4*K^2,by positivity,by nlinarith [sq_pos_of_pos hK]⟩

/-- A smooth radial cut between K and 2K. -/
theorem split_exists {K : ℝ} (hK : 1 ≤ K) : ∃ ζ : Pair → ℝ, Split K ζ ∧ ContDiff ℝ ∞ ζ ∧
    ∀ c k l : Vel, ‖l‖ = ‖k‖ → ζ (c,l) = ζ (c,k) := by
  have hK0 : 0 < K := by linarith
  let B := bumpTail K hK0
  have hs : ContDiff ℝ ∞ (fun p : Pair => ‖p.2‖^2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  refine ⟨fun p => 1 - B (‖p.2‖^2),⟨fun p => ?_,fun p => ?_,fun p hp => ?_,fun p hp => ?_⟩,
    contDiff_const.sub (B.contDiff.comp hs),fun c k l h => by simp only [h]⟩
  · have : B (‖p.2‖^2) ≤ 1 := B.le_one
    linarith
  · have : 0 ≤ B (‖p.2‖^2) := B.nonneg
    linarith
  · have : B (‖p.2‖^2) = 1 := by
      apply B.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff,Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [this,sub_self]
  · have : B (‖p.2‖^2) = 0 := by
      apply B.zero_of_le_dist
      rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (by positivity) hp 2
      change 4*K^2 ≤ _
      linarith
    rw [this,sub_zero]

/-- The total energy of a pair, which a collision does not change. -/
def pairEnergy (p : Pair) : ℝ := ‖p.1 + (1/2:ℝ) • p.2‖^2 + ‖p.1 - (1/2:ℝ) • p.2‖^2

theorem energy_nn' (p : Pair) : 0 ≤ pairEnergy p := by unfold pairEnergy; positivity

theorem energy_eq (p : Pair) : pairEnergy p = 2*‖p.1‖^2 + ‖p.2‖^2/2 := by
  rw [pairEnergy,norm_add_sq_real,norm_sub_sq_real,norm_half]
  ring

theorem energy_radial (c k l : Vel) (h : ‖l‖ = ‖k‖) : pairEnergy (c,l) = pairEnergy (c,k) := by
  simp only [energy_eq,h]

theorem energy_fast (p : Pair) : fast p^2 ≤ pairEnergy p ∧ pairEnergy p ≤ 2*fast p^2 := by
  unfold fast pairEnergy
  have a := norm_nonneg (p.1 + (1/2:ℝ) • p.2)
  have b := norm_nonneg (p.1 - (1/2:ℝ) • p.2)
  rcases le_total ‖p.1 + (1/2:ℝ) • p.2‖ ‖p.1 - (1/2:ℝ) • p.2‖ with h|h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ a h 2
    constructor <;> nlinarith
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ b h 2
    constructor <;> nlinarith

/-- The weight of the production at large energies. -/
def highPart (r : ℝ) (p : Pair) : ℝ := min 1 (pairEnergy p/r^2)

theorem high_nn (r : ℝ) (p : Pair) : 0 ≤ highPart r p :=
  le_min zero_le_one (div_nonneg (energy_nn' p) (sq_nonneg r))
theorem high_le (r : ℝ) (p : Pair) : highPart r p ≤ 1 := min_le_left _ _

theorem high_anti {r s : ℝ} (hr : 0 < r) (h : r ≤ s) (p : Pair) : highPart s p ≤ highPart r p := by
  refine min_le_min le_rfl ?_
  have := energy_nn' p
  gcongr

theorem high_meas (r : ℝ) : Measurable (highPart r) := by unfold highPart pairEnergy; fun_prop

/-- The weight of close pairs with the total energy, which does not change in a collision. -/
def closeTotal (γ K R : ℝ) (p : Pair) : ℝ :=
  if ‖p.2‖ ≤ 2*K then ‖p.2‖ ^ γ * ‖p.2‖^4 * bend (pairEnergy p/R^2) else 0

theorem bend_compare {R : ℝ} (hR : 0 < R) (p : Pair) : bend (ratio R p) ≤ 32 * bend (pairEnergy p/R^2) ∧
    bend (pairEnergy p/R^2) ≤ 8 * bend (ratio R p) ∧ bend (ratio R p) ≤ highPart R p := by
  obtain ⟨h₁,h₂⟩ := energy_fast p
  have hr := ratio_nn R p
  have e₁ : ratio R p ≤ pairEnergy p/R^2 := by
    unfold ratio
    rw [div_pow]
    gcongr
  have e₂ : pairEnergy p/R^2 ≤ 2*ratio R p := by
    unfold ratio
    rw [div_pow,← mul_div_assoc]
    gcongr
  refine ⟨bend_double hr e₁ e₂,?_,(bend_le_self hr).trans (min_le_min le_rfl e₁)⟩
  have h0 := hr.trans e₁
  unfold bend
  rw [← mul_div_assoc]
  have k₁ : (pairEnergy p/R^2)^3 ≤ (2*ratio R p)^3 := pow_le_pow_left₀ h0 e₂ 3
  have k₂ : (1+ratio R p)^5 ≤ (1+pairEnergy p/R^2)^5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  refine div_le_div₀ (by positivity) (k₁.trans (le_of_eq (by ring))) (by positivity) k₂

theorem total_meas (γ K R : ℝ) : Measurable (closeTotal γ K R) := by
  have h₁ : Measurable (fun p : Pair => ‖p.2‖ ^ γ * ‖p.2‖^4) := by fun_prop
  have h₂ : Measurable (fun p => pairEnergy p/R^2) := by unfold pairEnergy; fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const)
    (h₁.mul (bend_meas.comp h₂)) measurable_const

theorem total_nn (γ K R : ℝ) (p : Pair) : 0 ≤ closeTotal γ K R p := by
  unfold closeTotal
  split_ifs
  · exact mul_nonneg (by positivity) (bend_nn (div_nonneg (energy_nn' p) (sq_nonneg R)))
  · exact le_rfl

theorem total_radial (γ K R : ℝ) (c k l : Vel) (h : ‖l‖ = ‖k‖) :
    closeTotal γ K R (c,l) = closeTotal γ K R (c,k) := by
  simp only [closeTotal,h,energy_radial c k l h]

theorem total_le {R : ℝ} (hR : 0 < R) (γ K : ℝ) (p : Pair) : closeTotal γ K R p ≤ 8 * closeWeight γ K R p := by
  unfold closeTotal closeWeight
  split_ifs
  · have := mul_le_mul_of_nonneg_left (bend_compare hR p).2.1 (by positivity : 0 ≤ ‖p.2‖ ^ γ * ‖p.2‖^4)
    linarith
  · simp

theorem total_int {γ K R : ℝ} {u : Density} (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hR : 0 < R)
    (hu : Admissible u) : Integrable (fun p : Pair => closeTotal γ K R p * binaryDensity u p) ∧
    (∫ p : Pair, closeTotal γ K R p * binaryDensity u p) ≤
      8 * ∫ p : Pair, closeWeight γ K R p * binaryDensity u p := by
  have h₁ := (close_int hl hg hK R hu).const_mul 8
  have hle (p : Pair) : closeTotal γ K R p * binaryDensity u p ≤ 8 * (closeWeight γ K R p * binaryDensity u p) := by
    have := mul_le_mul_of_nonneg_right (total_le hR γ K p) (binary_nn hu p)
    linarith
  have h₂ : Integrable (fun p : Pair => closeTotal γ K R p * binaryDensity u p) :=
    h₁.mono' ((total_meas γ K R).mul (binary_measurable hu.1)).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (total_nn γ K R p) (binary_nn hu p))]
      exact hle p)
  refine ⟨h₂,?_⟩
  rw [← integral_const_mul]
  exact integral_mono h₂ h₁ hle

end Tail

end Kinetic
end
