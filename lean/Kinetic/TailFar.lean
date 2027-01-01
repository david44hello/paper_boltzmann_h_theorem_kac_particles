module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPowers

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

open Weak

variable {γ K A R L g M : ℝ} {u : Density}

theorem pair_speeds (v w : Vel) :
    (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v ∧ (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by
  constructor <;> module

theorem fast_velocities (v w : Vel) : fast ((1/2:ℝ) • (v+w),v-w) = max ‖v‖ ‖w‖ ∧
    slow ((1/2:ℝ) • (v+w),v-w) = min ‖v‖ ‖w‖ := by
  obtain ⟨h₁,h₂⟩ := pair_speeds v w
  simp only [fast,slow,h₁,h₂,and_self]

/-- The bounds for the mean change of the test function in all collisions of one pair. -/
structure Loss (R L g : ℝ) (l : Pair → ℝ) : Prop where
  all : ∀ c k : Vel, k ≠ 0 → l (c,k) ≤ L*(fast (c,k)^2 * sat (ratio R (c,k))^3)
  slow : ∀ c k : Vel, k ≠ 0 → slow (c,k) ≤ 1/2^14*fast (c,k) → slow (c,k) ≤ 1/2^14*R →
    l (c,k) ≤ -g*(R^2 * sat (ratio R (c,k))^4)
  near : ∀ c k : Vel, k ≠ 0 → ‖k‖ ≤ fast (c,k)/2 → l (c,k) ≤ L*(bend (ratio R (c,k)) * ‖k‖^2)

/-- A cut that separates small and large relative velocities. -/
structure Split (K : ℝ) (ζ : Pair → ℝ) : Prop where
  nn : ∀ p, 0 ≤ ζ p
  one : ∀ p, ζ p ≤ 1
  small : ∀ p : Pair, ‖p.2‖ ≤ K → ζ p = 0
  large : ∀ p : Pair, 2*K ≤ ‖p.2‖ → ζ p = 1

theorem late_norm (γ A R : ℝ) (v : Vel) :
    late γ A R v = if A ≤ ‖v‖ then ‖v‖ ^ γ * flat R ‖v‖ else 0 := rfl

/-- The bound for one pair of velocities, with the faster one first. -/
theorem far_pointwise (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (hL : 0 ≤ L)
    (hgn : 0 ≤ g) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 2^14*ρ ≤ A) {v w : Vel} (hwv : ‖w‖ ≤ ‖v‖) {ζ' l' : ℝ}
    (z₀ : 0 ≤ ζ') (z₁ : ζ' ≤ 1) (z₂ : ‖v-w‖ ≤ K → ζ' = 0) (z₃ : 2*K ≤ ‖v-w‖ → ζ' = 1)
    (a₁ : l' ≤ L*(‖v‖^2 * sat ((‖v‖/R)^2)^3))
    (a₂ : ‖w‖ ≤ 1/2^14*‖v‖ → ‖w‖ ≤ 1/2^14*R → l' ≤ -g*(R^2 * sat ((‖v‖/R)^2)^4))
    (a₃ : ‖v-w‖ ≤ ‖v‖/2 → l' ≤ L*(bend ((‖v‖/R)^2) * ‖v-w‖^2)) : ζ' * (‖v-w‖ ^ γ * l') ≤
      ((1+‖w‖^2) * (slack L K A * late γ A R v + rest γ L A R * (1+‖v‖^2)) -
        g/16 * (late γ A R v * (if ‖w‖ ≤ ρ then 1 else 0))) +
      ((1+‖v‖^2) * (slack L K A * late γ A R w + rest γ L A R * (1+‖w‖^2)) -
        g/16 * (late γ A R w * (if ‖v‖ ≤ ρ then 1 else 0))) := by
  have hA0 : 0 < A := by linarith
  have b := far_scalar (x := ‖v‖) (y := ‖w‖) (r := ‖v-w‖) (ρ := ρ) hl hg hK hA hR hL hgn hρ0 hρ
    (norm_nonneg w) hwv (norm_sub_norm_le v w) (norm_sub_le v w) z₀ z₁ z₂ z₃ a₁ a₂ a₃
  rw [← late_norm] at b
  refine b.trans (le_add_of_nonneg_right ?_)
  have hno : late γ A R w * (if ‖v‖ ≤ ρ then 1 else 0) = 0 := by
    split_ifs with hv
    · have : ¬ A ≤ ‖w‖ := by
        norm_num at hρ
        linarith
      rw [late,if_neg this,zero_mul]
    · rw [mul_zero]
  rw [hno,mul_zero,sub_zero]
  have := late_nn γ A R w
  have := slack_nn (K := K) hL hA0
  have := rest_nn (γ := γ) (A := A) hL (by linarith : 0 < R)
  positivity

/-- The part of the weak equation at large relative velocities. -/
def farPart (γ : ℝ) (ζ l : Pair → ℝ) (p : Pair) : ℝ := ζ p * (‖p.2‖ ^ γ * l p)

/-- The part of the weak equation at large relative velocities removes energy. -/
theorem far_estimate (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (hL : 0 ≤ L)
    (hgn : 0 ≤ g) {m ρ : ℝ} (hm : 0 < m) (hρ0 : 0 < ρ) (hρ : 2^14*ρ ≤ A) (hr : 2*M ≤ m*ρ^2)
    (hu : Admissible u) (hmu : m ≤ mass u) (hM : mass u + energy u ≤ M) {l ζ : Pair → ℝ} (h : Loss R L g l)
    (hζ : Split K ζ) (hi : Integrable fun p : Pair => farPart γ ζ l p * binaryDensity u p) :
    (∫ p : Pair, farPart γ ζ l p * binaryDensity u p) ≤
      (2*M*slack L K A - g/16*m) * tailSize γ A R u + 2*M^2*rest γ L A R := by
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  refine pair_upper hg.le hA1 hu hM hm hmu hρ0 hr (slack_nn hL hA0) (rest_nn hL (by linarith))
    (by positivity) hi fun v w hvw => ?_
  have hk : v - w ≠ 0 := sub_ne_zero.mpr hvw
  obtain ⟨f₁,f₂⟩ := fast_velocities v w
  let q : Pair := ((1/2:ℝ) • (v+w),v-w)
  have a₁ : l q ≤ _ := h.all ((1/2:ℝ) • (v+w)) (v-w) hk
  have a₂ : _ → _ → l q ≤ _ := h.slow ((1/2:ℝ) • (v+w)) (v-w) hk
  have a₃ : _ → l q ≤ _ := h.near ((1/2:ℝ) • (v+w)) (v-w) hk
  have z₀ := hζ.nn q
  have z₁ := hζ.one q
  have z₂ : ‖v-w‖ ≤ K → ζ q = 0 := hζ.small q
  have z₃ : 2*K ≤ ‖v-w‖ → ζ q = 1 := hζ.large q
  change ζ q * (‖v-w‖ ^ γ * l q) ≤ _
  simp only [ratio] at a₁ a₂ a₃
  rw [f₁] at a₁ a₂ a₃
  rw [f₂] at a₂
  generalize ζ q = ζ' at *
  generalize l q = l' at *
  rcases le_total ‖w‖ ‖v‖ with hwv|hwv
  · rw [max_eq_left hwv] at a₁ a₂ a₃
    rw [min_eq_right hwv] at a₂
    exact far_pointwise hl hg hK hA hR hL hgn hρ0 hρ hwv z₀ z₁ z₂ z₃ a₁ a₂ a₃
  · rw [max_eq_right hwv] at a₁ a₂ a₃
    rw [min_eq_left hwv] at a₂
    rw [norm_sub_rev v w] at z₂ z₃ a₃ ⊢
    rw [add_comm]
    exact far_pointwise hl hg hK hA hR hL hgn hρ0 hρ hwv z₀ z₁ z₂ z₃ a₁ a₂ a₃

/-- The weight of the pairs of close velocities. -/
def closeWeight (γ K R : ℝ) (p : Pair) : ℝ :=
  if ‖p.2‖ ≤ 2*K then ‖p.2‖ ^ γ * ‖p.2‖^4 * bend (ratio R p) else 0

theorem ratio_meas (R : ℝ) : Measurable (ratio R) := by unfold ratio fast; fun_prop

theorem bend_meas : Measurable bend := by unfold bend; fun_prop

theorem close_meas (γ K R : ℝ) : Measurable (closeWeight γ K R) := by
  have h₁ : Measurable (fun p : Pair => ‖p.2‖ ^ γ * ‖p.2‖^4) := by fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const)
    (h₁.mul (bend_meas.comp (ratio_meas R))) measurable_const

theorem close_nn (γ K R : ℝ) (p : Pair) : 0 ≤ closeWeight γ K R p := by
  unfold closeWeight
  split_ifs
  · exact mul_nonneg (by positivity) (bend_nn (ratio_nn R p))
  · exact le_rfl

theorem close_le (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (R : ℝ) (p : Pair) :
    closeWeight γ K R p ≤ (2*K)^4 := by
  unfold closeWeight
  split_ifs with hp
  · have hB : bend (ratio R p) ≤ 1 := (bend_le_self (ratio_nn R p)).trans (min_le_left _ _)
    have hB0 := bend_nn (ratio_nn R p)
    rcases (norm_nonneg p.2).eq_or_lt with hz|hz
    · rw [← hz]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
      positivity
    · have e : ‖p.2‖ ^ γ * ‖p.2‖^4 = ‖p.2‖ ^ (γ+(4:ℕ)) := by rw [Real.rpow_add hz,Real.rpow_natCast]
      have : ‖p.2‖ ^ γ * ‖p.2‖^4 ≤ (2*K)^4 := by
        rw [e]
        calc ‖p.2‖ ^ (γ+(4:ℕ)) ≤ (2*K) ^ (γ+(4:ℕ)) := Real.rpow_le_rpow hz.le hp (by push_cast; linarith)
          _ ≤ (2*K) ^ ((4:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = _ := Real.rpow_natCast _ _
      calc _ ≤ (2*K)^4 * 1 := mul_le_mul this hB hB0 (by positivity)
        _ = _ := mul_one _
  · positivity

theorem close_int (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (R : ℝ) (hu : Admissible u) :
    Integrable (fun p : Pair => closeWeight γ K R p * binaryDensity u p) :=
  (binary_integrable hu.2.2.1).bdd_mul (c := (2*K)^4) (close_meas γ K R).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (close_nn γ K R p)]
      exact close_le hl hg hK R p)

theorem close_pointwise (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (v w : Vel)
    (hwv : ‖w‖ ≤ ‖v‖) (hk : 0 < ‖v-w‖) :
    (if ‖v-w‖ ≤ 2*K then ‖v-w‖ ^ γ * ‖v-w‖^4 * bend ((‖v‖/R)^2) else 0) ≤
      (1+‖w‖^2) * (4*(2*K)^4 * late γ A R v + (2*K)^4*A^6/R^6 * (1+‖v‖^2)) +
      (1+‖v‖^2) * (4*(2*K)^4 * late γ A R w + (2*K)^4*A^6/R^6 * (1+‖w‖^2)) := by
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  have n₁ := late_nn γ A R v
  have n₂ := late_nn γ A R w
  have m₁ : 0 ≤ (1+‖w‖^2) * (4*(2*K)^4 * late γ A R v + (2*K)^4*A^6/R^6 * (1+‖v‖^2)) := by positivity
  have m₂ : 0 ≤ (1+‖v‖^2) * (4*(2*K)^4 * late γ A R w + (2*K)^4*A^6/R^6 * (1+‖w‖^2)) := by positivity
  split_ifs with hr
  · have b := near_scalar (x := ‖v‖) (y := ‖w‖) (r := ‖v-w‖) hl hg hK hA hR (norm_nonneg w) hwv
      (norm_sub_norm_le v w) hk hr
    rw [← late_norm] at b
    exact b.trans (le_add_of_nonneg_right m₂)
  · exact add_nonneg m₁ m₂

theorem close_velocities (γ K R : ℝ) (v w : Vel) : closeWeight γ K R ((1/2:ℝ) • (v+w),v-w) =
    if ‖v-w‖ ≤ 2*K then ‖v-w‖ ^ γ * ‖v-w‖^4 * bend ((max ‖v‖ ‖w‖/R)^2) else 0 := by
  simp only [closeWeight,ratio,(fast_velocities v w).1]

/-- The weight of the pairs of close velocities is controlled by the energy that is removed. -/
theorem near_estimate (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R)
    (hu : Admissible u) {m : ℝ} (hm : 0 < m) (hmu : m ≤ mass u) (hM : mass u + energy u ≤ M) :
    (∫ p : Pair, closeWeight γ K R p * binaryDensity u p) ≤
      2*M*(4*(2*K)^4) * tailSize γ A R u + 2*M^2*((2*K)^4*A^6/R^6) := by
  have hA1 : 1 ≤ A := by linarith
  have hR0 : 0 < R := by linarith
  have hM0 : 0 ≤ M := by linarith [mass_nn hu,energy_nn hu]
  have hrho : 2*M ≤ m*(Real.sqrt (2*M/m)+1)^2 := by
    have h₁ := Real.sq_sqrt (by positivity : 0 ≤ 2*M/m)
    have h₂ : 2*M/m ≤ (Real.sqrt (2*M/m)+1)^2 := by nlinarith [Real.sqrt_nonneg (2*M/m)]
    rw [div_le_iff₀ hm] at h₂
    linarith
  have := pair_upper (γ := γ) (A := A) (R := R) (δ := 4*(2*K)^4) (ε := (2*K)^4*A^6/R^6) (η := 0) hg.le hA1 hu hM hm
    hmu (by positivity) hrho (by positivity) (by positivity) le_rfl (close_int hl hg hK R hu) fun v w hvw => ?_
  · rwa [zero_mul,sub_zero] at this
  have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
  rw [close_velocities,zero_mul,zero_mul,sub_zero,sub_zero]
  rcases le_total ‖w‖ ‖v‖ with hwv|hwv
  · rw [max_eq_left hwv]
    exact close_pointwise hl hg hK hA hR v w hwv hk
  · rw [max_eq_right hwv]
    have := close_pointwise hl hg hK hA hR w v hwv (by rwa [norm_sub_rev])
    rw [norm_sub_rev w v,add_comm] at this
    exact this

end Tail

end Kinetic
end
