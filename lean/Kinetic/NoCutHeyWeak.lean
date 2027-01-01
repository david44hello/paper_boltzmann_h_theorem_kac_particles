module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutHeyInput
public import Kinetic.NoCutCore
public import Kinetic.KacCasesB

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {γ L : ℝ} {b q : ℝ → ℝ} {u φ : Density} {J : Collision → ℝ} {B : ℝ}

theorem hey_weight (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : Vel) : ‖k‖ ^ (1+γ) ≤ 1 + ‖k‖^2 := by
  have hk := norm_nonneg k
  rcases le_total ‖k‖ 1 with h | h
  · exact (Real.rpow_le_one hk h (by linarith)).trans (by nlinarith [sq_nonneg ‖k‖])
  · refine (Real.rpow_le_rpow_of_exponent_le h (show 1+γ ≤ 2 by linarith)).trans ?_
    norm_num

theorem hey_soft (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ha : Admissible u) :
    Integrable (fun p : Pair => ‖p.2‖ ^ (1+γ) * binaryDensity u p) := by
  refine ((binary_integrable ha.2.2.1).add (binary_moment ha).1).mono'
    (((measurable_snd.norm.pow_const _).mul (binary_measurable ha.1))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul,Real.norm_of_nonneg (binary_nn ha p),Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_right (hey_weight h0 h1 p.2) (binary_nn ha p)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  ring

/-- A collision integral converges absolutely if the test changes at most like the displacement. -/
theorem hey_direct (hq : Mildly q) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ha : Admissible u) (hJ : Measurable J) (hB0 : 0 ≤ B)
    (hB : ∀ z, |J z| ≤ B * (impact z * ‖z.1.2‖)) :
    Integrable (fun z => ‖z.1.2‖ ^ γ * q (impact z) * J z * incoming u z) collisionLaw ∧
    (∫ z, ‖z.1.2‖ ^ γ * q (impact z) * J z * incoming u z ∂collisionLaw) =
      ∫ p : Pair, (∫ σ, ‖p.2‖ ^ γ * q (angle p.2 σ) * J (p,σ) ∂sphereLaw) * binaryDensity u p := by
  let Φ (z : Collision) : ℝ := J z / (impact z * ‖z.1.2‖)
  have hd : Measurable (fun z : Collision => impact z * ‖z.1.2‖) := impact_meas.mul (by fun_prop)
  have hΦ : Measurable Φ := hJ.div hd
  have hb (z) : |Φ z| ≤ B := by
    have h0 : 0 ≤ impact z * ‖z.1.2‖ := mul_nonneg (impact_nn z) (norm_nonneg _)
    simp only [Φ]
    rw [abs_div,abs_of_nonneg h0]
    exact div_le_of_le_mul₀ h0 hB0 (hB z)
  have hpt (z : Collision) (x : ℝ) : (q (impact z) * |impact z|) * Φ z * (‖z.1.2‖ ^ (1+γ) * x) =
      ‖z.1.2‖ ^ γ * q (impact z) * J z * x := by
    by_cases h : impact z * ‖z.1.2‖ = 0
    · have hJ0 : J z = 0 := by
        have := hB z
        rw [h,mul_zero] at this
        exact abs_nonpos_iff.mp this
      simp only [Φ,hJ0,zero_div,mul_zero,zero_mul]
    · have hk : 0 < ‖z.1.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (right_ne_zero_of_mul h))
      have hi := left_ne_zero_of_mul h
      simp only [Φ]
      rw [abs_of_nonneg (impact_nn z),Real.rpow_add hk,Real.rpow_one]
      field_simp
  have h := rate_int hq.rate hΦ hb ((measurable_snd.norm.pow_const _).mul (binary_measurable ha.1)) (hey_soft h0 h1 ha)
  have e₁ (z : Collision) : (q (impact z) * |impact z|) * Φ z * (‖z.1.2‖ ^ (1+γ) * binaryDensity u z.1) =
      ‖z.1.2‖ ^ γ * q (impact z) * J z * incoming u z := hpt z _
  have e₂ (p : Pair) : (∫ σ, (q (angle p.2 σ) * |angle p.2 σ|) * Φ (p,σ) ∂sphereLaw) * (‖p.2‖ ^ (1+γ) * binaryDensity u p) =
      (∫ σ, ‖p.2‖ ^ γ * q (angle p.2 σ) * J (p,σ) ∂sphereLaw) * binaryDensity u p := by
    rw [← integral_mul_const,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun σ => hpt (p,σ) _)
  refine ⟨h.1.congr (ae_of_all _ e₁),?_⟩
  exact (integral_congr_ae (ae_of_all _ fun z => (e₁ z).symm)).trans (h.2.trans (integral_congr_ae (ae_of_all _ e₂)))

/-- The change of a Lipschitz function in a collision. -/
theorem hey_jump (hL : ∀ v w, |φ v - φ w| ≤ L * ‖v-w‖) (hL0 : 0 ≤ L) (z : Collision) :
    |jump φ z| ≤ 2*L * (impact z * ‖z.1.2‖) := by
  rw [← step_flip φ z]
  have h₁ := step_bound hL hL0 z
  have h₂ := step_bound hL hL0 (flip z)
  rw [flip_impact,show ‖(flip z).1.2‖ = ‖z.1.2‖ from norm_neg _] at h₂
  exact (abs_add_le _ _).trans (by linarith)

theorem hey_jump_meas (h : Measurable φ) : Measurable (jump φ) := by
  unfold jump pairTest
  exact ((h.comp (by fun_prop)).add (h.comp (by fun_prop))).sub ((h.comp (by fun_prop)).add (h.comp (by fun_prop)))

/-- The gain minus the loss of a test function per unit of time, without the exchange. -/
def push (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) : ℝ :=
  ∫ z, ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * jump φ z * incoming u z ∂collisionLaw

/-- The exchange back. -/
theorem hey_exchange (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hq : Mildly fun θ => max 0 (b θ)) (ha : Admissible u) (hm : Measurable φ)
    (hL : ∀ v w, |φ v - φ w| ≤ L * ‖v-w‖) (hL0 : 0 ≤ L) : pairingB γ b φ u = push γ b φ u / 2 := by
  let A (z : Collision) := ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * jump φ z * incoming u z
  have hA := hey_direct hq h0 h1 ha (hey_jump_meas hm) (by positivity) (hey_jump hL hL0)
  have hrev (z : Collision) : A (reverseCollision z) = -(‖z.1.2‖ ^ γ * max 0 (b (impact z)) * jump φ z * outgoing u z) := by
    simp only [A,reverse_angle,reverse_jump]
    have h₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have h₂ : incoming u (reverseCollision z) = outgoing u z := rfl
    rw [h₁,h₂]
    ring
  have hmi := reverse_preserving.integrable_comp_of_integrable hA.1
  have hre : (∫ z, A (reverseCollision z) ∂collisionLaw) = ∫ z, A z ∂collisionLaw := by
    have := integral_map reverse_preserving.measurable.aemeasurable (f := A)
      (by rw [reverse_preserving.map_eq]; exact hA.1.aestronglyMeasurable)
    rw [reverse_preserving.map_eq] at this
    exact this.symm
  have e (z) : fluxDensity γ b φ u z = A z + A (reverseCollision z) := by
    rw [hrev]
    simp only [fluxDensity,A,rateAt,power]
    change ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * _ * _ = _
    ring
  unfold pairingB
  simp_rw [e]
  have hi₁ : Integrable A collisionLaw := hA.1
  have hi₂ : Integrable (fun z => A (reverseCollision z)) collisionLaw := hmi
  rw [integral_add hi₁ hi₂,hre]
  change _ = (∫ z, A z ∂collisionLaw) / 2
  ring

/-- A bound for the push that only needs the energy. -/
theorem hey_bound (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hq : Mildly q) (ha : Admissible u) {M : ℝ} (hM : mass u + energy u ≤ M) (hB0 : 0 ≤ B) :
    (∫ z, ‖z.1.2‖ ^ γ * q (impact z) * (B * (impact z * ‖z.1.2‖)) * incoming u z ∂collisionLaw) ≤
      B * rateMass (fun θ => q θ * |θ|) * (M^2 + 5*M^2) := by
  have hJm : Measurable (fun z : Collision => B * (impact z * ‖z.1.2‖)) := measurable_const.mul (impact_meas.mul (by fun_prop))
  have hJ0 (z : Collision) : 0 ≤ B * (impact z * ‖z.1.2‖) := mul_nonneg hB0 (mul_nonneg (impact_nn z) (norm_nonneg _))
  rw [(hey_direct hq h0 h1 ha hJm hB0 fun z => (abs_of_nonneg (hJ0 z)).le).2]
  have hR0 : 0 ≤ rateMass (fun θ => q θ * |θ|) := ENNReal.toReal_nonneg
  have hpt : ∀ᵐ p : Pair, (∫ σ, ‖p.2‖ ^ γ * q (angle p.2 σ) * (B * (impact (p,σ) * ‖p.2‖)) ∂sphereLaw) * binaryDensity u p ≤
      B * rateMass (fun θ => q θ * |θ|) * (binaryDensity u p + ‖p.2‖^2 * binaryDensity u p) := by
    filter_upwards [pair_norm_pos] with p hp
    have hk : p.2 ≠ 0 := norm_pos_iff.mp hp
    have e : (∫ σ, ‖p.2‖ ^ γ * q (angle p.2 σ) * (B * (impact (p,σ) * ‖p.2‖)) ∂sphereLaw) =
        ‖p.2‖ ^ (1+γ) * (B * rateMass (fun θ => q θ * |θ|)) := by
      rw [← rate_total hq.rate hk,← integral_const_mul,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      have e₁ : |angle p.2 σ| = angle p.2 σ := abs_of_nonneg (Real.arccos_nonneg _)
      simp only [impact,e₁]
      rw [Real.rpow_add hp,Real.rpow_one]
      ring
    rw [e]
    have h₁ := mul_le_mul_of_nonneg_right (hey_weight h0 h1 p.2) (binary_nn ha p)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hB0 hR0)
    calc _ = B * rateMass (fun θ => q θ * |θ|) * (‖p.2‖ ^ (1+γ) * binaryDensity u p) := by ring
      _ ≤ _ := h₂
      _ = _ := by ring
  have i₁ := binary_integrable ha.2.2.1
  have i₂ := (binary_moment ha).1
  have ht' := tame_trivial ha hM
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (integral_nonneg fun σ => mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hq.nn _)) (hJ0 (p,σ))) (binary_nn ha p))
    ((i₁.add i₂).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0 hR0)
  have e : (∫ p : Pair, (binaryDensity u + fun p => ‖p.2‖^2 * binaryDensity u p) p) =
      (∫ p, binaryDensity u p) + ∫ p : Pair, ‖p.2‖^2 * binaryDensity u p := integral_add i₁ i₂
  change (∫ p : Pair, (binaryDensity u + fun p => ‖p.2‖^2 * binaryDensity u p) p) ≤ _
  rw [e]
  exact add_le_add (mass_square ht') (moment_le ht')

end Kinetic.NoCut
end
