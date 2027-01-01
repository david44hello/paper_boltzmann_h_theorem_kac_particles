module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.UniqueRate
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Link
open Unique Weak Graze Tail

variable {γ B : ℝ} {b : ℝ → ℝ} {u φ : Density}

/-- The power of the relative velocity in terms of the two velocities. -/
theorem relative_power (h0 : 0 ≤ γ) (v w : Vel) : ‖v-w‖ ^ (2+γ) ≤ 2 ^ (2+γ) * (‖v‖ ^ (2+γ) + ‖w‖ ^ (2+γ)) := by
  have hq : 0 ≤ 2+γ := by linarith
  have h2 : (0:ℝ) ≤ 2 ^ (2+γ) := (Real.rpow_pos_of_pos two_pos _).le
  have hv : 0 ≤ ‖v‖ ^ (2+γ) := Real.rpow_nonneg (norm_nonneg _) _
  have hw : 0 ≤ ‖w‖ ^ (2+γ) := Real.rpow_nonneg (norm_nonneg _) _
  have hn := norm_sub_le v w
  rcases le_total ‖v‖ ‖w‖ with h | h
  · refine (Real.rpow_le_rpow (norm_nonneg _) (show ‖v-w‖ ≤ 2*‖w‖ by linarith) hq).trans ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by linarith) h2
  · refine (Real.rpow_le_rpow (norm_nonneg _) (show ‖v-w‖ ≤ 2*‖v‖ by linarith) hq).trans ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by linarith) h2

/-- The moment of the relative velocity of two independent particles. -/
theorem pair_power (h0 : 0 ≤ γ) (ha : Admissible u) (hm : Integrable fun v => ‖v‖ ^ (2+γ) * u v) :
    Integrable (fun p : Pair => ‖p.2‖ ^ (2+γ) * binaryDensity u p) ∧
    (∫ p : Pair, ‖p.2‖ ^ (2+γ) * binaryDensity u p) ≤ 2 ^ (3+γ) * (mass u * ∫ v, ‖v‖ ^ (2+γ) * u v) := by
  let m := ∫ v, ‖v‖ ^ (2+γ) * u v
  have i₁ : Integrable (fun x : Vel × Vel => (‖x.1‖ ^ (2+γ) * u x.1) * u x.2) := hm.mul_prod ha.2.2.1
  have i₂ : Integrable (fun x : Vel × Vel => u x.1 * (‖x.2‖ ^ (2+γ) * u x.2)) := ha.2.2.1.mul_prod hm
  have hdom := (i₁.add i₂).const_mul ((2:ℝ) ^ (2+γ))
  have hpt (x : Vel × Vel) : ‖x.1-x.2‖ ^ (2+γ) * (u x.1 * u x.2) ≤
      2 ^ (2+γ) * ((‖x.1‖ ^ (2+γ) * u x.1) * u x.2 + u x.1 * (‖x.2‖ ^ (2+γ) * u x.2)) := by
    have h₁ := mul_le_mul_of_nonneg_right (relative_power h0 x.1 x.2) (mul_nonneg (ha.2.1 x.1) (ha.2.1 x.2))
    refine h₁.trans (le_of_eq (by ring))
  have hnn (x : Vel × Vel) : 0 ≤ ‖x.1-x.2‖ ^ (2+γ) * (u x.1 * u x.2) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (ha.2.1 _) (ha.2.1 _))
  have hi : Integrable (fun x : Vel × Vel => ‖x.1-x.2‖ ^ (2+γ) * (u x.1 * u x.2)) := by
    refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((by fun_prop : Measurable fun x : Vel × Vel => ‖x.1-x.2‖ ^ (2+γ)).mul
        ((ha.1.comp measurable_fst).mul (ha.1.comp measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hnn x)]
      exact hpt x
  have hS (z : Pair) : (fun x : Vel × Vel => ‖x.1-x.2‖ ^ (2+γ) * (u x.1 * u x.2)) (velocityEquiv z) =
      ‖z.2‖ ^ (2+γ) * binaryDensity u z := by
    have e : (velocityEquiv z).1 - (velocityEquiv z).2 = z.2 := by
      change z.1 + (1/2:ℝ) • z.2 - (z.1 - (1/2:ℝ) • z.2) = z.2
      module
    simp only [e]
    rfl
  refine ⟨(coordinate_volume.integrable_comp_of_integrable hi).congr (ae_of_all _ hS),?_⟩
  have e₁ : (∫ p : Pair, ‖p.2‖ ^ (2+γ) * binaryDensity u p) = ∫ x : Vel × Vel, ‖x.1-x.2‖ ^ (2+γ) * (u x.1 * u x.2) := by
    rw [← integral_congr_ae (ae_of_all _ hS)]
    exact coordinate_volume.integral_comp' fun x : Vel × Vel => ‖x.1-x.2‖ ^ (2+γ) * (u x.1 * u x.2)
  rw [e₁]
  refine (integral_mono hi hdom hpt).trans (le_of_eq ?_)
  have e₂ : (∫ x : Vel × Vel, (‖x.1‖ ^ (2+γ) * u x.1) * u x.2) = m * mass u :=
    integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) (fun v => ‖v‖ ^ (2+γ) * u v) u
  have e₃ : (∫ x : Vel × Vel, u x.1 * (‖x.2‖ ^ (2+γ) * u x.2)) = mass u * m :=
    integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) u (fun v => ‖v‖ ^ (2+γ) * u v)
  rw [integral_const_mul]
  have e₄ := integral_add i₁ i₂
  have e₅ : (2:ℝ) ^ (3+γ) = 2 * 2 ^ (2+γ) := by
    rw [show 3+γ = 1+(2+γ) by ring,Real.rpow_add two_pos,Real.rpow_one]
  rw [e₅]
  refine (congrArg (fun y => (2:ℝ) ^ (2+γ) * y) (e₄.trans (congrArg₂ (· + ·) e₂ e₃))).trans ?_
  simp only [m]
  ring

theorem moment_two (h : Steep γ b) : angularMoment b 2 < ⊤ := by
  obtain ⟨κ,h0,h2,hκ⟩ := h.weak
  have hπ := Real.pi_pos
  have hc : ENNReal.ofReal (Real.pi ^ (2-κ)) < ⊤ := ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hc hκ)
  unfold angularMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hπ.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb0 := h.ang.2.1 θ hθ
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have h₁ : θ ^ (2:ℝ) ≤ Real.pi ^ (2-κ) * θ ^ κ := by
    have e : θ ^ (2:ℝ) = θ ^ (2-κ) * θ ^ κ := by rw [← Real.rpow_add hθ.1]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ.1.le hθ.2.le (by linarith)) (Real.rpow_nonneg hθ.1.le _)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hb0) hs
  have e₁ : Real.pi ^ (2-κ) * (b θ * θ ^ κ * Real.sin θ / 2) = b θ * (Real.pi ^ (2-κ) * θ ^ κ) * Real.sin θ / 2 := by ring
  rw [e₁]
  linarith

/-- The angular weight of the second order. -/
theorem second_rate (h : Steep γ b) : Rate fun θ => max 0 (b θ) * θ^2 := by
  refine ⟨(measurable_const.max h.ang.1).mul (measurable_id.pow_const 2),fun θ => mul_nonneg (le_max_left _ _) (sq_nonneg _),?_⟩
  refine lt_of_le_of_lt (le_of_eq ?_) (moment_two h)
  unfold angularMoment
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  simp only [max_eq_right (h.ang.2.1 θ hθ),Real.rpow_two]

/-- The flux of the collisions against one test function, for hard potentials and Maxwell molecules. -/
theorem hard_flux (h : Steep γ b) (hφ : IsTest φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Density, Admissible u →
    productionB (power γ b) u < ⊤ → Integrable (fun v => ‖v‖ ^ (2+γ) * u v) →
    Integrable (fluxDensity γ b φ u) collisionLaw ∧ (∫ z, |fluxDensity γ b φ u z| ∂collisionLaw) ≤
      C * Real.sqrt (mass u * (mass u + ∫ v, ‖v‖ ^ (2+γ) * u v)) * Real.sqrt (productionB (power γ b) u).toReal := by
  obtain ⟨B,hB⟩ := Mild.of_test hφ
  have hB0 := hB.nn
  let R := rateMass fun θ => max 0 (b θ) * θ^2
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  let A := 2 * (B^2 * R * 2 ^ (3+γ))
  have hA : 0 ≤ A := by
    have : (0:ℝ) ≤ 2 ^ (3+γ) := (Real.rpow_pos_of_pos two_pos _).le
    positivity
  refine ⟨2 * Real.sqrt A,by positivity,fun u ha hD hm => ?_⟩
  obtain ⟨hp,hpe⟩ := pair_power h.lo ha hm
  let m := ∫ v, ‖v‖ ^ (2+γ) * u v
  have hm0 : 0 ≤ m := integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (ha.2.1 v)
  have hM := mass_nn ha
  let w := A * (mass u * (mass u + m))
  have hw : 0 ≤ w := by positivity
  let := sphere_prob
  -- the weight before the collision
  let g (z : Collision) : ℝ := max 0 (b (impact z)) * impact z ^ 2 * 1 * (‖z.1.2‖ ^ (2+γ) * binaryDensity u z.1)
  obtain ⟨hgi,hge⟩ := rate_int (second_rate h) (Φ := fun _ => 1) (C := 1) measurable_const (by simp)
    (((by fun_prop : Measurable fun p : Pair => ‖p.2‖ ^ (2+γ))).mul (binary_measurable ha.1)) hp
  have hg0 (z) : 0 ≤ g z := mul_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) (sq_nonneg _)) zero_le_one)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (binary_nn ha _))
  have hgval : (∫ z, g z ∂collisionLaw) = R * ∫ p : Pair, ‖p.2‖ ^ (2+γ) * binaryDensity u p := by
    refine hge.trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (pair_norm_pos.mono fun p hp => ?_)
    simp only [mul_one]
    rw [rate_total (second_rate h) (norm_pos_iff.mp hp)]
    rfl
  have hgm : Measurable g := ((((measurable_const.max (h.ang.1.comp impact_meas)).mul (impact_meas.pow_const 2)).mul_const 1)).mul
    ((by fun_prop : Measurable fun z : Collision => ‖z.1.2‖ ^ (2+γ)).mul ((binary_measurable ha.1).comp measurable_fst))
  have hpoint (z : Collision) : Transport.scaledJump γ b φ z * (incoming u z + outgoing u z) ≤
      B^2 * (g z + g (reverseCollision z)) := by
    have e₁ : g (reverseCollision z) = max 0 (b (impact z)) * impact z ^ 2 * 1 * (‖z.1.2‖ ^ (2+γ) * outgoing u z) := by
      simp only [g,reverse_angle]
      have h₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
      rw [h₁]
      rfl
    have e₂ : g z = max 0 (b (impact z)) * impact z ^ 2 * 1 * (‖z.1.2‖ ^ (2+γ) * incoming u z) := rfl
    have hs : Transport.scaledJump γ b φ z ≤ B^2 * (max 0 (b (impact z)) * impact z ^ 2 * ‖z.1.2‖ ^ (2+γ)) := by
      have h₂ := hB.first z
      have h₃ : jump φ z ^ 2 ≤ (B * (impact z * ‖z.1.2‖))^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      have hr : 0 ≤ ‖z.1.2‖ ^ γ * max 0 (b (impact z)) := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
      have h₄ : Transport.scaledJump γ b φ z = ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * jump φ z ^ 2 := rfl
      have h₅ : ‖z.1.2‖ ^ γ * ‖z.1.2‖^2 = ‖z.1.2‖ ^ (2+γ) := by
        rcases (norm_nonneg z.1.2).eq_or_lt with h0 | h0
        · rw [← h0,Real.zero_rpow (by linarith [h.lo] : 2+γ ≠ 0)]
          simp
        · rw [add_comm 2 γ,Real.rpow_add h0,Real.rpow_two]
      rw [h₄,← h₅]
      refine (mul_le_mul_of_nonneg_left h₃ hr).trans (le_of_eq (by ring))
    have hF : 0 ≤ incoming u z + outgoing u z := add_nonneg (incoming_nn ha z) (outgoing_nn ha z)
    rw [e₁,e₂]
    refine (mul_le_mul_of_nonneg_right hs hF).trans (le_of_eq (by ring))
  have hW : (∫⁻ z, ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => 1) z *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) ≤ ENNReal.ofReal w := by
    have hrev := reverse_preserving.integrable_comp_of_integrable hgi
    have hre : (∫ z, g (reverseCollision z) ∂collisionLaw) = ∫ z, g z ∂collisionLaw := by
      have := integral_map reverse_preserving.measurable.aemeasurable (f := g) (by rw [reverse_preserving.map_eq]; exact hgm.aestronglyMeasurable)
      rw [reverse_preserving.map_eq] at this
      exact this.symm
    have i₁ : Integrable g collisionLaw := hgi
    have i₂ : Integrable (fun z => g (reverseCollision z)) collisionLaw := hrev
    have i₃ : Integrable (fun z => B^2 * (g z + g (reverseCollision z))) collisionLaw := (i₁.add i₂).const_mul _
    have h₁ : (∫⁻ z, ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => 1) z *
        (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) ≤
        ∫⁻ z, ENNReal.ofReal (B^2 * (g z + g (reverseCollision z))) ∂collisionLaw :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by rw [indicator_univ,one_mul]; exact hpoint z)
    refine h₁.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i₃ (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (add_nonneg (hg0 _) (hg0 _))),
      integral_const_mul,integral_add i₁ i₂,hre,hgval]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ := mul_le_mul_of_nonneg_left hpe hR
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg B)
    have h₄ : 0 ≤ A * (mass u * mass u) := by positivity
    have h₅ : w = A * (mass u * mass u) + 2*(B^2*(R*(2 ^ (3+γ) * (mass u * m)))) := by simp only [w,A]; ring
    rw [h₅]
    linarith
  have hf := flux_bound h.ang.1 hφ MeasurableSet.univ ha hD hw hW
  simp only [indicator_univ,one_mul] at hf
  refine ⟨hf.1,hf.2.trans (le_of_eq ?_)⟩
  simp only [w]
  rw [Real.sqrt_mul hA]
  ring

end Kinetic.NoCut.Link
end
