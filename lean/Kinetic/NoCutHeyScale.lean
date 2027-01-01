module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutHeyTest
public import Kinetic.KacShortValue
public import Kinetic.KacRough

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {γ s c : ℝ} {b : ℝ → ℝ} {m : Vel} {u φ : Density}

/-- New velocities with the momentum zero and another unit. -/
def norming (m : Vel) (s : ℝ) (v : Vel) : Vel := s⁻¹ • (v - m)

theorem norming_cont (m : Vel) (s : ℝ) : Continuous (norming m s) := by unfold norming; fun_prop

theorem norming_sub (m : Vel) (s : ℝ) (v w : Vel) : norming m s v - norming m s w = s⁻¹ • (v-w) := by unfold norming; module

/-- The new velocities as a homeomorphism. -/
def normingHome (m : Vel) (hs : s ≠ 0) : Vel ≃ₜ Vel where
  toFun := norming m s
  invFun w := s • w + m
  left_inv v := by simp [norming,smul_smul,hs]
  right_inv w := by simp [norming,smul_smul,hs]
  continuous_toFun := norming_cont m s
  continuous_invFun := by fun_prop

theorem norming_emb (m : Vel) (hs : s ≠ 0) : MeasurableEmbedding (norming m s) := (normingHome m hs).measurableEmbedding

theorem angle_scale (hs : 0 < s) (k : Vel) (σ : Direction) : angle (s⁻¹ • k) σ = angle k σ := by
  unfold angle
  rw [real_inner_smul_left,norm_smul,norm_inv,Real.norm_of_nonneg hs.le,mul_div_mul_left _ _ (inv_ne_zero hs.ne')]

/-- The normalized angular function. -/
def tuned (b : ℝ → ℝ) (c θ : ℝ) : ℝ := b θ * Real.sin θ / c

/-- The unit of time. -/
def pace (γ c s : ℝ) : ℝ := 8*Real.pi/(c*s^γ)

theorem pace_pos (hc : 0 < c) (hs : 0 < s) : 0 < pace γ c s := by unfold pace; have := Real.pi_pos; positivity

/-- The collision mean in the new velocities. -/
theorem quad_scale (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hc : 0 < c) (hs : 0 < s) (v w : Vel) :
    quadMean γ (tuned b c) φ (norming m s v) (norming m s w) =
      pace γ c s / 2 * ∫ σ, ‖v-w‖ ^ γ * max 0 (b (angle (v-w) σ)) * jump (fun x => φ (norming m s x)) (((1/2:ℝ) • (v+w),v-w),σ) ∂sphereLaw := by
  unfold quadMean
  rw [← integral_const_mul]
  have hj (σ : Direction) : φ ((1/2:ℝ) • (norming m s v + norming m s w) + (‖norming m s v - norming m s w‖/2) • σ.val) +
      φ ((1/2:ℝ) • (norming m s v + norming m s w) - (‖norming m s v - norming m s w‖/2) • σ.val) - φ (norming m s v) - φ (norming m s w) =
      jump (fun x => φ (norming m s x)) (((1/2:ℝ) • (v+w),v-w),σ) := by
    unfold jump pairTest
    simp only
    have n₁ : ‖norming m s v - norming m s w‖ = s⁻¹*‖v-w‖ := by
      rw [norming_sub,norm_smul,norm_inv,Real.norm_of_nonneg hs.le]
    have e₁ : (1/2:ℝ) • (norming m s v + norming m s w) + (‖norming m s v - norming m s w‖/2) • σ.val =
        norming m s ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)) := by rw [n₁]; unfold norming; module
    have e₂ : (1/2:ℝ) • (norming m s v + norming m s w) - (‖norming m s v - norming m s w‖/2) • σ.val =
        norming m s ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (‖v-w‖ • σ.val)) := by rw [n₁]; unfold norming; module
    have e₃ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
    have e₄ : (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by module
    rw [e₁,e₂,e₃,e₄]
    ring
  rcases eq_or_ne (v-w) 0 with h | h
  · have hvw : v = w := sub_eq_zero.mp h
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have h0 : jump (fun x => φ (norming m s x)) (((1/2:ℝ) • (v+w),v-w),σ) = 0 := by
      unfold jump pairTest
      simp only [h,norm_zero,zero_smul,smul_zero]
      ring
    simp only
    rw [hj,h0]
    ring
  · refine integral_congr_ae ?_
    filter_upwards [Kinetic.Short.angle_open h] with σ hσ
    have hsin := (Real.sin_pos_of_mem_Ioo hσ).ne'
    rw [hj,norming_sub,angle_scale hs,norm_smul,norm_inv,Real.norm_of_nonneg hs.le,Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow hs.le,max_eq_right (hp _ hσ)]
    have hsγ : s^γ ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hc' := hc.ne'
    unfold tuned pace
    field_simp
    ring

/-- An integral over pairs as an iterated mean. -/
theorem pair_form {M : Pair → ℝ} (ha : Admissible u) (hi : Integrable (fun p : Pair => M p * binaryDensity u p)) :
    (∫ p : Pair, M p * binaryDensity u p) = ∫ v, ∫ w, M ((1/2:ℝ) • (v+w),v-w) ∂densityLaw u ∂densityLaw u := by
  have hi' : Integrable (fun x : Vel × Vel => M ((1/2:ℝ) • (x.1+x.2),x.1-x.2) * (u x.1 * u x.2)) := by
    have := coordinate_volume.symm.integrable_comp_of_integrable hi
    refine this.congr (ae_of_all _ fun x => ?_)
    change M ((1/2:ℝ) • (x.1+x.2),x.1-x.2) * (u _ * u _) = _
    have e₁ : (1/2:ℝ) • (x.1+x.2) + (1/2:ℝ) • (x.1-x.2) = x.1 := by module
    have e₂ : (1/2:ℝ) • (x.1+x.2) - (1/2:ℝ) • (x.1-x.2) = x.2 := by module
    exact congrArg (M _ * ·) (congrArg₂ (· * ·) (congrArg u e₁) (congrArg u e₂))
  rw [binary_velocity]
  refine (integral_prod _ hi').trans ?_
  rw [Kac.densityLaw_integral ha.1 ha.2.1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [Kac.densityLaw_integral ha.1 ha.2.1,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  ring

/-- The law in the new velocities. -/
def normLaw (m : Vel) (s : ℝ) (u : Density) : Measure Vel := (densityLaw u).map (norming m s)

theorem normLaw_integral (hs : 0 < s) (F : Vel → ℝ) : (∫ v, F v ∂normLaw m s u) = ∫ v, F (norming m s v) ∂densityLaw u :=
  (norming_emb m hs.ne').integral_map F

/-- The collision operator of the source for the law in the new velocities. -/
theorem quad_push (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hq : Mildly fun θ => max 0 (b θ)) (hc : 0 < c) (hs : 0 < s)
    (ha : Admissible u) (hm : Measurable φ) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ v w, |φ (norming m s v) - φ (norming m s w)| ≤ L * ‖v-w‖) :
    (∫ v, ∫ w, quadMean γ (tuned b c) φ v w ∂normLaw m s u ∂normLaw m s u) =
      pace γ c s * (push γ b (fun v => φ (norming m s v)) u / 2) := by
  have := sphere_prob
  have hm' : Measurable (fun v => φ (norming m s v)) := hm.comp (norming_cont m s).measurable
  have h := hey_direct hq h0 h1 ha (hey_jump_meas hm') (by positivity) (hey_jump hL hL0)
  let M (p : Pair) : ℝ := ∫ σ, ‖p.2‖ ^ γ * max 0 (b (angle p.2 σ)) * jump (fun x => φ (norming m s x)) (p,σ) ∂sphereLaw
  have hi : Integrable (fun p : Pair => M p * binaryDensity u p) := by
    have := collision_sigma_finite
    have hi₂ : Integrable (fun p : Pair => ∫ σ, ‖p.2‖ ^ γ * max 0 (b (angle p.2 σ)) * jump (fun x => φ (norming m s x)) (p,σ) * incoming u (p,σ) ∂sphereLaw) :=
      Integrable.integral_prod_left (μ := (volume : Measure Pair)) (ν := sphereLaw) h.1
    refine hi₂.congr (ae_of_all _ fun p => ?_)
    simp only [M]
    rw [← integral_mul_const]
    rfl
  have e : push γ b (fun v => φ (norming m s v)) u = ∫ v, ∫ w, M ((1/2:ℝ) • (v+w),v-w) ∂densityLaw u ∂densityLaw u :=
    h.2.trans (pair_form ha hi)
  rw [e,normLaw_integral hs]
  simp_rw [normLaw_integral hs,quad_scale hp hc hs,integral_const_mul]
  simp only [M]
  ring

end Kinetic.NoCut
end
