module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesInput
public import Kinetic.KacCasesMol
public import Kinetic.KacRough
public import Kinetic.UniqueRate
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ ν L B : ℝ} {b q : ℝ → ℝ} {u φ : Density} {J : Collision → ℝ}

/-! ### Collision integrals without the exchange -/

/-- Angular weights with a finite first moment. -/
structure Mildly (q : ℝ → ℝ) : Prop where
  meas : Measurable q
  nn : ∀ θ, 0 ≤ q θ
  fin : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (q θ * |θ| * Real.sin θ / 2)) < ⊤

theorem Mildly.rate (h : Mildly q) : Rate (fun θ => q θ * |θ|) :=
  ⟨h.meas.mul measurable_id.abs,fun θ => mul_nonneg (h.nn θ) (abs_nonneg θ),h.fin⟩

theorem impact_nn (z : Collision) : 0 ≤ impact z := Real.arccos_nonneg _

theorem soft_weight (hl : -1 < γ) (hu : γ < 0) (k : Vel) : ‖k‖ ^ (1+γ) ≤ 1 + ‖k‖^2 := by
  have h0 := norm_nonneg k
  rcases le_total ‖k‖ 1 with h | h
  · exact (Real.rpow_le_one h0 h (by linarith)).trans (by nlinarith [sq_nonneg ‖k‖])
  · refine (Real.rpow_le_rpow_of_exponent_le h (show 1+γ ≤ 2 by linarith)).trans ?_
    norm_num

theorem soft_int (hl : -1 < γ) (hu : γ < 0) (ha : Admissible u) :
    Integrable (fun p : Pair => ‖p.2‖ ^ (1+γ) * binaryDensity u p) := by
  refine ((binary_integrable ha.2.2.1).add (binary_moment ha).1).mono'
    (((measurable_snd.norm.pow_const _).mul (binary_measurable ha.1))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul,Real.norm_of_nonneg (binary_nn ha p),Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_right (soft_weight hl hu p.2) (binary_nn ha p)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  ring

/-- A collision integral converges absolutely if the test changes at most like the displacement. -/
theorem direct_int (hq : Mildly q) (hl : -1 < γ) (hu : γ < 0) (ha : Admissible u) (hJ : Measurable J) (hB0 : 0 ≤ B)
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
  have h := rate_int hq.rate hΦ hb ((measurable_snd.norm.pow_const _).mul (binary_measurable ha.1)) (soft_int hl hu ha)
  have e₁ (z : Collision) : (q (impact z) * |impact z|) * Φ z * (‖z.1.2‖ ^ (1+γ) * binaryDensity u z.1) =
      ‖z.1.2‖ ^ γ * q (impact z) * J z * incoming u z := hpt z _
  have e₂ (p : Pair) : (∫ σ, (q (angle p.2 σ) * |angle p.2 σ|) * Φ (p,σ) ∂sphereLaw) * (‖p.2‖ ^ (1+γ) * binaryDensity u p) =
      (∫ σ, ‖p.2‖ ^ γ * q (angle p.2 σ) * J (p,σ) ∂sphereLaw) * binaryDensity u p := by
    rw [← integral_mul_const,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun σ => hpt (p,σ) _)
  refine ⟨h.1.congr (ae_of_all _ e₁),?_⟩
  exact (integral_congr_ae (ae_of_all _ fun z => (e₁ z).symm)).trans (h.2.trans (integral_congr_ae (ae_of_all _ e₂)))

/-! ### Forgetting the order of the two particles -/

/-- Exchange of the names of the two particles. -/
def flip (z : Collision) : Collision := ((z.1.1,-z.1.2),dirMap (LinearIsometryEquiv.neg ℝ) z.2)

theorem flip_preserving : MeasurePreserving flip collisionLaw collisionLaw := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have h₁ : MeasurePreserving (fun p : Pair => (p.1,-p.2)) (volume : Measure Pair) volume :=
    (MeasurePreserving.id (volume : Measure Vel)).prod (Measure.measurePreserving_neg (volume : Measure Vel))
  exact h₁.prod (direction_preserving (LinearIsometryEquiv.neg ℝ))

theorem flip_impact (z : Collision) : impact (flip z) = impact z := by
  change Real.arccos (inner ℝ (-z.1.2) (-z.2.val) / ‖-z.1.2‖) = Real.arccos (inner ℝ z.1.2 z.2.val / ‖z.1.2‖)
  rw [inner_neg_neg,norm_neg]

theorem flip_incoming (u : Density) (z : Collision) : incoming u (flip z) = incoming u z := by
  change u (z.1.1 + (1/2:ℝ) • (-z.1.2)) * u (z.1.1 - (1/2:ℝ) • (-z.1.2)) =
    u (z.1.1 + (1/2:ℝ) • z.1.2) * u (z.1.1 - (1/2:ℝ) • z.1.2)
  rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  exact mul_comm _ _

/-- The change of a test function at the first particle. -/
def step (φ : Density) (z : Collision) : ℝ :=
  φ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) - φ (z.1.1 + (1/2:ℝ) • z.1.2)

theorem step_meas (h : Measurable φ) : Measurable (step φ) := by
  unfold step
  exact (h.comp (by fun_prop)).sub (h.comp (by fun_prop))

theorem step_flip (φ : Density) (z : Collision) : step φ z + step φ (flip z) = jump φ z := by
  have e : (dirMap (LinearIsometryEquiv.neg ℝ) z.2).val = -z.2.val := rfl
  simp only [step,flip,jump,pairTest,e,norm_neg,smul_neg,← sub_eq_add_neg]
  ring

theorem step_bound (hL : ∀ v w, |φ v - φ w| ≤ L * ‖v-w‖) (hL0 : 0 ≤ L) (z : Collision) :
    |step φ z| ≤ L * (impact z * ‖z.1.2‖) := by
  refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h₁ := impact_chord z.1.2 z.2
  have h₂ : 0 ≤ angle z.1.2 z.2 * ‖z.1.2‖ := mul_nonneg (impact_nn z) (norm_nonneg _)
  change _ ≤ angle z.1.2 z.2 * ‖z.1.2‖
  linarith

/-- The angular function for particles without names, for angles below `π/2`. -/
def half (b : ℝ → ℝ) (θ : ℝ) : ℝ := if 0 < θ ∧ θ < Real.pi/2 then max 0 (b θ) + max 0 (b (Real.pi-θ)) else 0

theorem half_nn (b : ℝ → ℝ) (θ : ℝ) : 0 ≤ half b θ := by
  unfold half
  split_ifs
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact le_rfl

theorem half_meas (hb : Measurable b) : Measurable (half b) := by
  unfold half
  refine Measurable.ite ?_ ((measurable_const.max hb).add
    (measurable_const.max (hb.comp (measurable_const.sub measurable_id)))) measurable_const
  exact measurableSet_Ioo

/-- The right side of the Boltzmann equation without the exchange. -/
theorem pairing_direct (hl : -1 < γ) (hu : γ < 0) (hb : Measurable b) (hq : Mildly fun θ => max 0 (b θ)) (hh : Mildly (half b))
    (ha : Admissible u) (hφ : Mild φ B) :
    pairingB γ b φ u = ∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming u z ∂collisionLaw := by
  let := collision_sigma_finite
  let A (z : Collision) := ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * jump φ z * incoming u z
  have hA := direct_int hq hl hu ha hφ.jump_meas hφ.nn hφ.first
  -- the exchange
  have hrev (z : Collision) : A (reverseCollision z) = -(‖z.1.2‖ ^ γ * max 0 (b (impact z)) * jump φ z * outgoing u z) := by
    simp only [A,reverse_angle,reverse_jump]
    have h₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have h₂ : incoming u (reverseCollision z) = outgoing u z := rfl
    rw [h₁,h₂]
    ring
  have hmi := reverse_preserving.integrable_comp_of_integrable hA.1
  have hAm := hA.1.aestronglyMeasurable
  have hre : (∫ z, A (reverseCollision z) ∂collisionLaw) = ∫ z, A z ∂collisionLaw := by
    have := integral_map reverse_preserving.measurable.aemeasurable (f := A)
      (by rw [reverse_preserving.map_eq]; exact hAm)
    rw [reverse_preserving.map_eq] at this
    exact this.symm
  have h₁ : pairingB γ b φ u = (∫ z, A z ∂collisionLaw) / 2 := by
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
    ring
  -- the fold
  have h₂ : (∫ z, A z ∂collisionLaw) = ∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * jump φ z * incoming u z ∂collisionLaw := by
    rw [← (integral_merge hA.1).2]
    refine integral_congr_ae ?_
    filter_upwards [impact_regular] with z hz
    obtain ⟨⟨h0,hp⟩,hn⟩ := hz
    simp only [merge,half]
    by_cases h : impact z ≤ Real.pi/2
    · have hlt : impact z < Real.pi/2 := lt_of_le_of_ne h hn
      rw [if_pos h,if_pos ⟨h0,hlt⟩]
      have e₁ : (reverseOut z).1 = z.1 := rfl
      have e₂ : incoming u (reverseOut z) = incoming u z := rfl
      simp only [A,impact_reverse,jump_reverse,e₁,e₂]
      ring
    · rw [if_neg h,if_neg (fun h' => h h'.2.le)]
      ring
  -- the names
  have hφL (v w : Vel) : |φ v - φ w| ≤ B * ‖v-w‖ := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
      (fun x _ => (hφ.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => hφ.der x)
      convex_univ (mem_univ _) (mem_univ _)
  have hS := direct_int hh hl hu ha (step_meas hφ.smooth.continuous.measurable) hφ.nn (step_bound hφL hφ.nn)
  have hfi := flip_preserving.integrable_comp_of_integrable hS.1
  have hfe : (∫ z, ‖(flip z).1.2‖ ^ γ * half b (impact (flip z)) * step φ (flip z) * incoming u (flip z) ∂collisionLaw) =
      ∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming u z ∂collisionLaw := by
    have := integral_map flip_preserving.measurable.aemeasurable
      (f := fun z => ‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming u z)
      (by rw [flip_preserving.map_eq]; exact hS.1.aestronglyMeasurable)
    rw [flip_preserving.map_eq] at this
    exact this.symm
  have h₃ : (∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * jump φ z * incoming u z ∂collisionLaw) =
      2 * ∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming u z ∂collisionLaw := by
    rw [two_mul]
    conv_rhs => rw [← hfe]
    have hfi' : Integrable (fun z => ‖(flip z).1.2‖ ^ γ * half b (impact (flip z)) * step φ (flip z) * incoming u (flip z))
      collisionLaw := hfi
    have hcomm : (∫ z, ‖(flip z).1.2‖ ^ γ * half b (impact (flip z)) * step φ (flip z) * incoming u (flip z) ∂collisionLaw) +
        (∫ z, ‖(flip z).1.2‖ ^ γ * half b (impact (flip z)) * step φ (flip z) * incoming u (flip z) ∂collisionLaw) =
        ∫ z, (‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming u z +
          ‖(flip z).1.2‖ ^ γ * half b (impact (flip z)) * step φ (flip z) * incoming u (flip z)) ∂collisionLaw := by
      rw [integral_add hS.1 hfi',hfe]
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e₁ : ‖(flip z).1.2‖ = ‖z.1.2‖ := norm_neg _
    simp only [e₁,flip_impact,flip_incoming]
    rw [← step_flip φ z]
    ring
  rw [h₁,h₂,h₃]
  ring

end Kinetic.Outside
end
