module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowLandau
public import Kinetic.UniqueFamily

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ R B A m : ℝ} {κ : ℕ} {K : Dynamics} {M φ u : Density}

/-- For the Boltzmann equation the exponent has to be bounded too. -/
def Fit (K : Dynamics) (R : ℝ) (φ : Density) : Prop :=
  match K with
  | .boltzmann _ => ∀ v, |φ v| ≤ R
  | .landau => True

/-- Nonnegative angular weights with a finite second moment, nothing else. -/
def Plain (K : Dynamics) : Prop :=
  match K with
  | .boltzmann b => Measurable b ∧ (∀ θ, 0 ≤ b θ) ∧ angularMoment b 2 < ⊤
  | .landau => True

/-- Exponents whose derivatives grow, with uniform constants for everything but the boundedness. -/
structure Soft (K : Dynamics) (M : Density) (R B A m : ℝ) (κ : ℕ) (φ : Density) : Prop where
  rise : Rise φ B κ
  mild : ∃ S, Mild φ S ∧ ∀ v, |φ v| ≤ S
  fit : Fit K R φ
  held : Held A m (18*(2*κ+2)) (tilt M φ)

/-- The common properties of the gains of both equations. -/
structure Kin (γ : ℝ) (K : Dynamics) (M : Density) (R B A m : ℝ) (κ : ℕ) (P : ℕ → Density → Pair → ℝ)
    (Q C : ℝ) (e : ℕ → ℝ) : Prop where
  Qnn : 0 ≤ Q
  Cnn : 0 ≤ C
  enn : ∀ j, 0 ≤ e j
  small : Tendsto e atTop (𝓝 0)
  meas : ∀ j φ, Soft K M R B A m κ φ → Measurable (P j φ)
  bound : ∀ j φ, Soft K M R B A m κ φ → ∀ z : Pair, 0 < ‖z.2‖ → |P j φ z| ≤ Q*(size z^(2*κ+2)*‖z.2‖^(γ+2))
  even : ∀ j φ, Soft K M R B A m κ φ → ∀ z : Pair, P j φ (z.1,-z.2) = P j φ z
  mean : ∀ j φ, Soft K M R B A m κ φ → (∫ z, binaryDensity (tilt M φ) z * P j φ z) = 0
  level : ∀ j φ u, Soft K M R B A m κ φ → Load m (18*(2*κ+2)) u → prodD γ K u < ⊤ →
    -(prodD γ K u).toReal - pairing γ K φ u ≤ (∫ z, keptQ (2*κ+2) u (tilt M φ) z * P j φ z)/2 +
      C * (∫ z, size z^(2*κ+2)*denseQ (2*κ+2) u (tilt M φ) z) +
      C * (e j * ∫ z : Pair, size z^(2*κ+2) * binaryDensity u z)

theorem kin_landau (hl : -4 ≤ γ) (hg : γ < 0) (hM : ExactMaxwellian M) (R B m : ℝ) (hA : 0 < A) (κ : ℕ) :
    ∃ Q C, Kin γ .landau M R B A m κ (fun _ φ => gainL γ φ) Q C (fun _ => 0) := by
  obtain ⟨C,hC,hlev⟩ := level_growL hl hg B A m hA κ
  obtain ⟨Q,hQ,hbd⟩ := gainL_grow B κ
  refine ⟨Q,C,hQ,hC,fun _ => le_rfl,tendsto_const_nhds,fun _ φ h => gainL_meas h.rise.smooth γ,
    fun _ φ h z hz => hbd φ h.rise γ z hz,fun _ φ h => gainL_even h.rise.smooth,fun _ φ h => ?_,fun _ φ u h hu hD => ?_⟩
  · obtain ⟨S,h₁,h₂⟩ := h.mild
    exact gainL_mean hl hg hM h₁ h₂
  · obtain ⟨S,h₁,_⟩ := h.mild
    have := hlev M φ u hM h.rise ⟨S,h₁⟩ h.held hu hD
    rw [zero_mul,mul_zero,add_zero]
    exact this

theorem good_of_plain {b : ℝ → ℝ} (h : Plain (.boltzmann b)) (h0 : 0 < angularMoment b 2) : Good b := by
  obtain ⟨hm,hn,hf⟩ := h
  refine ⟨hm,hn,lt_of_le_of_lt (lintegral_mono_ae ?_) hf,h0⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : 0 ≤ bow θ := le_min hθ.1.le (by linarith [hθ.2])
  have h₂ := pow_le_pow_left₀ h₁ (min_le_left _ _ : bow θ ≤ θ) 2
  have h₃ : θ^(2:ℝ) = θ^2 := by norm_num
  rw [h₃]
  have h₄ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (hn θ)) h₄
  linarith

theorem max_plain {b : ℝ → ℝ} (h : ∀ θ, 0 ≤ b θ) : (fun θ => max 0 (b θ)) = b := funext fun θ => max_eq_right (h θ)

theorem kin_good (hl : -4 ≤ γ) (hg : γ < 0) (hM : ExactMaxwellian M) {b : ℝ → ℝ} (hb : Good b) (R B m : ℝ)
    (hA : 0 < A) (κ : ℕ) : ∃ Q C, Kin γ (.boltzmann b) M R B A m κ (fun j φ => gainB γ b (1/((j:ℝ)+1)) φ) Q C
      (fun j => rateMass (fun θ => ends (1/((j:ℝ)+1)) b θ * bow θ^2)) := by
  obtain ⟨C,hC,hlev⟩ := level_grow hl hg hb R B A m hA κ
  obtain ⟨Q,hQ,hbd⟩ := gain_grow hb γ R B κ
  have hη (j : ℕ) : 0 < 1/((j:ℝ)+1) := by positivity
  have hjm {φ : Density} (h : Soft (.boltzmann b) M R B A m κ φ) : Measurable (jump φ) :=
    jump_measurable h.rise.smooth.continuous.measurable
  refine ⟨Q,C,hQ,hC,fun _ => ENNReal.toReal_nonneg,ends_mass hb,fun j φ h => gain_measurable (hjm h) hb.meas γ _,
    fun j φ h z hz => hbd φ h.rise h.fit _ (hη j) z hz,fun j φ h => gain_even (hjm h) hb.meas,fun j φ h => ?_,
    fun j φ u h hu hD => ?_⟩
  · obtain ⟨S,h₁,h₂⟩ := h.mild
    exact gain_mean hb hM h₁ h₂ (hη j) hl hg
  · obtain ⟨S,h₁,_⟩ := h.mild
    exact hlev M φ u hM h.rise ⟨S,h₁⟩ h.fit h.held hu hD _ (hη j)

/-- A kernel without collisions. -/
theorem idle_plain {b : ℝ → ℝ} (h : Plain (.boltzmann b)) (h0 : angularMoment b 2 = 0) :
    ∀ᵐ θ ∂volume.restrict (Ioo (0:ℝ) Real.pi), b θ = 0 := by
  have hsm : Measurable fun θ => ENNReal.ofReal (b θ * θ^(2:ℝ) * Real.sin θ/2) :=
    (((h.1.mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  have h₁ := (setLIntegral_eq_zero_iff measurableSet_Ioo hsm).mp h0
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h₁] with θ hθ hm
  have h₃ := ENNReal.ofReal_eq_zero.mp (hθ hm)
  have h₄ := Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have h₅ : 0 < θ^(2:ℝ) := Real.rpow_pos_of_pos hm.1 _
  refine le_antisymm ?_ (h.2.1 θ)
  by_contra hn
  push Not at hn
  have : 0 < b θ * θ^(2:ℝ) * Real.sin θ/2 := by positivity
  linarith

theorem idle_sphere {b : ℝ → ℝ} (h : Plain (.boltzmann b)) (h0 : angularMoment b 2 = 0) {k : Vel} (hk : k ≠ 0) :
    ∀ᵐ σ ∂sphereLaw, b (angle k σ) = 0 := by
  have h₂ : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (b θ * Real.sin θ/2)) = 0 := by
    refine (lintegral_congr_ae ((idle_plain h h0).mono fun θ hθ => ?_)).trans lintegral_zero
    simp only [hθ,zero_mul,zero_div,ENNReal.ofReal_zero]
  have h₄ := (sphere_angle h.1 h.2.1 hk).trans h₂
  have h₅ := (lintegral_eq_zero_iff (h.1.comp (Graze.angle_meas k)).ennreal_ofReal).mp h₄
  filter_upwards [h₅] with σ hσ
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hσ) (h.2.1 _)

theorem idle_flux {b : ℝ → ℝ} (h : Plain (.boltzmann b)) (h0 : angularMoment b 2 = 0) (φ u : Density) :
    pairing γ (.boltzmann b) φ u = 0 := by
  have hm : Measurable (fun z : Collision => ENNReal.ofReal (b (impact z))) := (h.1.comp impact_meas).ennreal_ofReal
  have h₃ : (∫⁻ z, ENNReal.ofReal (b (impact z)) ∂collisionLaw) = 0 := by
    have := sphere_prob
    rw [collisionLaw,lintegral_prod _ hm.aemeasurable]
    refine (lintegral_congr_ae (pair_norm_pos.mono fun p hp => ?_)).trans (lintegral_zero)
    exact (lintegral_eq_zero_iff (h.1.comp (Graze.angle_meas p.2)).ennreal_ofReal).mpr
      ((idle_sphere h h0 (norm_pos_iff.mp hp)).mono fun σ hσ => by
        change ENNReal.ofReal (b (angle p.2 σ)) = 0
        rw [hσ,ENNReal.ofReal_zero])
  change (∫ z, fluxDensity γ b φ u z ∂collisionLaw)/4 = 0
  rw [integral_eq_zero_of_ae ?_,zero_div]
  filter_upwards [(lintegral_eq_zero_iff hm).mp h₃] with z hz
  have hb0 : b (impact z) = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (h.2.1 _)
  have : rateAt (power γ b) z = 0 := by rw [rate_power h.2.1,hb0,mul_zero]
  simp only [fluxDensity,this,zero_mul,Pi.zero_apply]

theorem kin_idle {b : ℝ → ℝ} (h : Plain (.boltzmann b)) (h0 : angularMoment b 2 = 0) :
    Kin γ (.boltzmann b) M R B A m κ (fun _ _ _ => 0) 0 0 (fun _ => 0) := by
  refine ⟨le_rfl,le_rfl,fun _ => le_rfl,tendsto_const_nhds,fun _ _ _ => measurable_const,fun _ _ _ _ _ => by simp,
    fun _ _ _ _ => rfl,fun _ _ _ => by simp,fun _ φ u _ _ _ => ?_⟩
  rw [idle_flux h h0]
  have := ENNReal.toReal_nonneg (a := prodD γ (.boltzmann b) u)
  simp only [mul_zero,integral_zero,zero_mul,zero_div,add_zero]
  linarith

/-- The kernels without the comparison function are wide too. -/
theorem wide_plain (hl : -4 ≤ γ) (hg : γ < 0) (hK : Plain K) : Wide γ K := by
  cases K with
  | landau => exact wide_landau hl hg
  | boltzmann b =>
    rcases (zero_le (a := angularMoment b 2)).eq_or_lt with h0|h0
    · have hz (φ u : Density) : pairing γ (.boltzmann b) φ u = 0 := idle_flux hK h0.symm φ u
      refine ⟨fun B M => ⟨0,le_rfl,fun φ _ u _ _ _ => by rw [hz]; simp⟩,fun ψ φ B _ _ _ u _ _ => ?_⟩
      simp only [hz]
      exact tendsto_const_nhds
    · exact wide_good hl hg (good_of_plain hK h0)

variable {P : ℕ → Density → Pair → ℝ} {Q C : ℝ} {e : ℕ → ℝ}

/-- The estimate for one exponent, with the crossed term on the right side. -/
theorem Kin.pointed (h : Kin γ K M R B A m κ P Q C e) (hl : -4 ≤ γ) (hg : γ < 0) (hA : 0 < A) (hm : 0 ≤ m) :
    ∃ C', 0 ≤ C' ∧ ∀ j φ u, Soft K M R B A m κ φ → Load m (18*(2*κ+2)) u → prodD γ K u < ⊤ →
      Integrable (fun v => tilt M φ v * klFun (u v/tilt M φ v)) →
      -(prodD γ K u).toReal - pairing γ K φ u ≤ (∫ z, Unique.cross u (tilt M φ) z * P j φ z) + C' * gap u (tilt M φ) +
        C * (e j * (2^(2*κ+2)*m^2)) := by
  obtain ⟨C',hC',hbr⟩ := bracketQ (q := 2*κ+2) hl hg (by omega) hA hm h.Qnn h.Cnn
  refine ⟨C',hC',fun j φ u hφ hu hD hi => ?_⟩
  have h₁ := h.level j φ u hφ hu hD
  have h₂ := hbr u (tilt M φ) hφ.held hu hi (P j φ) (h.meas j φ hφ) (pair_norm_pos.mono fun z hz => h.bound j φ hφ z hz)
    (ae_of_all _ (h.even j φ hφ)) (h.mean j φ hφ)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_int (q := 2*κ+2) (by omega) hu).2 (h.enn j)) h.Cnn
  linarith

end Grow

end Kinetic
end
