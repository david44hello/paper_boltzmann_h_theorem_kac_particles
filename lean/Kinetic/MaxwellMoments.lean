module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Temperature
public import Kinetic.Consequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

theorem vel_finrank : Module.finrank ℝ Vel = 3 := by simp

/-- Radial integrals in three dimensions. -/
theorem radial_three (f : ℝ → ℝ) : (∫ v : Vel, f ‖v‖) =
    3 * (volume.real (Metric.ball (0:Vel) 1) * ∫ r in Ioi (0:ℝ), r^2 * f r) := by
  have h := integral_fun_norm_addHaar (volume : Measure Vel) f
  rw [h,vel_finrank]
  simp [mul_assoc]

theorem gauss_line {b : ℝ} (hb : 0 < b) (n : ℕ) : (∫ r in Ioi (0:ℝ), r^n * Real.exp (-b*r^2)) =
    b ^ (-((n:ℝ)+1)/2) * (1/2) * Real.Gamma (((n:ℝ)+1)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := b) (by norm_num) (by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith) hb
  simp only [Real.rpow_natCast,Real.rpow_two] at h
  exact h

/-- The second moment of a Gaussian. -/
theorem gauss_second {b : ℝ} (hb : 0 < b) : (∫ v : Vel, ‖v‖^2 * Real.exp (-b*‖v‖^2)) =
    3/(2*b) * ∫ v : Vel, Real.exp (-b*‖v‖^2) := by
  have h₁ := radial_three fun r => r^2 * Real.exp (-b*r^2)
  have h₂ := radial_three fun r => Real.exp (-b*r^2)
  have h₃ := gauss_line hb 4
  have h₄ := gauss_line hb 2
  have e : ∀ r : ℝ, r^2 * (r^2 * Real.exp (-b*r^2)) = r^4 * Real.exp (-b*r^2) := fun r => by ring
  simp only [e] at h₁
  rw [h₁,h₂,h₃,h₄]
  have g : Real.Gamma (((4:ℕ):ℝ)+1)/2 = Real.Gamma (((4:ℕ):ℝ)+1)/2 := rfl
  have hG : Real.Gamma ((((4:ℕ):ℝ)+1)/2) = 3/2 * Real.Gamma ((((2:ℕ):ℝ)+1)/2) := by
    have := Real.Gamma_add_one (s := 3/2) (by norm_num)
    norm_num at this ⊢
    exact this
  have hp : b ^ (-(((4:ℕ):ℝ)+1)/2) = b⁻¹ * b ^ (-(((2:ℕ):ℝ)+1)/2) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hb]
    norm_num
  rw [hG,hp]
  field_simp

theorem gauss_int {b : ℝ} (hb : 0 < b) : Integrable (fun v : Vel => Real.exp (-b*‖v‖^2)) := by
  by_contra hn
  have h₀ := integral_undef hn
  have h₂ := radial_three fun r => Real.exp (-b*r^2)
  rw [h₂,gauss_line hb 2] at h₀
  have hv : 0 < volume.real (Metric.ball (0:Vel) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have : 0 < Real.Gamma ((((2:ℕ):ℝ)+1)/2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < b ^ (-(((2:ℕ):ℝ)+1)/2) := Real.rpow_pos_of_pos hb _
  have : 0 < 3 * (volume.real (Metric.ball (0:Vel) 1) * (b ^ (-(((2:ℕ):ℝ)+1)/2) * (1/2) *
    Real.Gamma ((((2:ℕ):ℝ)+1)/2))) := by positivity
  linarith

theorem gauss_total {b : ℝ} (hb : 0 < b) : (∫ v : Vel, Real.exp (-b*‖v‖^2)) = (Real.pi/b) ^ (3/2:ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) hb
  rw [vel_finrank] at h
  norm_num at h ⊢
  exact h

/-- A Maxwellian is determined by its moments. -/
theorem maxwell_moments {m θ : ℝ} (u : Vel) (hθ : 0 < θ) (hf : Admissible (maxwellian m u θ)) :
    mass (maxwellian m u θ) = m ∧ momentum (maxwellian m u θ) = m • u ∧
    energy (maxwellian m u θ) = m * (‖u‖^2 + 3*θ) := by
  let b := 1/(2*θ)
  have hb : 0 < b := by positivity
  let N := m * (2*Real.pi*θ) ^ (-3/2:ℝ)
  let G (v : Vel) := Real.exp (-b*‖v‖^2)
  have he (v : Vel) : maxwellian m u θ v = N * G (v-u) := by
    simp only [maxwellian,N,G,b]
    congr 2
    field_simp
  have hN : N * (∫ v, G v) = m := by
    have h₁ : (∫ v, G v) = (2*Real.pi*θ) ^ (3/2:ℝ) := by
      rw [show (∫ v, G v) = (Real.pi/b) ^ (3/2:ℝ) from gauss_total hb]
      congr 1
      simp only [b]
      field_simp
    rw [h₁]
    simp only [N]
    rw [mul_assoc,← Real.rpow_add (by positivity)]
    norm_num
  have hmass : mass (maxwellian m u θ) = m := by
    unfold mass
    simp_rw [he]
    rw [integral_const_mul,integral_sub_right_eq_self G u,hN]
  have hsecond : (∫ v, ‖v-u‖^2 * maxwellian m u θ v) = 3*θ*m := by
    simp_rw [he]
    have e : ∀ v, ‖v-u‖^2 * (N * G (v-u)) = N * (fun x => ‖x‖^2 * G x) (v-u) := fun v => by
      simp only
      ring
    simp_rw [e]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x => ‖x‖^2 * G x) u]
    rw [show (∫ x, ‖x‖^2 * G x) = 3/(2*b) * ∫ x, G x from gauss_second hb]
    have : 3/(2*b) = 3*θ := by simp only [b]; field_simp
    rw [this]
    linear_combination (3*θ) * hN
  have hodd : (∫ v, maxwellian m u θ v • (v-u)) = 0 := by
    simp_rw [he]
    have h₁ := integral_sub_right_eq_self (fun x : Vel => (N * G x) • x) u (μ := volume)
    rw [h₁]
    have h₂ := integral_neg_eq_self (fun x : Vel => (N * G x) • x) volume
    have h₃ : (∫ x : Vel, (N * G (-x)) • (-x)) = -∫ x : Vel, (N * G x) • x := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [G,norm_neg,smul_neg]
    rw [h₃] at h₂
    generalize (∫ x : Vel, (N * G x) • x) = I at h₂ ⊢
    have h₄ : (2:ℝ) • I = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h₂]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h₄).resolve_left two_ne_zero
  have hi : Integrable (fun v => maxwellian m u θ v • v) := by
    refine (hf.2.2.1.add hf.2.2.2).mono' (hf.1.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    change ‖maxwellian m u θ v • v‖ ≤ maxwellian m u θ v + ‖v‖^2 * maxwellian m u θ v
    rw [norm_smul,Real.norm_of_nonneg (hf.2.1 v)]
    have : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (2*‖v‖-1)]
    exact (mul_le_mul_of_nonneg_left this (hf.2.1 v)).trans_eq (by ring)
  have hmom : momentum (maxwellian m u θ) = m • u := by
    have h₁ : (∫ v, maxwellian m u θ v • (v-u)) =
        momentum (maxwellian m u θ) - mass (maxwellian m u θ) • u := by
      have h₂ : Integrable (fun v => maxwellian m u θ v • u) := hf.2.2.1.smul_const u
      unfold momentum mass
      rw [← integral_smul_const,← integral_sub hi h₂]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [smul_sub]
    rw [hodd,hmass] at h₁
    exact (sub_eq_zero.mp h₁.symm)
  refine ⟨hmass,hmom,?_⟩
  have h := (centered_energy _ hf u).2
  rw [hsecond,hmom,hmass,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  linarith

/-- A Maxwellian with the moments of f is the associated one. -/
theorem maxwell_unique {f g : Density} (hg : Admissible g) (h : IsMaxwellian g) (hs : SameMoments g f) :
    g =ᵐ[volume] associated f := by
  obtain ⟨m,hm,u,θ,hθ,he⟩ := h
  have hw : Admissible (maxwellian m u θ) := by
    refine ⟨?_,fun v => ?_,hg.2.2.1.congr he,hg.2.2.2.congr (he.mono fun v hv => by simp only [hv])⟩
    · unfold maxwellian
      fun_prop
    · unfold maxwellian
      positivity
  obtain ⟨w₁,w₂,w₃⟩ := maxwell_moments u hθ hw
  have e₁ : mass g = mass (maxwellian m u θ) := integral_congr_ae he
  have e₂ : momentum g = momentum (maxwellian m u θ) :=
    integral_congr_ae (he.mono fun v hv => by simp only [hv])
  have e₃ : energy g = energy (maxwellian m u θ) :=
    integral_congr_ae (he.mono fun v hv => by simp only [hv])
  have h₁ : mass f = m := by rw [← hs.1,e₁,w₁]
  have h₂ : momentum f = m • u := by rw [← hs.2.1,e₂,w₂]
  have h₃ : energy f = m * (‖u‖^2 + 3*θ) := by rw [← hs.2.2,e₃,w₃]
  have : associated f = maxwellian m u θ := by
    simp only [associated,h₁,h₂,h₃]
    rw [smul_smul,inv_mul_cancel₀ hm.ne',one_smul]
    congr 1
    field_simp
    ring
  rw [this]
  exact he

end Tail

end Kinetic
end
