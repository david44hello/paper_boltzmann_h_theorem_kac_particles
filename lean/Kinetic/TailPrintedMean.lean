module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze

variable {β : ℝ → ℝ} {R x γ A K : ℝ} {k : Vel}

/-- An angular integral over the sphere. -/
theorem sphere_level (h : Soft β) (hk : k ≠ 0) {F : ℝ → ℝ} (hF : Measurable F) (h0 : ∀ θ ∈ Icc (0:ℝ) (Real.pi/2), 0 ≤ F θ)
    (hi : IntegrableOn (fun θ => β θ * F (bow θ) * Real.sin θ/2) (Ioo 0 Real.pi)) :
    Integrable (fun σ => β (angle k σ) * F (bow (angle k σ))) sphereLaw ∧
    (∫ σ, β (angle k σ) * F (bow (angle k σ)) ∂sphereLaw) = ∫ θ in Ioo (0:ℝ) Real.pi, β θ * F (bow θ) * Real.sin θ/2 := by
  let g (θ : ℝ) := β θ * max 0 (F (bow θ))
  have hg : Measurable g := h.meas.mul (measurable_const.max (hF.comp bow_meas))
  have hg0 (θ) : 0 ≤ g θ := mul_nonneg (h.nn θ) (le_max_left _ _)
  have hs := sphere_angle hg hg0 hk
  have e₁ (σ : Direction) : g (angle k σ) = β (angle k σ) * F (bow (angle k σ)) := by
    have := part_bow (angle k σ) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    simp only [g,max_eq_right (h0 _ this.2)]
  have e₂ (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) Real.pi) : g θ * Real.sin θ/2 = β θ * F (bow θ) * Real.sin θ/2 := by
    simp only [g,max_eq_right (h0 _ (bow_range hθ))]
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)] fun θ => β θ * F (bow θ) * Real.sin θ/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h₁ := Real.sin_pos_of_mem_Ioo hθ
    have h₂ := h.nn θ
    have h₃ := h0 _ (bow_range hθ)
    positivity
  have hr : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (g θ * Real.sin θ/2)) =
      ENNReal.ofReal (∫ θ in Ioo (0:ℝ) Real.pi, β θ * F (bow θ) * Real.sin θ/2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => by simp only [e₂ θ hθ]
  have hm : Measurable fun σ : Direction => g (angle k σ) := hg.comp (Graze.angle_meas k)
  have hI : Integrable (fun σ => g (angle k σ)) sphereLaw := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => hg0 _),hs,hr]
    exact ENNReal.ofReal_lt_top
  simp only [e₁] at hI
  refine ⟨hI,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ => by rw [← e₁]; exact hg0 _) hI.aestronglyMeasurable]
  simp only [← e₁]
  rw [hs,hr,ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hn)]

theorem phi_jump_meas (R : ℝ) : Measurable (jump (phiR R)) := jump_continuous (phi_cont R).measurable

/-- The integral of all collisions of one pair. -/
def pairRate (β : ℝ → ℝ) (R : ℝ) (p : Pair) : ℝ := ∫ σ, β (angle p.2 σ) * axialJump (phiR R) (p,σ) ∂sphereLaw

theorem jump_size (hR : 0 < R) (p : Pair) (hk : p.2 ≠ 0) (σ : Direction) :
    |jump (phiR R) (p,σ)| ≤ 96*((fast p)^2/R^2)^5*(Real.pi/2)*‖p.2‖^2 := by
  have h := (level_pair hR hk p.1 σ).any
  have hb := (part_bow (angle p.2 σ) (Real.arccos_nonneg _) (Real.arccos_le_pi _)).2
  refine h.trans ?_
  have : 0 ≤ ((fast p)^2/R^2)^5 := by positivity
  gcongr
  exact hb.2

theorem axial_size (hR : 0 < R) (p : Pair) (hk : p.2 ≠ 0) (σ : Direction) :
    |axialJump (phiR R) (p,σ)| ≤ 2*(96*((fast p)^2/R^2)^5*(Real.pi/2)*‖p.2‖^2) := by
  have := jump_size hR p hk σ
  have := jump_size hR p hk (dirMap (axialTurn p.2) σ)
  exact (abs_add_le _ _).trans (by linarith)

/-- The bounds of Lemma 6.3 for the integral over the angles. -/
theorem pair_rate_bounds (h : Soft β) (hβ : Graze.Rate β) (hR : 0 < R) (p : Pair) (hk : p.2 ≠ 0) :
    (slow p ≤ 1/2^33 * min (fast p) R → pairRate β R p ≤ -(levelRate β R (fast p)/2^27)) ∧
    pairRate β R p ≤ 2^15*levelRate β R (fast p) ∧
    (‖p.2‖ ≤ fast p/2 → pairRate β R p ≤ 2^24*(bowMoment β).toReal*(‖p.2‖^2*kappaLevel R (fast p))) := by
  have hx := fast_nn p
  have hm := axial_meas (phi_jump_meas R) p
  have hJ := hβ.fint hk hm (axial_size hR p hk)
  have hL (σ : Direction) := level_pair hR hk p.1 σ
  obtain ⟨i₁,e₁⟩ := sphere_level h hk (loss_meas R (fast p)) (fun θ hθ => lossLevel_nn hR hx hθ.1) (rate_integrable h hR hx)
  have hmo := moment_real h
  obtain ⟨i₂,e₂⟩ := sphere_level h hk (F := fun θ => θ^2) (by fun_prop) (fun θ _ => sq_nonneg θ) hmo.1
  refine ⟨fun hs => ?_,?_,fun hn => ?_⟩
  · have : pairRate β R p ≤ ∫ σ, -(1/2^27)*(β (angle p.2 σ) * lossLevel R (fast p) (bow (angle p.2 σ))) ∂sphereLaw := by
      refine integral_mono hJ (i₁.const_mul _) fun σ => ?_
      have := mul_le_mul_of_nonneg_left ((hL σ).slow hs) (h.nn (angle p.2 σ))
      refine this.trans (le_of_eq ?_)
      ring
    rw [integral_const_mul,e₁] at this
    refine this.trans (le_of_eq ?_)
    unfold levelRate
    ring
  · have : pairRate β R p ≤ ∫ σ, 2^15*(β (angle p.2 σ) * lossLevel R (fast p) (bow (angle p.2 σ))) ∂sphereLaw := by
      refine integral_mono hJ (i₁.const_mul _) fun σ => ?_
      have := mul_le_mul_of_nonneg_left (hL σ).upper (h.nn (angle p.2 σ))
      refine this.trans (le_of_eq ?_)
      ring
    rwa [integral_const_mul,e₁] at this
  · have : pairRate β R p ≤ ∫ σ, (2^24*(‖p.2‖^2*kappaLevel R (fast p)))*(β (angle p.2 σ) * bow (angle p.2 σ)^2) ∂sphereLaw := by
      refine integral_mono hJ (i₂.const_mul _) fun σ => ?_
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hL σ).near hn).2) (h.nn (angle p.2 σ))
      refine this.trans (le_of_eq ?_)
      ring
    rw [integral_const_mul,e₂,hmo.2] at this
    refine this.trans (le_of_eq ?_)
    ring

end Kinetic.Printed
end
