module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.PairMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem steady_boltzmann_global {B : Kernel} {T : ℝ} (ht : 0 < T) {g : Density}
    (h : HSolB B (fun _ => g) T) : ∀ S > 0, HSolB B (fun _ => g) S := by
  intro S hS
  obtain ⟨hE, hent, hp, hc⟩ := h
  refine ⟨⟨hS, hE.2.1, fun _ _ => hE.2.2.1 0 ⟨le_rfl, ht.le⟩,
    ⟨mass g + energy g, fun _ _ => le_rfl⟩⟩, hent, ?_, ?_⟩
  · change (∫⁻ _τ in Ioc (0 : ℝ) T, productionB B g) < ⊤ at hp
    change (∫⁻ _τ in Ioc (0 : ℝ) S, productionB B g) < ⊤
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hp ⊢
    have hfin : productionB B g < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro htop
      rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr ht).ne'] at hp
      exact (lt_irrefl _ hp)
    exact ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top
  · letI := collision_sigma_finite
    intro s t _hs _hst _htS φ hφ
    obtain ⟨hi, heq⟩ := hc 0 T le_rfl ht le_rfl φ hφ
    let F : Collision → ℝ := fun z =>
      naturalFlux B (fun _ => g) 0 z * jump φ z
    constructor
    · change Integrable (fun p : ℝ × Collision => F p.2)
        ((volume.restrict (Ioc (0 : ℝ) T)).prod collisionLaw) at hi
      have hae : ∀ᵐ _τ ∂volume.restrict (Ioc (0 : ℝ) T),
          Integrable F collisionLaw :=
        hi.prod_right_ae
      have hF : Integrable F collisionLaw := by
        by_contra hn
        have hnull : volume (Ioc (0 : ℝ) T) = 0 := by
          simpa [hn] using (ae_iff.mp hae)
        rw [Real.volume_Ioc, sub_zero] at hnull
        exact (ENNReal.ofReal_pos.mpr ht).ne' hnull
      letI : IsFiniteMeasure (volume.restrict (Ioc s t)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      change Integrable (F ∘ Prod.snd)
        ((volume.restrict (Ioc s t)).prod collisionLaw)
      apply Integrable.comp_snd
      exact hF
    · change (∫ v, φ v * (g v - g v)) =
        (∫ _τ in Ioc (0 : ℝ) T, ∫ z, F z ∂collisionLaw) / 4 at heq
      change (∫ v, φ v * (g v - g v)) =
        (∫ _τ in Ioc s t, ∫ z, F z ∂collisionLaw) / 4
      have hzero : (∫ z, F z ∂collisionLaw) = 0 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht.le, smul_eq_mul] at heq
        simp only [sub_self, mul_zero, integral_zero] at heq
        have hmul : T * (∫ z, F z ∂collisionLaw) = 0 := by
          linarith only [heq]
        exact (mul_eq_zero.mp hmul).resolve_left ht.ne'
      simp [hzero]

end Kinetic
end
