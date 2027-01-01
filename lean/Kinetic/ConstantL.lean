module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.StationaryTime
public import Kinetic.LandauAE
public import Kinetic.LandauChain
public import Kinetic.Main

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- For a constant Landau state choose one good time. Uniqueness of the weak
angular derivative lets us transport the flux to every other time. -/
theorem steady_landau_global {γ T : ℝ} {g : Density} (ht : 0 < T)
    (lo : -4 ≤ γ) (hi : γ < 0) (regular : JointGradient)
    (h : HSolL γ (fun _ => g) T) : ∀ S > 0, HSolL γ (fun _ => g) S := by
  obtain ⟨G, hG, hm, he⟩ := regular γ lo hi T ht _ h
  haveI : NeZero (volume.restrict (Ioc 0 T)) := by
    refine ⟨fun hz => ?_⟩
    have hp : 0 < (volume.restrict (Ioc 0 T)) univ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr ht
    rw [hz] at hp
    exact lt_irrefl (0 : ℝ≥0∞) hp
  obtain ⟨t₀, hg⟩ := hG.exists
  let U : CurrentL := fun _ => G t₀
  have hm' : Measurable (Function.uncurry (naturalL γ U)) :=
    hm.comp (show Measurable (fun p : ℝ × Pair => (t₀, p.2)) from
      measurable_const.prodMk measurable_snd)
  have c : ContinuityL (fun _ => g) (naturalL γ U) T := by
    refine continuityL_congr he hm' ?_
    filter_upwards [hG] with t ht'
    filter_upwards [offAxis_full, angularGradient_unique ht' hg] with z hz eq
    simp only [naturalL, U, eq hz]
  obtain ⟨bound, entropy₀, prod, _⟩ := h
  intro S hS
  refine ⟨?_, entropy₀, const_production (x := productionL γ g) ht prod S, U,
    ae_of_all _ (fun _ => hg), ?_⟩
  · obtain ⟨_, hmG, ha, C, hC⟩ := bound
    exact ⟨hS, hmG, fun _ _ => ha 0 ⟨le_rfl,ht.le⟩, C, fun _ _ => hC 0 ⟨le_rfl,ht.le⟩⟩
  · intro s t _ _ _ φ hφ
    obtain ⟨hi₀, he₀⟩ := c 0 T le_rfl ht le_rfl φ hφ
    let k : Pair → ℝ := fun z => inner ℝ (naturalL γ U 0 z) (testL φ z)
    have hi' := const_space_integrable (g := k) ht hi₀
    refine ⟨hi'.2 s t, ?_⟩
    have eq₀ : 0 = 2 * (∫ _τ in Ioc (0:ℝ) T, ∫ z, k z) := by
      simpa only [sub_self, mul_zero, integral_zero, k, naturalL, U] using he₀
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul] at eq₀
    have hk : (∫ z, k z) = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq₀.symm).resolve_left (by norm_num))).resolve_left ht.ne'
    change (∫ v, φ v * (g v - g v)) = 2 * (∫ _τ in Ioc s t, ∫ z, k z)
    simp [hk]
end Kinetic
end
