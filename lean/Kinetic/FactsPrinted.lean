module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FactsPrintedSystems
public import Kinetic.KacFreeHard
public import Kinetic.KeptGainAll

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac Kac.Free

/-! ### Lemma 13.1 as it is printed -/

/-- Lemma 13.1, known facts on the conservative solutions, for `0 ≤ γ ≤ 1` and an angular function with a finite integral.
(i) There is exactly one, and it keeps the momentum and the energy. (ii) It satisfies the H-theorem with equality from
the time zero on. (iii) For `γ > 0` all moments are bounded after each positive time, by numbers that depend on `f₀` only
through its energy, and for `γ = 0` no energy escapes to large velocities for large times. -/
def lemFacts : Prop :=
  (∀ (γ : ℝ) (b : ℝ → ℝ), Kinetic.Hard γ b → ∀ f₀, ProbState f₀ →
    (∃ f, conservative (power γ b) f₀ f) ∧
    (∀ f g, conservative (power γ b) f₀ f → conservative (power γ b) f₀ g → ∀ t ≥ 0, f t =ᵐ[volume] g t) ∧
    (∀ f, conservative (power γ b) f₀ f → ∀ t ≥ 0, momentum (f t) = momentum f₀ ∧ energy (f t) = energy f₀) ∧
    ∀ f, conservative (power γ b) f₀ f → ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) ∧
  (∀ (γ : ℝ) (b : ℝ → ℝ), 0 < γ → Kinetic.Hard γ b → ∀ q ≥ (0:ℝ), ∀ t₀ > (0:ℝ), ∀ E : ℝ, ∃ C : ℝ,
    ∀ f₀, ProbState f₀ → energy f₀ = E → ∀ f, conservative (power γ b) f₀ f → ∀ t ≥ t₀,
      (∫⁻ v, ENNReal.ofReal (‖v‖ ^ q * f t v)) ≤ ENNReal.ofReal C) ∧
  ∀ b : ℝ → ℝ, Kinetic.Hard 0 b → ∀ f₀, ProbState f₀ → ∀ f, conservative (power 0 b) f₀ f →
    Tendsto (fun ρ : ℝ => limsup (fun t : ℝ => ∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) atTop) atTop (𝓝 0)

/-- The printed Lemma 13.1, from the superposition principle and the uniqueness and the moments of the conservative
solutions for `γ > 0`. The existence and the H-theorem come from independent particles. -/
theorem facts_printed (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) : lemFacts := by
  refine ⟨fun γ b hh f₀ h0 => ?_,fun γ b hγ hh q hq t₀ ht₀ E => ?_,fun b hh f₀ h0 f hf => ?_⟩
  · obtain ⟨A,hA⟩ := ample_of_hard hh
    obtain ⟨P,hI,_,hP⟩ := (systems_exist h0).2.2.1 γ b hh
    have hB (f) (hf : conservative (power γ b) f₀ f) := balanced_hard sp hU hM γ b hh f₀ P hI hP f hf
    have bed : Bed γ b f₀ := bed_of hU hM (fun h => by subst h; exact warm_free hh) hh h0 hB
    exact ⟨solution_exists sp hh bed hI hP,fun f g hf hg => unique_free hU hh h0 hf hg,
      fun f hf t ht => ⟨momentum_fixed hA h0 hf t ht,energy_fixed hA h0 hf t ht⟩,hB⟩
  · obtain ⟨A,hA⟩ := ample_of_hard hh
    obtain ⟨C,hC⟩ := hM γ b hγ hh E ⌈q⌉₊ t₀ ht₀
    refine ⟨1 + max C 0,fun f₀ h0 hE f hf t ht => ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    have h₁ := hC f₀ h0 hE.le f (kept_free hA h0 hf) t ht
    obtain ⟨ha,hm,-⟩ := hf.2.2.1 t ht0
    have hmass : (∫⁻ v, ENNReal.ofReal (f t v)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal ha.2.2.1 (ae_of_all _ ha.2.1)]
      have h₂ : (∫ v, f t v) = 1 := hm
      rw [h₂,ENNReal.ofReal_one]
    have hp (v : Vel) : ‖v‖ ^ q ≤ 1 + ‖v‖ ^ ⌈q⌉₊ := by
      rcases le_total ‖v‖ 1 with h | h
      · have := Real.rpow_le_one (norm_nonneg v) h hq
        linarith [pow_nonneg (norm_nonneg v) ⌈q⌉₊]
      · have h₂ : ‖v‖ ^ q ≤ ‖v‖ ^ ((⌈q⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil q)
        rw [Real.rpow_natCast] at h₂
        linarith
    calc (∫⁻ v, ENNReal.ofReal (‖v‖ ^ q * f t v)) ≤ ∫⁻ v, (ENNReal.ofReal (f t v) + ENNReal.ofReal (‖v‖ ^ ⌈q⌉₊ * f t v)) := by
          refine lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_add (ha.2.1 v) (mul_nonneg (by positivity) (ha.2.1 v))]
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hp v) (ha.2.1 v)).trans (le_of_eq (by ring)))
      _ = 1 + ∫⁻ v, ENNReal.ofReal (‖v‖ ^ ⌈q⌉₊ * f t v) := by rw [lintegral_add_left ha.1.ennreal_ofReal,hmass]
      _ ≤ 1 + ENNReal.ofReal (max C 0) := add_le_add le_rfl (h₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = ENNReal.ofReal (1 + max C 0) := by rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _),ENNReal.ofReal_one]
  · obtain ⟨η,hη,hb⟩ := NoCut.kept_tails hh h0 hf
    have hη' : Tendsto (fun n => ENNReal.ofReal (η n)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hη
      rwa [ENNReal.ofReal_zero] at this
    have hfl : Tendsto (fun ρ : ℝ => ENNReal.ofReal (η ⌊ρ⌋₊)) atTop (𝓝 0) := hη'.comp tendsto_nat_floor_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfl (Eventually.of_forall fun ρ => bot_le) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with ρ hρ
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    refine le_trans (lintegral_mono_set fun v hv => ?_) (hb t ht ⌊ρ⌋₊)
    exact (Nat.floor_le hρ).trans hv

/-- The printed Lemma 13.1, from the superposition principle and the uniqueness theorem for `γ > 0` alone. -/
theorem facts_result (sp : Superposition) (hU : UniqueKept) : lemFacts := facts_printed sp hU Hard.Gain.moments_kept

end Kinetic.Printed
end
