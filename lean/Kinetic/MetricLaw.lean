module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricWeak
public import Kinetic.Particles

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E : ℝ} {x y φ : Density} {b : ℝ → ℝ}

def obs (φ x : Density) := ∫ v, φ v * x v

theorem obs_integrable (hφ : IsTest φ) (hx : Admissible x) :
    Integrable (fun v => φ v * x v) := by
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  exact hx.2.2.1.bdd_mul hφ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)

theorem obs_sub (hφ : IsTest φ) (hx : Admissible x) (hy : Admissible y) :
    obs φ y - obs φ x = ∫ v, φ v * (y v - x v) := by
  simp only [obs,mul_sub,integral_sub (obs_integrable hφ hy) (obs_integrable hφ hx)]

theorem law_mass (hx : Admissible x) {S : Set Vel} (hs : MeasurableSet S) :
    densityLaw x S = ENNReal.ofReal (∫ v in S, x v) := by
  rw [densityLaw,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal
    hx.2.2.1.integrableOn (ae_of_all _ hx.2.1)]

def law (hx : InBall E x) : ProbabilityMeasure Vel :=
  ⟨densityLaw x, ⟨by rw [law_mass hx.1 MeasurableSet.univ,setIntegral_univ,
    show (∫ v, x v) = 1 from hx.2.1,ENNReal.ofReal_one]⟩⟩

theorem obs_law (hx : InBall E x) (φ : Density) :
    ∫ v, φ v ∂(law hx : Measure Vel) = obs φ x := by
  change ∫ v, φ v ∂densityLaw x = _
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hx.1.1.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [obs,ENNReal.toReal_ofReal (hx.1.2.1 _),smul_eq_mul,mul_comm]

theorem obs_tendsto {ι : Type*} {l : Filter ι} {u : ι → Density}
    (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    (hx : InBall E x) (hi : ∀ i, InBall E (u i))
    (hd : Tendsto (fun i => distB (power γ b) E (u i) x) l (𝓝 0)) :
    Tendsto (fun i => obs φ (u i)) l (𝓝 (obs φ x)) := by
  obtain ⟨C,_,hC,h⟩ := weak_bound hl hu hb E hφ
  have hlim : Tendsto (fun i => distB (power γ b) E (u i) x * C) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hd (Or.inr hC.ne)
  have hv : Tendsto (fun i => variation φ (u i) x) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => bot_le) (fun i => h _ _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hv
  simpa only [Function.comp_def,variation,ENNReal.toReal_zero,ENNReal.toReal_ofReal (abs_nonneg _),
    dist_comm (obs φ _) (obs φ x),Real.dist_eq,obs_sub hφ (hi _).1 hx.1] using ht

end Transport

end Kinetic
end
