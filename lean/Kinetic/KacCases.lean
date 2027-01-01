module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTheorems
public import Kinetic.KacGrazeFinal
public import Kinetic.KacCasesXu
public import Kinetic.KacCasesTabary
public import Kinetic.KacCasesFH
public import Kinetic.ChaosCases
public import Kinetic.UniqueClosing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Outside

variable {γ ν q : ℝ} {b : ℝ → ℝ} {g : Density}

theorem law_injective {f f' : Density} (hf : Admissible f) (hf' : Admissible f') (h : densityLaw f = densityLaw f') :
    f =ᵐ[volume] f' := by
  have := (withDensity_eq_iff_of_sigmaFinite hf.1.ennreal_ofReal.aemeasurable hf'.1.ennreal_ofReal.aemeasurable).mp h
  filter_upwards [this] with v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (hf.2.1 v) (hf'.2.1 v)).mp hv

/-- Uniqueness for moderately soft potentials, from the theorem of Xu. -/
theorem xu_unique (xu : XuUniqueness) (hS : Soft γ b g) (hq : XuData γ ν q) (ho : OrderAtOrigin b ν) (hm : HighMoment q g) :
    UniqueThrough (globalB (power γ b) g) ⊤ := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hq
  obtain ⟨-,-,hb,-,hg⟩ := hS
  intro f hf f' hf' t ht
  have ha (f : Path) (hf : globalB (power γ b) g f) (t : ℝ) (ht : 0 ≤ t) : Admissible (f t) :=
    (hf.2 (t+1) (by linarith)).1.2.2.1 t ⟨ht,by linarith⟩
  have h := xu γ ν q (turned b) h₁ h₂ h₃ h₄ h₅ h₆ h₇ (order_angles hb.1 ho h₃ h₄).2.2 g hg hm _ _
    (boltzmann_bridge h₁ h₂ hb h₃ h₄ ho hg hf) (boltzmann_bridge h₁ h₂ hb h₃ h₄ ho hg hf')
    (Kac.densityLaw_congr hf.1) (Kac.densityLaw_congr hf'.1) t ht.1
  exact law_injective (ha f hf t ht.1) (ha f' hf' t ht.1) h

/-- Uniqueness for the Landau equation with a moderately soft potential, from the theorem of Fournier and Hauray. -/
theorem fournier_hauray_unique (fh : FournierHaurayUniqueness) (hl : -1 < γ) (hu : γ < 0) (hg : ProbState g) :
    UniqueThrough (globalL γ g) ⊤ := by
  intro f hf f' hf' t ht
  have ha (f : Path) (hf : globalL γ g f) (t : ℝ) (ht : 0 ≤ t) : Admissible (f t) :=
    (hf.2 (t+1) (by linarith)).1.2.2.1 t ⟨ht,by linarith⟩
  have hm : HighMoment 2 g := by
    unfold HighMoment
    simp only [Real.rpow_two]
    exact hg.1.2.2.2
  have e (f : Path) : f (2*t/2) = f t := by rw [mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0)]
  have e0 (f : Path) : f (0/2) = f 0 := by rw [zero_div]
  have h := fh γ 2 hl hu ((landau_energy_order hl hu).trans (by norm_num)) g hg hm _ _ (landau_bridge hl hu hg hf)
    (landau_bridge hl hu hg hf') (by simp only [e0]; exact Kac.densityLaw_congr hf.1)
    (by simp only [e0]; exact Kac.densityLaw_congr hf'.1) (2*t) (mul_nonneg (by norm_num) ht.1)
  simp only [e] at h
  exact law_injective (ha f hf t ht.1) (ha f' hf' t ht.1) h

/-- Corollary 1.10, given the superposition principle, the three uniqueness theorems of the sources, and the solution
for a short time. -/
theorem _root_.Kinetic.Kac.cases_result (sp : Kac.Superposition) (xu : XuUniqueness) (fh : FournierHaurayUniqueness) (ta : TabaryUniqueness)
    (short : ShortComparisonPath) : CasesB ∧ CasesL := by
  constructor
  · intro γ b g hg
    constructor
    · intro ν q hq ho hm n P hn hi he
      exact chaos_of_unique (Kac.limit_result sp γ b g hg n hn P hi he) (Kac.chaos_result sp γ b g hg n hn P hi he)
        (by simp) (xu_unique xu hg hq ho hm)
    · intro hloc
      obtain ⟨T,ht,hT⟩ := local_agreement unique_result short hg hloc
      exact ⟨T,ht,fun n P hn hi he => chaos_of_unique (Kac.limit_result sp γ b g hg n hn P hi he)
        (Kac.chaos_result sp γ b g hg n hn P hi he) (ENNReal.ofReal_pos.mpr ht) hT⟩
  · refine landau_cases_of_unique (Kac.landau_result sp) (fun γ hl hu g hg _ => fournier_hauray_unique fh hl hu hg)
      fun γ hl hh g hg hpos ht hs => tabary_unique ta hl hh hg hpos ht hs

end Kinetic.Outside
end
