module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricShift
public import Kinetic.CurveWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ T : ℝ} {b : ℝ → ℝ} {g : Path} {U : Flux}

theorem gradient_curve (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (h : CurveB (power γ b) g U T)
    (hc : CrossFinite (power γ b) g U T) (ha : EntropyFinite (g 0) ∨ EntropyFinite (g T)) :
    EntropyFinite (g 0) ∧ EntropyFinite (g T) ∧
    |entropy (g T) - entropy (g 0)| ≤
      (total (fun t => (actionPath (power γ b) g U t * productionB (power γ b) (g t)) ^
        (1/2:ℝ)) 0 T).toReal := by
  have ht := h.1.1
  have he : ∃ t ∈ Icc 0 T, EntropyFinite (g t) :=
    ha.elim (fun h => ⟨0,⟨le_rfl,ht.le⟩,h⟩) (fun h => ⟨T,⟨ht.le,le_rfl⟩,h⟩)
  have hi := boltzmann_chain_rule γ hl hu b hb T ht g U h hc he
  have eq := (hi.2 0 T le_rfl ht le_rfl).2.2
  let D := fun t => (actionPath (power γ b) g U t * productionB (power γ b) (g t)) ^
      (1/2:ℝ)
  have hw := curve_work_pointwise hb h
  have h₁ : workB g U 0 T ≤ total D 0 T := lintegral_mono_ae (hw.mono fun _ p => p.1)
  have h₂ : workB g (-U) 0 T ≤ total D 0 T := lintegral_mono_ae (hw.mono fun _ p => p.2)
  have hf : total D 0 T ≠ ⊤ := ne_of_lt hc
  refine ⟨hi.1 0 ⟨le_rfl,ht.le⟩,hi.1 T ⟨ht.le,le_rfl⟩,?_⟩
  rw [eq,abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hf h₂)
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hf h₁)

theorem gradient_interval (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (h : CurveB (power γ b) g U T) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (ha : EntropyFinite (g s) ∨ EntropyFinite (g t))
    (hc : total (fun τ => (actionPath (power γ b) g U τ * productionB (power γ b) (g τ)) ^
      (1/2:ℝ)) s t < ⊤) :
    EntropyFinite (g s) ∧ EntropyFinite (g t) ∧
    |entropy (g t) - entropy (g s)| ≤
      (total (fun τ => (actionPath (power γ b) g U τ * productionB (power γ b) (g τ)) ^
        (1/2:ℝ)) s t).toReal := by
  let D := fun τ => (actionPath (power γ b) g U τ * productionB (power γ b) (g τ)) ^
    (1/2:ℝ)
  have he := total_shift s t D
  have hh := gradient_curve hl hu hb (curve_shift h hs hst ht) (he.trans_lt hc)
    (by simpa only [zero_add,sub_add_cancel] using ha)
  rw [← he]
  simpa only [zero_add,sub_add_cancel,D,actionPath] using hh

end Transport

end Kinetic
end
