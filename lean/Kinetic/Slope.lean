module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Boltzmann
public import Kinetic.LandauChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem saturated_current {f : Path} {T : ℝ} {D A v : ℝ → ℝ≥0∞} {P : Prop}
    (ht : 0 < T) (h : Slope f T D A P) (hm : Maximal f T D v)
    (hA : ∀ᵐ t ∂volume.restrict (Ioc 0 T), A t = v t ^ 2) : P := by
  have e : total A 0 T = total (fun t => v t ^ 2) 0 T := lintegral_congr_ae hA
  obtain ⟨hd, hv, hmax⟩ := hm.2 0 T le_rfl ht le_rfl
  rw [← e] at hv hmax
  have hg := And.intro (hm.1 T ⟨ht.le, le_rfl⟩) (And.intro hd hv)
  exact (h.2.mp ⟨hg, le_antisymm hmax (h.1 hg)⟩).2
end Kinetic
end
