module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Consequences
public import Kinetic.Hard
public import Kinetic.UniquenessStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev Axis3 := Fin 3

theorem comparison_from_integral {γ T C : ℝ} {K : Dynamics} {f g : Path}
    (ht : 0 < T) (hc : 0 ≤ C) (hf : Sol γ K f T)
    (hg : ∀ t ∈ Icc 0 T, Measurable (g t) ∧ ∀ v, 0 < g t v)
    (hr : ∀ t ∈ Icc 0 T, rel (f t) (g t) < ⊤)
    (hi : IntervalIntegrable (fun t => (rel (f t) (g t)).toReal) volume 0 T)
    (ineq : ∀ t ∈ Icc 0 T, (rel (f t) (g t)).toReal ≤ (rel (f 0) (g 0)).toReal +
      C * ∫ s in (0:ℝ)..t, (rel (f s) (g s)).toReal) :
    Controls C T f g ∧ (f 0 =ᵐ[volume] g 0 → ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t) := by
  have energyBound : EnergyBound f T := by cases K <;> exact hf.1
  have regular : ∀ t ∈ Icc 0 T, Measurable (f t) ∧ ∀ v, 0 ≤ f t v := fun t h =>
    ⟨(energyBound.2.2.1 t h).1, (energyBound.2.2.1 t h).2.1⟩
  obtain ⟨bound, eq⟩ := smooth_comparison ht.le hc regular hg
    (fun t => (rel (f t) (g t)).toReal) (fun t h => ⟨rfl, hr t h⟩) hi ineq
  exact ⟨fun t h => ⟨hr t h, bound t h⟩, eq⟩
end Kinetic
end
