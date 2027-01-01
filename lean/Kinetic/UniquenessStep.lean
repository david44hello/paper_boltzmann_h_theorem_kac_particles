module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Particles
public import Kinetic.Relative
public import Kinetic.Growth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem smooth_comparison {T C : ℝ} {f g : Path} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc 0 T, Measurable (f t) ∧ ∀ v, 0 ≤ f t v)
    (hg : ∀ t ∈ Icc 0 T, Measurable (g t) ∧ ∀ v, 0 < g t v)
    (h : ℝ → ℝ)
    (hr : ∀ t ∈ Icc 0 T, h t = (∫⁻ v, relativePoint (f t v) (g t v)).toReal ∧
      (∫⁻ v, relativePoint (f t v) (g t v)) < ⊤)
    (hi : IntervalIntegrable h volume 0 T)
    (ineq : ∀ t ∈ Icc 0 T, h t ≤ h 0 + C * ∫ s in (0:ℝ)..t, h s) :
    (∀ t ∈ Icc 0 T, h t ≤ Real.exp (C*t) * h 0) ∧
      (f 0 =ᵐ[volume] g 0 → ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t) := by
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      h t ≤ Real.exp (C*t) * h 0 := by
    have hit : IntervalIntegrable h volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hi).mono_set
        (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
    apply weak_Gronwall ht.1 hC hit
    intro s hs
    exact ineq s ⟨hs.1, hs.2.trans ht.2⟩
  have hzero (t : ℝ) (ht : t ∈ Icc 0 T) :
      h t = 0 ↔ f t =ᵐ[volume] g t := by
    rw [(hr t ht).1, ENNReal.toReal_eq_zero_iff,
      or_iff_left (hr t ht).2.ne]
    exact relative_zero (hf t ht).1 (hg t ht).1 (hf t ht).2 (hg t ht).2
  refine ⟨hbound, ?_⟩
  intro heq t ht
  have hinit : h 0 = 0 := (hzero 0 ⟨le_rfl, hT⟩).mpr heq
  apply (hzero t ht).mp
  apply le_antisymm
  · simpa only [hinit, mul_zero] using hbound t ht
  · rw [(hr t ht).1]
    exact ENNReal.toReal_nonneg

end Kinetic
end
