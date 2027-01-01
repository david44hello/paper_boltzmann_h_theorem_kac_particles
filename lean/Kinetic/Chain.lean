module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Current

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem work_naturalFlux (B : Kernel) (f : Path) {s t : ℝ}
    (hB : ∀ z, 0 ≤ rateAt B z)
    (hf : ∀ τ ∈ Ioc s t, ∀ v, 0 ≤ f τ v) :
    workB f (naturalFlux B f) s t = total (productionB B ∘ f) s t ∧
    workB f (-naturalFlux B f) s t = 0 := by
  have hw (τ) (hτ : τ ∈ Ioc s t) (z : Collision) :=
    natural_work (rateAt B z) (incoming (f τ) z) (outgoing (f τ) z) (hB z)
      (mul_nonneg (hf τ hτ _) (hf τ hτ _)) (mul_nonneg (hf τ hτ _) (hf τ hτ _))
  constructor
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simp only [Function.comp_apply, productionB]
    congr 1
    exact lintegral_congr fun z => (hw τ hτ z).1
  · unfold workB total
    rw [← lintegral_zero (μ := (volume.restrict (Ioc s t) : Measure ℝ))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hz : (fun z => logWork ((-naturalFlux B f) τ z) (incoming (f τ) z)
        (outgoing (f τ) z)) = fun _ => 0 := funext fun z => (hw τ hτ z).2
    rw [hz, lintegral_zero, ENNReal.zero_div]

theorem balance_of_chainIdentity (B : Kernel) (f : Path) (T : ℝ)
    (hB : ∀ z, 0 ≤ rateAt B z) (hf : EnergyBound f T)
    (h : ChainIdentity f (naturalFlux B f) T) : Balance f (productionB B ∘ f) T := by
  refine ⟨h.1, ?_⟩
  intro s t hs hst ht
  rcases hst.eq_or_lt with he|he
  · subst t
    simp [total]
  obtain ⟨hw, hn⟩ := work_naturalFlux B f (s := s) (t := t) hB
    fun τ hτ => (hf.2.2.1 τ ⟨hs.trans hτ.1.le, hτ.2.trans ht⟩).2.1
  obtain ⟨p, _, e⟩ := h.2 s t hs he ht
  rw [hw] at p e
  rw [hn, ENNReal.toReal_zero] at e
  exact ⟨p, by linarith⟩

end Kinetic
end
