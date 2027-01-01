module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauReduction
public import Kinetic.AngularSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def pairBudget (f : Path) (p : ℝ × Pair) := (1 + ‖p.2.2‖^2) * binaryDensity (f p.1) p.2

theorem interval_good {s t T : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    ∀ᵐ p ∂(volume.restrict (Ioc s t)).prod (volume : Measure Pair), p.1 ∈ Icc 0 T := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  exact ⟨hs.trans hp.1.le,hp.2.trans ht⟩

theorem pairBudget_integrable {f : Path} {T s t : ℝ} (hf : EnergyBound f T)
    (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (pairBudget f) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨M,hM⟩ := hf.2.2.2
  have hm : Measurable (pairBudget f) :=
    (show Measurable (fun p : ℝ × Pair => 1 + ‖p.2.2‖^2) by fun_prop).mul
      (binary_family hf.2.1)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_)
      (show (∫⁻ _τ in Ioc s t, ENNReal.ofReal (5*M^2)) < ⊤ by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hh : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    exact binary_moment_bound (hf.2.2.1 _ hh) (hM τ hh)
  · filter_upwards [interval_good hs ht] with p hp
    exact mul_nonneg (by positivity : 0 ≤ 1 + ‖p.2.2‖^2)
      (binary_nonneg (hf.2.2.1 _ hp).2.1 p.2)

end Kinetic
end
