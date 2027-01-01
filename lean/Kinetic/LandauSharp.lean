module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GradientTests
public import Kinetic.LandauEquality

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem gradient_of_finite_production {γ T : ℝ} {f : Path} (hf : EnergyBound f T)
    (hd : total (productionL γ ∘ f) 0 T < ⊤) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (selectedPath f t) := by
  let G := selectedPath f
  have hm : Measurable (Function.uncurry G) := selected_measurable hf.2.1
  have hz := gradient_consequence (γ := γ) (f := f) hd
    (measurable_section_zero (F := fun t => binaryDensity (f t)) hm (binary_family hf.2.1))
    (fun _ ht => ht.2.1)
  obtain ⟨K,hK,hsub,hnh,hcover⟩ := offAxis_exhaustion
  have hi n := gradient_consequence (γ := γ) (f := f) hd
    (measurable_section_integrable hm (hK n))
    (fun _ ht => ht.1.integrableOn_compact_subset (hsub n) (hK n))
  have hj : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (binaryDensity (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact binary_integrable (hf.2.2.1 t (Ioc_subset_Icc_self ht)).2.2.1
  have hu (n : ℕ) := joint_compact_tests (hK n) hj (hi n)
    (fun φ hp hs i => gradient_consequence (γ := γ) (f := f) hd
      (measurable_testsGradient hf.2.1 hm hp i)
      (fun _ ht => ht.2.2 φ hp ((hK n).of_isClosed_subset (isClosed_tsupport φ) hs)
        (hs.trans (hsub n)) i))
  filter_upwards [hz,ae_all_iff.mpr hi,ae_all_iff.mpr (fun n => ae_all_iff.mpr (hu n))]
    with t ht hi' hu'
  refine ⟨?_,ht,?_⟩
  · intro z h
    obtain ⟨n,hn⟩ := hnh z h
    exact ⟨K n, mem_nhdsWithin_of_mem_nhds hn, hi' n⟩
  · intro φ hp hc hs i
    obtain ⟨n,hn⟩ := hcover (tsupport φ) hc hs
    exact hu' n i φ hp hn

/-- Theorem 4.1(b) follows from (a), with the equality case valid for the
original current up to almost-everywhere equality. -/
theorem landau_sharp_of_chain {γ T : ℝ} (ht : 0 < T) (chain : ChainRuleL γ T) :
    SharpL γ T := by
  intro f V h h0
  let D := productionL γ ∘ f
  let A := curveCostL γ f V
  have finiteCase (hd : total D 0 T < ⊤) (ha : total A 0 T < ⊤) :=
    landau_finite_slope ht chain h h0 hd ha (gradient_of_finite_production h.1 hd)
  refine ⟨fun good => (finiteCase good.2.1 good.2.2).2.1, ?_⟩
  constructor
  · rintro ⟨⟨_, hd, ha⟩, he⟩
    exact ⟨hd, (finiteCase hd ha).2.2.mp he⟩
  · rintro ⟨hd,hc⟩
    have ha : total A 0 T < ⊤ := (canonical_cost hc).trans_lt hd
    have hh := finiteCase hd ha
    exact ⟨⟨hh.1,hd,ha⟩,hh.2.2.mpr hc⟩

end Kinetic
end
