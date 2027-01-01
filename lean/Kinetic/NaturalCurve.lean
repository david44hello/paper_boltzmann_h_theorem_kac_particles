module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Current
public import Kinetic.Chain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem cross_natural (B : Kernel) (T : ℝ) (f : Path) (h : HSolB B f T)
    (hm : Measurable (Function.uncurry (naturalFlux B f)))
    (hs : total (fun t => productionB B (f t) ^ (1/2 : ℝ)) 0 T < ⊤)
    (hp : total (fun t => (productionB B (f t) * productionB B (f t)) ^ (1/2 : ℝ)) 0 T < ⊤) :
    CurveB B f (naturalFlux B f) T ∧ CrossFinite B f (naturalFlux B f) T := by
  have ha (t : ℝ) (ht : t ∈ Ioc 0 T) :
      actionB B (f t) (naturalFlux B f t) = productionB B (f t) :=
    action_naturalFlux B f t (h.1.2.2.1 t ⟨ht.1.le, ht.2⟩).2.1
  refine ⟨⟨h.1, hm, ?_, h.2.2.2⟩, ?_⟩
  · refine lt_of_eq_of_lt ?_ hs
    unfold total
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [ha t ht]
  · unfold CrossFinite actionPath
    refine lt_of_eq_of_lt ?_ hp
    unfold total
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [ha t ht]

end Kinetic
end
