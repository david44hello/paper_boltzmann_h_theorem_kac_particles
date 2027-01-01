module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricRiesz

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}
variable {P : Lift γ b E T f g m} {U V : Space T} {d e : ℝ → ℝ}
variable {s t : ℝ}

theorem Lift.scalar_ac (P : Lift γ b E T f g m) (hφ : IsTest φ) :
    AbsolutelyContinuousOnInterval (scalar f φ) 0 T :=
  obs_ac P.lo P.hi P.angles P.bound.1 hφ P.initial P.ac

theorem Lift.related_clip (P : Lift γ b E T f g m) (hφ : IsTest φ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Related P (clip hA (P.vector hφ)) (A.indicator (deriv (scalar f φ))) := by
  have hc := P.scalar_ac hφ
  have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le P.bound.1.le).mp
    hc.intervalIntegrable_deriv
  have h' := hc.ae_differentiableAt
  rw [uIcc_of_le P.bound.1.le] at h'
  refine ⟨hd.indicator hA,{φ,0},(finite_singleton _).insert _,?_,?_⟩
  · intro ψ hψ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hψ
    rcases hψ with rfl|rfl
    · exact hφ
    · exact zero_test
  filter_upwards [clip_ae hA (P.vector hφ),P.vector_ae hφ,ae_restrict_of_ae h',
    ae_restrict_mem measurableSet_Ioc] with τ hτ hv hdiff hτ'
  by_cases h : τ ∈ A
  · rw [Set.indicator_of_mem h]
    refine ⟨φ,by simp,(hdiff (Ioc_subset_Icc_self hτ')).hasDerivAt,?_⟩
    filter_upwards [hτ,hv] with z hz h'
    rw [hz,ite_eq_left h,h']
  · rw [Set.indicator_of_notMem h]
    refine ⟨0,by simp,zero_deriv _ _,?_⟩
    filter_upwards [hτ] with z hz
    rw [hz,ite_eq_right h]
    simp [gen,jump,pairTest]

theorem times_restrict (hs : 0 ≤ s) (ht : t ≤ T) :
    (times T).restrict (Ioc s t) = volume.restrict (Ioc s t) := by
  rw [times,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc hs ht)]

theorem Lift.increment (P : Lift γ b E T f g m) (hφ : IsTest φ)
    {H : Space T} (hH : ∀ U d, Related P U d → inner ℝ H U = ∫ r, d r ∂times T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    (∫ r in Ioc s t, ∫ z, H (r,z) * gen (power γ b) g m φ (r,z) ∂collisionLaw) =
      obs φ (g t) - obs φ (g s) := by
  have he := hH _ _ (P.related_clip hφ (measurableSet_Ioc (a := s) (b := t)))
  rw [clip_inner,integral_indicator measurableSet_Ioc,times_restrict hs ht] at he
  have hc := (P.scalar_ac hφ).mono (c := s) (d := t)
    (by rw [uIcc_of_le hst.le,uIcc_of_le P.bound.1.le]; exact Icc_subset_Icc hs ht)
  have hh := hc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst.le] at hh
  rw [hh] at he
  have eq (τ : ℝ) (h : τ ∈ Icc 0 T) : scalar f φ τ = obs φ (g τ) :=
    integral_congr_ae (Radial.velocity_congr (P.agrees τ h) φ)
  rw [eq t ⟨hs.trans hst.le,ht⟩,eq s ⟨hs,hst.le.trans ht⟩] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
    (P.vector_ae hφ)] with r hr
  apply integral_congr_ae
  filter_upwards [hr] with z hz
  rw [hz]

end Transport

end Kinetic
end
