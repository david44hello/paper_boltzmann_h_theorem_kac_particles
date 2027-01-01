module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.DirectionMap

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem unit_drop_law {e : Vel} (he : ‖e‖ = 1) :
    MeasurePreserving (fun σ : Direction => halfDrop e σ.val) sphereLaw
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hm : Measurable (fun σ : Direction => halfDrop e σ.val) :=
    (halfDrop_meas _).comp measurable_subtypeVal
  refine ⟨hm,?_⟩
  ext s hs
  have h := sphere_drop he (show Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) from
    measurable_one.indicator hs)
  rw [← lintegral_map (measurable_one.indicator hs) hm, lintegral_indicator_one hs,
    lintegral_indicator_one hs] at h
  exact h

def goodAngle (θ : ℝ) : Prop := θ ∈ Ioo 0 Real.pi ∧ θ ≠ Real.pi/2

theorem angle_regular {k : Vel} (hk : k ≠ 0) :
    ∀ᵐ σ ∂sphereLaw, goodAngle (angle k σ) := by
  have hq : ∀ᵐ p ∂volume.restrict (Ioo (0:ℝ) 1), p ∈ Ioo (0:ℝ) 1 ∧ p ≠ 1/2 :=
    (ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae (by simp [ae_iff]))
  filter_upwards [(unit_drop_law (unitVel_norm k)).quasiMeasurePreserving.ae hq] with σ hs
  have he : angle k σ = deflectionAngle (halfDrop (unitVel k) σ.val) := by
    rw [← angle_unit hk, angle,unitVel_norm,div_one,deflectionAngle,halfDrop]
    congr 1
    ring
  rw [he]
  refine ⟨deflectionAngle_mem hs.1,fun h => hs.2 ?_⟩
  rw [deflectionAngle,Real.arccos_eq_pi_div_two] at h
  linarith

theorem impact_good_meas : MeasurableSet {z : Collision | goodAngle (impact z)} := by
  have hm : MeasurableSet {θ : ℝ | goodAngle θ} :=
    (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) Real.pi)).inter
      (measurableSet_singleton (Real.pi/2)).compl
  exact impact_meas hm

theorem impact_regular : ∀ᵐ z ∂collisionLaw, goodAngle (impact z) := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hn : ∀ᵐ z : Pair, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae
    (show ∀ᵐ k : Vel, k ≠ 0 by simp [ae_iff])
  unfold impact
  have ha : ∀ᵐ z : Pair, ∀ᵐ σ ∂sphereLaw, goodAngle (angle z.2 σ) := by
    filter_upwards [hn] with z hz
    exact angle_regular (k := z.2) hz
  exact (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure Pair)) (ν := sphereLaw)
    (p := fun z : Collision => goodAngle (angle z.1.2 z.2)) impact_good_meas).mpr ha

def reverseOut (z : Collision) : Collision :=
  (z.1,dirMap (LinearIsometryEquiv.neg ℝ) z.2)

theorem reverseOut_preserving : MeasurePreserving reverseOut collisionLaw collisionLaw :=
  by
    letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
    exact (MeasurePreserving.id (volume : Measure Pair)).prod
      (direction_preserving (LinearIsometryEquiv.neg ℝ))

theorem reverseOut_twice (z : Collision) : reverseOut (reverseOut z) = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact neg_neg z.2.val

theorem impact_reverse (z : Collision) : impact (reverseOut z) = Real.pi - impact z := by
  change Real.arccos (inner ℝ z.1.2 (-z.2.val) / ‖z.1.2‖) = _
  rw [inner_neg_right,neg_div,Real.arccos_neg]
  rfl

theorem outgoing_reverse (f : Density) (z : Collision) :
    outgoing f (reverseOut z) = outgoing f z := by
  change pairValue f z.1.1 (‖z.1.2‖ • (-z.2.val)) = _
  simp [outgoing,pairValue,sub_eq_add_neg,mul_comm]

theorem jump_reverse (φ : Density) (z : Collision) :
    jump φ (reverseOut z) = jump φ z := by
  change pairTest φ z.1.1 (‖z.1.2‖ • (-z.2.val)) - pairTest φ z.1.1 z.1.2 = _
  simp [jump,pairTest,sub_eq_add_neg,add_comm]

end Kinetic
end
