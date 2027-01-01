module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnDual
public import Kinetic.AngularNull

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


namespace TurnSystem

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

theorem flow_test_integrable (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {φ : Density} (hφ : IsTest φ) :
    Integrable (S.testFlow φ) (testMeasure ν s t) := by
  have hi := S.integrable_weight ha hu hb h hw hs ht
  obtain ⟨M,hM,h₁,h₂⟩ := compact_test_bound hφ
  exact (hi.norm.const_mul M).mono' (S.flow_measurable hφ.1.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ (S.test_bound hφ.1 hM h₁ h₂))

variable {μ : Measure ℝ} [SFinite μ] (P : TurnSystem Spin (spinLaw μ) a B)

def preservesAt (U : Flux) (τ : ℝ) : Prop :=
  ∀ J : Collision → ℝ, Measurable J → (∀ z, J (reverseOut z) = J z) →
    Integrable (fun z => U τ z * J z) collisionLaw →
    Integrable (fun p : Spin × Pair => P.U (τ,p.1) p.2 * J (spinCollision p))
      ((spinLaw μ).prod volume) ∧
    (∫ p : Spin × Pair, P.U (τ,p.1) p.2 * J (spinCollision p) ∂(spinLaw μ).prod volume) =
      ∫ z, U τ z * J z ∂collisionLaw

theorem continuity_of_transfer (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : P.compares f U b T)
    (hr : P.R = spin) (hx : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ) :
    P.continuity f T := by
  intro s t hs hst ht φ hφ
  letI := collision_sigma_finite
  obtain ⟨hi,he⟩ := h.2.2.2 s t hs hst ht φ hφ
  have hj := P.flow_test_integrable ha hu hb h hw hs ht hφ
  unfold testMeasure at hj ⊢
  rw [he,integral_prod _ hj,integral_prod _ hj.integral_prod_left]
  congr 1
  have hm : Measurable (jump φ) := by
    have hφm := hφ.1.continuous.measurable
    unfold Density at φ
    unfold jump pairTest
    fun_prop
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs ht) hx] with τ hiτ hxτ
  obtain ⟨hJ,hEq⟩ := hxτ _ hm (jump_reverse φ) hiτ
  rw [← hEq,integral_prod _ hJ]
  simp only [testFlow,hr,spin_jump,testDifference]

theorem work_of_transfer (hf : EnergyBound f T)
    (hr : P.R = spin) (hx : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ) :
    P.workIdentity f U T := by
  filter_upwards [hx, ae_restrict_mem measurableSet_Ioc] with τ hxτ ht
  intro hi
  let J (z : Collision) := Real.log (outgoing (f τ) z / incoming (f τ) z)
  have hm : Measurable J := by
    have hg := (hf.2.2.1 τ ⟨ht.1.le,ht.2⟩).1
    obtain ⟨_,hi',ho'⟩ := joint_inputs (γ := 0) (b := fun _ => 1) measurable_const hf.2.1
    have hk : Measurable (fun z : Collision => (τ,z)) := by fun_prop
    exact ((ho'.comp hk).div (hi'.comp hk)).log
  have hrev (z) : J (reverseOut z) = J z := by
    unfold J
    rw [outgoing_reverse]
    rfl
  obtain ⟨hJ,hEq⟩ := hxτ J hm hrev hi
  change _ = (∫ z, U τ z * J z ∂collisionLaw) / 4
  rw [← hEq,integral_prod _ hJ]
  simp only [J,L,rotationWork,rotationPairing,hr,spin_outgoing,binaryDensity,turn]
  rfl

end TurnSystem

end Kinetic
end
