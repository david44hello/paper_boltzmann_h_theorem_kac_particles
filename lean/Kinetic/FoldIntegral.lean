module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AngularNull

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


set_option maxHeartbeats 800000

def front : Set Collision := {z | impact z ≤ Real.pi/2}
theorem front_meas : MeasurableSet front := measurableSet_le impact_meas measurable_const

theorem reverse_front {z : Collision} (h : goodAngle (impact z)) :
    reverseOut z ∈ front ↔ z ∉ front := by
  change impact (reverseOut z) ≤ Real.pi/2 ↔ ¬impact z ≤ Real.pi/2
  rw [impact_reverse,not_le]
  constructor
  · intro hl
    exact lt_of_le_of_ne (by linarith) (Ne.symm h.2)
  · intro hl
    linarith

def mirror : Collision ≃ᵐ Collision where
  toFun := reverseOut
  invFun := reverseOut
  left_inv := reverseOut_twice
  right_inv := reverseOut_twice
  measurable_toFun := reverseOut_preserving.measurable
  measurable_invFun := reverseOut_preserving.measurable

def merge {E : Type*} [AddZeroClass E] (g : Collision → E) (z : Collision) :=
  if impact z ≤ Real.pi/2 then g z + g (reverseOut z) else 0

theorem merge_eq {E : Type*} [AddZeroClass E] (g : Collision → E) :
    merge g = fun z => front.indicator g z + front.indicator (g ∘ reverseOut) z := by
  funext z
  by_cases h : impact z ≤ Real.pi / 2 <;> simp [merge,front,Set.indicator,h]

theorem reverse_indicator {E : Type*} [Zero E] (g : Collision → E) :
    (front.indicator (g ∘ reverseOut)) ∘ reverseOut =ᵐ[collisionLaw] frontᶜ.indicator g := by
  filter_upwards [impact_regular] with z hz
  by_cases h : z ∈ front
  · rw [Function.comp_apply,indicator_of_notMem (mt (reverse_front hz).mp (not_not.mpr h)),
      indicator_of_notMem (show z ∉ frontᶜ from fun hn => hn h)]
  · rw [Function.comp_apply, indicator_of_mem ((reverse_front hz).mpr h),
      indicator_of_mem (show z ∈ frontᶜ from h),Function.comp_apply,reverseOut_twice]

theorem lintegral_merge {g : Collision → ℝ≥0∞} (hm : Measurable g) :
    (∫⁻ z, merge g z ∂collisionLaw) = ∫⁻ z, g z ∂collisionLaw := by
  have hr := (hm.comp reverseOut_preserving.measurable).indicator front_meas
  have he : (∫⁻ z, front.indicator (g ∘ reverseOut) z ∂collisionLaw) =
      ∫⁻ z, frontᶜ.indicator g z ∂collisionLaw :=
    (reverseOut_preserving.lintegral_comp hr).symm.trans (lintegral_congr_ae (reverse_indicator g))
  rw [merge_eq,lintegral_add_left (hm.indicator front_meas),he,lintegral_indicator front_meas,
    lintegral_indicator front_meas.compl]
  exact lintegral_add_compl _ front_meas

theorem integral_merge {g : Collision → ℝ} (hi : Integrable g collisionLaw) :
    Integrable (merge g) collisionLaw ∧
      (∫ z, merge g z ∂collisionLaw) = ∫ z, g z ∂collisionLaw := by
  have hr := (reverseOut_preserving.integrable_comp_of_integrable hi).indicator front_meas
  have hp : MeasurePreserving mirror collisionLaw collisionLaw := reverseOut_preserving
  have he : (∫ z, front.indicator (g ∘ reverseOut) z ∂collisionLaw) =
      ∫ z, frontᶜ.indicator g z ∂collisionLaw :=
    (hp.integral_comp' _).symm.trans (integral_congr_ae (reverse_indicator g))
  rw [merge_eq]
  refine ⟨(hi.indicator front_meas).add hr, ?_⟩
  rw [integral_add (hi.indicator front_meas) hr,he,integral_indicator front_meas,
    integral_indicator front_meas.compl]
  exact integral_add_compl front_meas hi

def mergeFlux (U : Flux) : Flux := fun τ => merge (U τ)

theorem merge_measurable {U : Flux} (hu : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (mergeFlux U)) := by
  have he : Measurable (fun p : ℝ × Collision => (p.1,reverseOut p.2)) :=
    measurable_fst.prodMk (reverseOut_preserving.measurable.comp measurable_snd)
  have hf : MeasurableSet {p : ℝ × Collision | impact p.2 ≤ Real.pi / 2} :=
    measurable_snd front_meas
  exact Measurable.ite hf (hu.add (hu.comp he)) measurable_const

theorem merge_pairing (U : Flux) (τ : ℝ) {J : Collision → ℝ}
    (he : ∀ z, J (reverseOut z) = J z) :
    (fun z => mergeFlux U τ z * J z) = merge (fun z => U τ z * J z) := by
  funext z
  simp only [mergeFlux,merge,he,ite_mul,add_mul,zero_mul]

end Kinetic
end
