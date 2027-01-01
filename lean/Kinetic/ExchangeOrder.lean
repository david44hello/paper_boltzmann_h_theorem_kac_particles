module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

section
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} {κ : Measure C} {ρ : Measure D}
    [SFinite μ] [SFinite ν] [SFinite κ] [SFinite ρ]

theorem swap_last_integrable {g : (A × B) × C → ℝ}
    (h : Integrable g ((μ.prod ν).prod κ)) :
    Integrable (fun p : (A × C) × B => g ((p.1.1,p.2),p.1.2)) ((μ.prod κ).prod ν) ∧
    (∫ p : (A × C) × B, g ((p.1.1,p.2),p.1.2) ∂(μ.prod κ).prod ν) =
      ∫ p, g p ∂(μ.prod ν).prod κ := by
  let e₁ : (A × C) × B ≃ᵐ A × C × B := MeasurableEquiv.prodAssoc
  let e₂ : A × C × B ≃ᵐ A × B × C :=
    (MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm
  let e₃ : A × B × C ≃ᵐ (A × B) × C := MeasurableEquiv.prodAssoc.symm
  have h₁ : MeasurePreserving e₁ ((μ.prod κ).prod ν) (μ.prod (κ.prod ν)) :=
    measurePreserving_prodAssoc _ _ _
  have h₂ : MeasurePreserving e₂ (μ.prod (κ.prod ν)) (μ.prod (ν.prod κ)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have h₃ : MeasurePreserving e₃ (μ.prod (ν.prod κ)) ((μ.prod ν).prod κ) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have h₄ : MeasurePreserving ((e₁.trans e₂).trans e₃)
      ((μ.prod κ).prod ν) ((μ.prod ν).prod κ) := h₃.comp (h₂.comp h₁)
  exact ⟨h₄.integrable_comp_of_integrable h,h₄.integral_comp' g⟩

theorem integrate_swap_last {g : (A × B) × C → ℝ}
    (h : Integrable g ((μ.prod ν).prod κ)) :
    Integrable (fun p : A × C => ∫ b, g ((p.1,b),p.2) ∂ν) (μ.prod κ) ∧
    (∫ p : A × C, ∫ b, g ((p.1,b),p.2) ∂ν ∂μ.prod κ) =
      ∫ p, g p ∂(μ.prod ν).prod κ := by
  obtain ⟨hi,he⟩ := swap_last_integrable h
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans he⟩

theorem integrate_two_before_velocity {g : ((A × B) × C) × D → ℝ}
    (h : Integrable g (((μ.prod ν).prod κ).prod ρ)) :
    Integrable (fun p : A × D => ∫ b, ∫ c, g (((p.1,b),c),p.2) ∂κ ∂ν) (μ.prod ρ) ∧
    (∫ p : A × D, ∫ b, ∫ c, g (((p.1,b),c),p.2) ∂κ ∂ν ∂μ.prod ρ) =
      ∫ p, g p ∂((μ.prod ν).prod κ).prod ρ := by
  obtain ⟨hi,he⟩ := integrate_swap_last h
  obtain ⟨hj,hf⟩ := integrate_swap_last hi
  exact ⟨hj,hf.trans he⟩

end

end Kinetic
end
