module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialDefect

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def evenCorrection (δ : ℝ) (U : Pair → ℝ) (z : Pair) : ℝ :=
  (smoothFlux δ U z.1 z.2 + smoothFlux δ U z.1 (-z.2)) / 2 -
    reflectedSmooth δ U z.1 z.2

theorem reflected_split {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hi : Integrable U)
    (ho : Integrable (outerFlux δ U)) (c k : Vel) :
    reflectedSmooth δ (innerFlux δ U) c k =
      reflectedSmooth δ U c k - reflectedSmooth δ (outerFlux δ U) c k := by
  obtain ⟨h₁,e₁⟩ := reflected_integral hd hi c k
  obtain ⟨h₂,e₂⟩ := reflected_integral hd ho c k
  rw [← e₁,← e₂, ← (reflected_integral hd (inner_integrable hi δ) c k).2, ← integral_sub h₁ h₂]
  exact integral_congr_ae (ae_of_all _ (fun z => mul_sub _ _ _))

theorem smallFlux_even (δ : ℝ) (U : Pair → ℝ) (c k : Vel) :
    smallFlux δ U c (-k) = smallFlux δ U c k := by
  simp only [smallFlux,smallIntegrand,crossArg,gRel,inner_neg_left,neg_div,Real.cosh_neg,norm_neg]

theorem correction_formula {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hi : Integrable U)
    (ho : Integrable (outerFlux δ U)) (z : Pair)
    (hs : Integrable (smallIntegrand δ U z.1 z.2)) :
    evenCorrection δ U z = (∫ x, radialDefect δ U z.1 z.2 x) -
      gRel δ z.2 * ∫ x, damping δ z.1 x * innerFlux δ U x := by
  have hh (c k) : smoothFlux δ U c k =
      smoothPair δ (outerFlux δ U) c k + smallFlux δ U c k := rfl
  rw [defect_integral hd hi _ _ hs, reflected_split hd hi ho, evenCorrection, hh, hh,
    smallFlux_even]
  unfold reflectedSmooth
  ring

theorem correction_rotates {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hi : Integrable U)
    (ho : Integrable (outerFlux δ U))
    (hs : ∀ c k, Integrable (smallIntegrand δ U c k))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) :
    evenCorrection δ U (turn R z) = evenCorrection δ U z := by
  rw [correction_formula hd hi ho _ (hs _ _),correction_formula hd hi ho _ (hs _ _)]
  simp only [turn, radialDefect_invariant hd, gRel, R.norm_map]

end Kinetic
end
