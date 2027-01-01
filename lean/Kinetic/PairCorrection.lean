module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem correction_measurable {U : Pair → ℝ} (hu : Measurable U) (δ : ℝ) :
    Measurable (evenCorrection δ U) := by
  have hn : Measurable (fun z : Pair => (z.1,-z.2)) :=
    measurable_fst.prodMk measurable_snd.neg
  have hs := smoothFlux_meas hu δ
  have hh := smoothPair_meas hu δ
  exact ((hs.add (hs.comp hn)).div_const 2).sub ((hh.add (hh.comp hn)).div_const 2)

theorem rotation_pairing_correction {δ : ℝ} (hd : 0 < δ) {U : Pair → ℝ} (hm : Measurable U)
    (hi : Integrable U) (ho : Integrable (outerFlux δ U))
    (hs : ∀ c k, Integrable (smallIntegrand δ U c k))
    (R : Vel ≃ₗᵢ[ℝ] Vel) {L : Pair → ℝ} (hl : Measurable L) (he : evenPair L)
    (h₁ : Integrable (fun z : Pair => smoothFlux δ U z.1 z.2 * (L (turn R z) - L z)))
    (h₂ : Integrable (fun z : Pair => pairSmoothed δ U z * (L (turn R z) - L z))) :
    (∫ z : Pair, smoothFlux δ U z.1 z.2 * (L (turn R z) - L z)) =
      ∫ z : Pair, pairSmoothed δ U z * (L (turn R z) - L z) := by
  let D (z : Pair) := smoothFlux δ U z.1 z.2 * (L (turn R z) - L z) -
    pairSmoothed δ U z * (L (turn R z) - L z)
  let F (z : Pair) := 2 * evenCorrection δ U z * L z
  have hF : Measurable F := ((correction_measurable hm δ).const_mul 2).mul hl
  have hD : Integrable D := h₁.sub h₂
  have hD' : Integrable (fun z : Pair => D (z.1,-z.2)) :=
    (turn_preserves (LinearIsometryEquiv.neg ℝ)).integrable_comp_of_integrable hD
  have hev : ∀ c k, L (c,-k) = L (c,k) := he
  have hx : (fun z : Pair => F (turn R z) - F z) =
      fun z => D z + D (z.1,-z.2) := by
    funext z
    unfold F
    rw [correction_rotates hd hi ho hs R]
    simp only [D,evenCorrection,reflectedSmooth,pairSmoothed,turn,map_neg,hev]
    ring
  have hj : Integrable (fun z : Pair => F (turn R z) - F z) := by
    rw [hx]
    exact hD.add hD'
  have h := rotation_difference_zero R hF hj
  rw [hx, integral_add hD hD', pair_reflection] at h
  rw [← sub_eq_zero, ← integral_sub h₁ h₂]
  change (∫ z, D z) = 0
  linarith only [h]

end Kinetic
end
