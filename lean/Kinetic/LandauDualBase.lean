module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauLinear
public import Kinetic.LandauTestLimit
public import Kinetic.LandauQuotient

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic



/-- Exchange against an angular derivative when a rotation-invariant density
controls the action of the current and its smoothing lies below the logarithm's argument. -/
theorem radial_exchange {a δ C M : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    {B H G U : Pair → ℝ} {L : Density}
    (hi : Integrable B) (hm : Measurable B) (hp : ∀ z, 0 ≤ B z) (hr : rotationInvariant B)
    (hH : Measurable H) (hq : ∀ z, 0 < H z) (hle : ∀ z, pairSmoothed δ B z ≤ H z)
    (hU : Measurable U) (hA : scalarAction a B U < ⊤)
    (hj : Integrable (fun z => U z * arcWeight z))
    (hC : 0 ≤ C) (hL : Measurable L) (hb : ∀ v, |L v| ≤ C * velocityLog v)
    (hlog : ∀ z, Real.log (H z) = pairProfile L z)
    (hG : Measurable G) (hD : scalarAction (-a) H G < ⊤)
    (i : Fin 3) (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hder : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t)
    (hmv : ∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖)
    (ht : ∀ z, HasDerivAt (fun t => H (turn (R t) z)) (G z) 0)
    (hM : 0 ≤ M) (hbound : ∀ t, 0 < t →
      rotD (R t) (radialPower a) H ≤ ENNReal.ofReal (M*t^2)) :
    pairAdjoint δ L U i = scalarIntegral H G (Function.uncurry (smoothFlux δ U)) := by
  obtain ⟨hfin,_,hlim⟩ := testAgainst_limit hd hd' hC hL hb i R hR hder hmv hU hj
  have hAs := (landau_action_smoothing ha hu hd hi hm hp hr.even hU hA).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)
  have hlim' := rotation_quotient_limit (smoothPair_meas hm δ) (smoothPair_nonneg hp hd)
    (hr.smoothed δ) hH hq hle (smoothFlux_meas hU δ) hG hAs hD hR ht hM hbound
  refine tendsto_nhds_unique (hlim.congr' ?_) hlim'
  filter_upwards with n
  exact congrArg (fun x => x / reciprocalWidth n)
    (exchange_finite_action (radialPower_weight a) ha hu hd hi hm hp hr.even hH hq hle
      ((hbound _ (reciprocalWidth_pos n)).trans_lt ENNReal.ofReal_lt_top)
      hU ((hr.action _ _ _).trans_lt hA) hC hL hb hlog hj (hfin n))

def radialFloor (η : ℝ) (z : Pair) :=
  (η * ((1 + (‖z.1‖ + ‖z.2‖)^2)⁻¹ ^ 5))^2

theorem radialFloor_properties {η : ℝ} (he : 0 < η) {f : Density} (hf : Admissible f) :
    Integrable (radialFloor η) ∧ Measurable (radialFloor η) ∧
    (∀ z, 0 < radialFloor η z) ∧ rotationInvariant (radialFloor η) ∧
    ∀ z, radialFloor η z ≤ binaryDensity (perturb η f heavyTail) z := by
  have hp (z) : 0 < radialFloor η z := by unfold radialFloor; positivity
  have hm : Measurable (radialFloor η) := by unfold radialFloor; fun_prop
  have hl (z : Pair) : radialFloor η z ≤ binaryDensity (perturb η f heavyTail) z := by
    let m := η * ((1 + (‖z.1‖ + ‖z.2‖)^2)⁻¹ ^ 5)
    have hm' : 0 ≤ m := by unfold m; positivity
    have hh (v : Vel) (hv : ‖v‖ ≤ ‖z.1‖ + ‖z.2‖) : m ≤ perturb η f heavyTail v := by
      refine le_trans ?_ (le_add_of_nonneg_left (hf.2.1 v))
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 5) he.le
      exact inv_anti₀ (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hv 2))
    obtain ⟨h₁,h₂⟩ := shifted_velocities_le z (l := z.2) rfl
    rw [radialFloor,sq]
    exact mul_le_mul (hh _ h₁) (hh _ h₂) hm' (hm'.trans (hh _ h₁))
  refine ⟨?_,hm,hp,?_,hl⟩
  · refine (binary_integrable (perturb_admissible hf heavyTail_admissible he.le).2.2.1).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hp z).le]
    exact hl z
  · intro R z
    simp only [radialFloor,turn,LinearIsometryEquiv.norm_map]

theorem smooth_pair_mono {B F : Pair → ℝ} (hi : Integrable B) (hf : Integrable F)
    (h : ∀ z, B z ≤ F z) {δ : ℝ} (hd : 0 < δ) (z : Pair) :
    pairSmoothed δ B z ≤ pairSmoothed δ F z :=
  integral_mono (pair_integrable hi hd z.1 z.2 false) (pair_integrable hf hd z.1 z.2 false)
    (fun y => mul_le_mul_of_nonneg_left (h y) (smoothWeight_pos hd _ _ y).le)

end Kinetic
end
