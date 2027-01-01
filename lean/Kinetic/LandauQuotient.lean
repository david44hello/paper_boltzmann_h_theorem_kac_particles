module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauWidth
public import Kinetic.PairLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def rotationInvariant (F : Pair → ℝ) := ∀ R : Vel ≃ₗᵢ[ℝ] Vel, ∀ z, F (turn R z) = F z

theorem rotationInvariant.even {F : Pair → ℝ} (h : rotationInvariant F) : evenPair F :=
  fun c k => h (LinearIsometryEquiv.neg ℝ) (c,k)

theorem rotationInvariant.smoothed {F : Pair → ℝ} (h : rotationInvariant F) (δ : ℝ) :
    rotationInvariant (pairSmoothed δ F) := by
  intro R z
  change smoothPair δ F z.1 (R z.2) = smoothPair δ F z.1 z.2
  rw [smoothing_turn]
  simp_rw [h R]

theorem rotationInvariant.action {F : Pair → ℝ} (h : rotationInvariant F)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (a : ℝ) (U : Pair → ℝ) :
    rotA R (radialPower a) F U = scalarAction a F U := by
  simp only [scalarAction,rotA,h R,h (LinearIsometryEquiv.refl ℝ Vel)]

theorem rotationInvariant.field {F : Pair → ℝ} (h : rotationInvariant F)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (a : ℝ) (U : Pair → ℝ) (z : Pair) :
    actionField R (radialPower a) F U z = scalarField a F U z := by
  simp only [scalarField,actionField,actionDensity,localMean,h R,h (LinearIsometryEquiv.refl ℝ Vel)]

theorem log_rotation_limit {H G U : Pair → ℝ} (hp : ∀ z, 0 < H z)
    {R : ℝ → Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ v, R 0 v = v)
    (hd : ∀ z, HasDerivAt (fun t => H (turn (R t) z)) (G z) 0) (z : Pair) :
    Tendsto (fun n => rotationPairing (R (reciprocalWidth n)) H U z / reciprocalWidth n)
      atTop (𝓝 (scalarWork H G U z)) := by
  have he : turn (R 0) z = z := by simp [turn,hR]
  have h := (hd z).log (hp _).ne'
  rw [he] at h
  have ht := (h.tendsto_slope_zero_right.comp width_right).const_mul (U z)
  refine ht.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,zero_add,he,smul_eq_mul,rotationPairing,
    Real.log_div (hp _).ne' (hp _).ne']
  ring

theorem rotation_quotient_limit {F H G U : Pair → ℝ} {a C : ℝ}
    (hf : Measurable F) (hp : ∀ z, 0 ≤ F z) (hr : rotationInvariant F)
    (hm : Measurable H) (hq : ∀ z, 0 < H z) (hle : ∀ z, F z ≤ H z)
    (hu : Measurable U) (hg : Measurable G)
    (ha : scalarAction a F U < ⊤) (hd : scalarAction (-a) H G < ⊤)
    {R : ℝ → Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ v, R 0 v = v)
    (ht : ∀ z, HasDerivAt (fun t => H (turn (R t) z)) (G z) 0)
    (hc : 0 ≤ C) (hC : ∀ t, 0 < t → rotD (R t) (radialPower a) H ≤ ENNReal.ofReal (C*t^2)) :
    Tendsto (fun n => rotationWork (R (reciprocalWidth n)) H U / reciprocalWidth n)
      atTop (𝓝 (scalarIntegral H G U)) := by
  let r := reciprocalWidth
  have h₀ (n) : 0 < r n := reciprocalWidth_pos n
  have hw := radialPower_weight a
  have hD (n) := (hC _ (h₀ n)).trans_lt ENNReal.ofReal_lt_top
  have hA (n) := (hr.action (R (r n)) a U).trans_lt ha
  have hpair n := work_perturb_bound hw hf hm hu hp hq hle (hA n) (hD n)
  have hfield n := dissipField_integrable hm hw.measurable (hD n)
  have hi := (scalarField_integral hf hu ha).1
  simp only [rotationWork,← integral_div]
  refine pair_limit (g := fun _ => scalarField a F U) (G := scalarField a F U)
    (d := fun n z => dissipField (R (r n)) (radialPower a) H z / (r n)^2)
    (F := scalarWork H G U)
    (fun n => (hpair n).2.1.div_const _) (scalar_work_cs hf hp hu hm hg hle ha hd).1
    (fun _ => hi) hi (fun n => (hfield n).1.div_const _)
    (fun _ => scalarField_nonneg _ _ _) (scalarField_nonneg _ _ _)
    (fun _ _ => div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hc ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [integral_div,(hfield n).2,div_le_iff₀ (sq_pos_of_pos (h₀ n))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC _ (h₀ n))).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hc (sq_nonneg _)))
  · intro n
    filter_upwards [(hpair n).1] with z hz
    rw [hr.field] at hz
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hz (sq_nonneg _)
  · filter_upwards [scalarField_zero hf hp hu ha] with z hz
    intro h
    rw [scalarWork,hz.1 h,zero_mul]
  · exact ae_of_all _ fun z _ => log_rotation_limit hq hR ht z
  · simp

end Kinetic
end
