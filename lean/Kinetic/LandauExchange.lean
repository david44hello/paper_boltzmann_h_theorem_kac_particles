module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauExtend

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


/-- For each velocity field with finite scalar action, the two regularized
pairings agree. The auxiliary radial floor disappears in the limit. -/
theorem angular_exchange {a δ η C : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    (hd' : δ ≤ 1) (he : 0 < η) {f : Density} (hf : Admissible f)
    (hC : 0 ≤ C) (hb : ∀ v, |Real.log (perturbedDensity f heavyTail δ η v)| ≤ C * velocityLog v)
    {U : Pair → ℝ} (hU : Measurable U) (hA : scalarAction a (binaryDensity f) U < ⊤) (i : Fin 3) :
    pairAdjoint δ (fun v => Real.log (perturbedDensity f heavyTail δ η v)) U i =
      landauEta δ η i f heavyTail U := by
  let P := perturb η f heavyTail
  let B := radialFloor η
  let H := perturbedPair δ η f heavyTail
  let G := angularSmooth δ i (binaryDensity P)
  let L := fun v => Real.log (perturbedDensity f heavyTail δ η v)
  have hp : Admissible P := perturb_admissible hf heavyTail_admissible he.le
  have hF := binary_measurable hf.1
  have hi := binary_integrable hp.2.2.1
  obtain ⟨hB₁,hB₂,hB₃,hB₄,hB₅⟩ := radialFloor_properties he hf
  obtain ⟨hH,hq,hle⟩ := perturbed_pair_props hf heavyTail_admissible hd hd' he (smooth_floor_pos hd)
  have heq : H = binaryDensity (smooth δ P) := by
    unfold P
    rw [smooth_perturb hf heavyTail_admissible _ hd]
    rfl
  have heq' : H = pairSmoothed δ (binaryDensity P) := heq.trans (binary_smoothing hd _)
  rw [binary_smoothing hd] at hle
  have hl (z) : pairSmoothed δ B z ≤ H z := by
    rw [heq']
    exact smooth_pair_mono hB₁ hi hB₅ hd z
  have hG : Measurable G := angularSmooth_measurable (binary_measurable hp.1) δ i
  have hD : scalarAction (-a) H G < ⊤ := by
    rw [heq]
    exact (binary_landau_motion ha hu hd hd' hp le_rfl i).trans_lt ENNReal.ofReal_lt_top
  have hL : Measurable L := ((smooth_measurable hf.1 δ).add
    ((smooth_measurable heavyTail_admissible.1 δ).const_mul η)).log
  have ht (v) : 0 < perturbedDensity f heavyTail δ η v :=
    add_pos_of_nonneg_of_pos ((smooth_admissible hf hd hd').2.1 v)
      (mul_pos he (smooth_floor_pos hd _))
  obtain ⟨R,hR,hder,hmv⟩ := tangent_rotations i
  have hj := (arc_cs (radialPower_weight a) ha hu hf le_rfl hU hA).1
  have htest := (testAgainst_limit hd hd' hC hL hb i R hR hder hmv hU hj).2.1
  have hleft := baseRestrict_adjoint_limit hB₃ hB₂ hF htest
  have hright := baseRestrict_scalar_limit ha hu hd hB₃ hB₂ (binary_integrable hf.2.2.1)
    hF (binary_nonneg hf.2.1) (binary_even f) hH hG hle hD hU hA
  refine tendsto_nhds_unique (hleft.congr' ?_) hright
  filter_upwards with n
  have hV := baseRestrict_measurable hB₂ hF hU n
  have hv := baseRestrict_action_finite hB₃ (binary_nonneg hf.2.1) hA n
  have hv' := (baseRestrict_action_le a B (binaryDensity f) U n).1.trans_lt hA
  refine radial_exchange (M := motionFactor a 1 δ (mass P + energy P))
    ha hu hd hd' hB₁ hB₂ (fun z => (hB₃ z).le) hB₄ hH hq hl hV hv
    (arc_cs (radialPower_weight a) ha hu hf le_rfl hV hv').1 hC hL hb
    (logarithmic_test ht) hG hD i R hR hder hmv ?_ (motionFactor_nonneg le_rfl hd) ?_
  · intro z
    have h : HasDerivAt (fun t => H (turn (R t) z)) (G z) 0 := by
      rw [heq']
      exact angular_derivative hd hi i R hR hder hmv z
    exact h
  · intro t ht'
    have hmove := hmv t
    rw [abs_of_pos ht'] at hmove
    have hm := binary_motion_bound (radialPower_weight a) ha hu hd hd' ht'.le hp le_rfl hmove
    rw [← heq] at hm
    exact hm

theorem landau_duality {a T : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (f : Path) (V : CurrentL) (h : CurveL (-a) f V T) (δ : ℝ) (hd : 0 < δ)
    (hd' : δ ≤ 1) : LandauDual δ f V T := by
  intro η he _ i
  obtain ⟨C,hC,hb⟩ := uniform_log_bound h.1 hd hd' he
  filter_upwards [finite_curveCostL h,ae_restrict_mem measurableSet_Ioc] with τ hA ht
  have hτ := Ioc_subset_Icc_self ht
  have hf := h.1.2.2.1 _ hτ
  exact angular_exchange ha hu hd hd' he hf hC (hb _ hτ)
    (component_measurable (vector_slice h.2.1 τ) i)
    ((component_action_le hf a (V τ) i).trans_lt hA) i

end Kinetic
end
