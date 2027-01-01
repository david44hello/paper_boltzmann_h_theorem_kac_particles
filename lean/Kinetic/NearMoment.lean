module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ActionFar
public import Kinetic.ActionSmallPower
public import Kinetic.CenterGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def nearWeight (δ : ℝ) (c : Vel) (z : Pair) : ℝ :=
  if ‖z.2‖ < δ then gCenter δ (c-z.1) * ‖z.2‖^2 else 0

theorem nearWeight_measurable (δ : ℝ) (c : Vel) : Measurable (nearWeight δ c) := by
  unfold nearWeight gCenter
  exact Measurable.ite (measurableSet_lt measurable_snd.norm measurable_const)
    (by fun_prop) measurable_const

theorem nearWeight_nonneg {δ : ℝ} (hd : 0 < δ) (c : Vel) (z : Pair) :
    0 ≤ nearWeight δ c z := by
  unfold nearWeight
  split
  · exact mul_nonneg (center_bound hd _).1.le (sq_nonneg _)
  · exact le_rfl

theorem nearWeight_radial (δ : ℝ) (c c' k : Vel) (σ : Direction) :
    nearWeight δ c (c', ‖k‖ • σ.val) = nearWeight δ c (c',k) := by
  have hs : ‖σ.val‖ = 1 := by simpa [Metric.mem_sphere] using σ.property
  simp [nearWeight, norm_smul, hs]

theorem radial_floor {δ : ℝ} (hd : 0 < δ) {k : Vel} (hk : ‖k‖ ≤ δ) :
    Real.exp (-1) ≤ radialFactor δ k := by
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ (by positivity : 0 < 4*δ^2)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg k) hk 2]

def centerCost (δ : ℝ) (c : Vel) (A : Pair → ℝ≥0∞) (z : Pair) : ℝ :=
  gCenter δ (c-z.1) * (A z).toReal

theorem centerCost_integrable {δ : ℝ} (hd : 0 < δ) (c : Vel) {A : Pair → ℝ≥0∞}
    (hi : Integrable (fun z => (A z).toReal)) : Integrable (centerCost δ c A) := by
  have hm : Measurable (fun z : Pair => gCenter δ (c-z.1)) := by unfold gCenter; fun_prop
  refine hi.bdd_mul (c := (Real.pi * δ^2) ^ (-3/2 : ℝ)) hm.aestronglyMeasurable ?_
  filter_upwards with z
  change ‖gCenter δ (c-z.1)‖ ≤ _
  rw [Real.norm_of_nonneg (center_bound hd (c-z.1)).1.le]
  exact (center_bound hd (c-z.1)).2

theorem near_cs {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c : Vel) :
    Integrable (fun z => nearWeight δ c z * |U z|) ∧
    (∫ z, nearWeight δ c z * |U z|)^2 ≤ localMass δ c F *
      (Real.exp 1 * (B * (δ^4 * δ^(-a))) * ∫ z, centerCost δ c (actionDensity R w F U) z) := by
  have hg : Integrable (fun z => F (turn R z)) :=
    (turn_preserves R).integrable_comp_of_integrable hf
  obtain ⟨ht, hi⟩ := real_action hm hU hw.measurable hfin
  obtain ⟨hm', hmean⟩ := localMass_avg hf hg hd c (mass_turn R δ c F)
  let K := B * (δ^4 * δ^(-a))
  have hb := zero_le_one.trans hw.one_le
  have hk : 0 ≤ Real.exp 1 * K := by unfold K; positivity
  let A := actionDensity R w F U
  have hd' := (centerCost_integrable hd c hi).const_mul (Real.exp 1 * K)
  have hmeas := ((nearWeight_measurable δ c).mul hU.abs).aestronglyMeasurable (μ := volume)
  have hm0 (z : Pair) : 0 ≤ damping δ c z * ((F z + F (turn R z))/2) :=
    mul_nonneg (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le)
      (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))
  have hd0 (z : Pair) : 0 ≤ Real.exp 1 * K * centerCost δ c A z :=
    mul_nonneg hk (mul_nonneg (center_bound hd _).1.le ENNReal.toReal_nonneg)
  rw [← integral_const_mul]
  refine weighted_cs hm' hd' (ae_of_all _ hm0) (ae_of_all _ hd0) hmeas ?_ hmean.le
  filter_upwards [pair_norm_pos, ht] with z hz ht'
  unfold nearWeight
  split
  next hh =>
    exact action_factor_small (p := gCenter δ (c-z.1)) (hw.pos hz).le
      (hp z) (hp (turn R z)) (radial_floor hd hh.le) (action_small_power hw ha hu hd hz hh.le) ht'
  next =>
    rw [zero_mul, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (hm0 z) (hd0 z)

end Kinetic
end
