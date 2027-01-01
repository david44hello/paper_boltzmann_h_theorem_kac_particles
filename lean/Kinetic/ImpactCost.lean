module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PrePost
public import Kinetic.MomentBudget
public import Kinetic.AngularMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def impactCost (b : ℝ → ℝ) (z : Collision) := max 0 (b (impact z)) * impact z ^ 2

theorem impactCost_meas {b : ℝ → ℝ} (hb : Measurable b) : Measurable (impactCost b) :=
  (measurable_const.max (hb.comp impact_meas)).mul (impact_meas.pow_const (2:ℕ))

theorem impactCost_nonneg (b : ℝ → ℝ) (z : Collision) : 0 ≤ impactCost b z :=
  mul_nonneg (le_max_left _ _) (sq_nonneg _)

theorem impactCost_integral {b : ℝ → ℝ} (hb : Measurable b)
    (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) {z : Pair} (hz : 0 < ‖z.2‖) :
    (∫⁻ σ, ENNReal.ofReal (impactCost b (z,σ)) ∂sphereLaw) = angularMoment b 2 := by
  let g (p) := ENNReal.ofReal (b (deflectionAngle p) * deflectionAngle p ^ 2)
  have hm : Measurable g :=
    ((hb.comp deflectionAngle_meas).mul (deflectionAngle_meas.pow_const (2:ℕ))).ennreal_ofReal
  have hk := norm_ne_zero_iff.mp hz.ne'
  refine Eq.trans ?_ ((sphere_drop (unitVel_norm z.2) hm).trans (angular_moment_change hb hp))
  refine lintegral_congr_ae ?_
  filter_upwards [angle_regular hk] with σ hσ
  have he : angle z.2 σ = deflectionAngle (halfDrop (unitVel z.2) σ.val) := by
    rw [← angle_unit hk,angle,unitVel_norm,div_one,deflectionAngle,halfDrop]
    congr 1
    ring
  simp only [impactCost,impact,max_eq_right (hp _ hσ.1)]
  simp only [he,g]

def collisionBudget (b : ℝ → ℝ) (f : Path) (p : ℝ × Collision) :=
  impactCost b p.2 * pairBudget f (p.1,p.2.1)

theorem collisionBudget_integrable {b : ℝ → ℝ} (hb : Measurable b)
    (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hfin : angularMoment b 2 < ⊤)
    {T s t : ℝ} {f : Path} (hf : EnergyBound f T) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (collisionBudget b f) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let := collision_sigma_finite
  have hm : Measurable (pairBudget f) :=
    (show Measurable (fun p : ℝ × Pair => 1 + ‖p.2.2‖^2) by fun_prop).mul
      (binary_family hf.2.1)
  have hn : Measurable (collisionBudget b f) :=
    ((impactCost_meas hb).comp measurable_snd).mul (hm.comp (by fun_prop))
  have hi := (hasFiniteIntegral_iff_norm _).mp (pairBudget_integrable hf hs ht).2
  refine ⟨hn.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top hi hfin)
  rw [lintegral_prod _ hn.norm.ennreal_ofReal.aemeasurable,
    lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable,
    ← lintegral_mul_const _ hm.norm.ennreal_ofReal.lintegral_prod_right']
  refine lintegral_congr fun τ => ?_
  have hτ : Measurable (fun z => collisionBudget b f (τ,z)) :=
    hn.comp (measurable_const.prodMk measurable_id)
  have hτ' : Measurable (fun z => pairBudget f (τ,z)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [collisionLaw,lintegral_prod _ hτ.norm.ennreal_ofReal.aemeasurable,
    ← lintegral_mul_const _ hτ'.norm.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [pair_norm_pos] with z hz
  simp only [collisionBudget,norm_mul,Real.norm_of_nonneg (impactCost_nonneg b _),
    ENNReal.ofReal_mul (impactCost_nonneg b _)]
  have hσ : Measurable (fun σ => impactCost b (z,σ)) :=
    (impactCost_meas hb).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hσ.ennreal_ofReal,impactCost_integral hb hp hz,mul_comm]

end Kinetic
end
